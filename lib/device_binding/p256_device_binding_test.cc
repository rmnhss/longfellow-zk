// includes
    #include "circuits/logic/evaluation_backend.h" //lets you evaluate constraints directly in a unit test.
    #include "circuits/logic/logic.h" //here we have the lc.add() lc.mul() etc. methods to evaluate constraints in the test.
    #include "ec/p256.h" // this gives us the P-256 curve object
    #include "gtest/gtest.h" //for the testing

    // for the zk proof tests at the end of the file:
    #include <memory>
    #include "arrays/dense.h"
    #include "circuits/logic/compiler_backend.h"
    #include "sumcheck/circuit.h"
    #include "zk/zk_proof.h"
    #include "zk/zk_prover.h"
    #include "zk/zk_verifier.h"
    #include "util/log.h"
    #include "sumcheck/testing.h"

    // includes copied from mac_circuit_test.cc: // MAC verification
    #include "circuits/logic/bit_plucker.h"
    #include "circuits/mac/mac_circuit.h"
    #include "circuits/mac/mac_reference.h"
    #include "circuits/mac/mac_witness.h"
    #include "gf2k/gf2_128.h"
    #include "random/secure_random_engine.h"

    // for circuit information:
    #include "circuits/compiler/circuit_dump.h"

    // to see the size of the proofs:
    #include "zk/zk_testing.h"

    // for benchmarking:
    #include "benchmark/benchmark.h"

    // last minute tests
    #include "algebra/convolution.h"
    #include "algebra/fp2.h"
    #include "algebra/reed_solomon.h"
    #include "random/transcript.h"



//  We follow the same same structure as verify_circuit.h, but instead of verifying a signature, we verify scalar multiplication, point addition, and the direct device binding equation zK = H + Q.
// We also have a 128-bit scalar multiplication experiment and a fixed-scalar multiplication experiment, which are structured similarly to the 256-bit variable-scalar version.

namespace proofs {
namespace { //anonymous namespace for the test. Nothing outside of this file can see the PointAdditionCircuit class.
    template <class LogicCircuit, class EC>
    class P256DeviceBindingCircuit {
        using EltW = typename LogicCircuit::EltW; //eltw are circuit field elements/wires.
        using Field = typename EC::Field;
        static constexpr size_t kBits = EC::kBits;
    public:
        P256DeviceBindingCircuit(const LogicCircuit& lc, const EC& ec) //constructor
        : lc_(lc), ec_(ec) {} //lc_ is the logic circuit, ec_ is the elliptic curve
        
        struct ScalarMulWitness { // defines the witness structure for the kBits (i.e. 256) scalar multiplication circuit.
        // The witness includes the bits of the scalar and the intermediate points after each addition step,
        // which we will check with constraints in the circuit.
            EltW bits[kBits];
            EltW int_x[kBits - 1];
            EltW int_y[kBits - 1];
            EltW int_z[kBits - 1];

            void input(const LogicCircuit& lc) {
                for (size_t i = 0; i < kBits; ++i) {
                    bits[i] = lc.eltw_input();

                    if (i < kBits - 1) {
                        int_x[i] = lc.eltw_input();
                        int_y[i] = lc.eltw_input();
                        int_z[i] = lc.eltw_input();
                    }
                }
            }
        };

        void scalar_mul_256(EltW& out_x, EltW& out_y, EltW& out_z, EltW px, EltW py, const ScalarMulWitness& w) const {
            auto zero = lc_.konst(lc_.zero());
            auto one = lc_.konst(lc_.one());

            is_on_curve(px, py);

            // projective identity point 0 = (0,1,0)
            EltW ax = zero;
            EltW ay = one;
            EltW az = zero;

            for (size_t i = 0; i < kBits; ++i) {
                assert_bit(w.bits[i]); // check that each bit is 0 or 1

                // conditional add for bit i, select either P or identity:
                // if bit = 1, add P = (px,py,1)
                // if bit = 0, add 0 = (0,1,0), which leaves the point unchanged.
                EltW tx = select(w.bits[i], px, zero);
                EltW ty = select(w.bits[i], py, one);
                EltW tz = select(w.bits[i], one, zero);
                
                // standard high-to-low double-and-add algorithm, but in projective coordinates and with conditional add for each bit.
                //skip first doubling because 2*0 = 0, so doubling the identity point leaves it unchanged.
                if (i > 0) {
                    doubleE(ax, ay, az, ax, ay, az);                
                }

                // always add selected point,
                // if bit = 0, selected point is identity, so we add 0, which leaves the point unchanged.
                addE(ax, ay, az, ax, ay, az, tx, ty, tz);

                if (i < kBits - 1) { // Checkpoint all intermediate points except the last one.
                    lc_.assert_eq(ax, w.int_x[i]);
                    lc_.assert_eq(ay, w.int_y[i]);
                    lc_.assert_eq(az, w.int_z[i]);

                    ax = w.int_x[i];
                    ay = w.int_y[i];
                    az = w.int_z[i];
                }

            }
            // final out wires are the final accumulators:
            out_x = ax;
            out_y = ay;
            out_z = az;
        }

        void verify_scalar_mul_256(EltW px, EltW py,
                                   EltW rx, EltW ry,
                                   const ScalarMulWitness& w) const {
            // verifies that (rx, ry) = w256bit_scalar * (px, py)
            is_on_curve(rx, ry);

            EltW out_x, out_y, out_z;

            scalar_mul_256(out_x, out_y, out_z, px, py, w);

            // final output should be equal to (rx,ry) in affine coordinates
            point_equality(out_x, out_y, out_z, rx, ry);
        }

        // === 128-BIT EXPERIMENT ===
        static constexpr size_t kScalarBits128 = 128;        
        struct ScalarMul128Witness { // defines the witness structure for the 128-bit scalar multiplication circuit.
            EltW bits[kScalarBits128];
            EltW int_x[kScalarBits128 - 1];
            EltW int_y[kScalarBits128 - 1];
            EltW int_z[kScalarBits128 - 1];

            void input(const LogicCircuit& lc) {
                for (size_t i = 0; i < kScalarBits128; ++i) {
                    bits[i] = lc.eltw_input();

                    if (i < kScalarBits128 - 1) {
                        int_x[i] = lc.eltw_input();
                        int_y[i] = lc.eltw_input();
                        int_z[i] = lc.eltw_input();
                    }
                }
            }
        };

        void scalar_mul_128(EltW& out_x, // exactly the same structure as the 256-bit version, but with kScalarBits128 instead of kBits, and using ScalarMul128Witness instead of ScalarMulWitness.
                        EltW& out_y,
                        EltW& out_z,
                        EltW px,
                        EltW py,
                        const ScalarMul128Witness& w) const {
            auto zero = lc_.konst(lc_.zero());
            auto one = lc_.konst(lc_.one());

            is_on_curve(px, py);

            // projective identity point 0 = (0,1,0)
            EltW ax = zero;
            EltW ay = one;
            EltW az = zero;

            for (size_t i = 0; i < kScalarBits128; ++i) {
                assert_bit(w.bits[i]);

                EltW tx = select(w.bits[i], px, zero);
                EltW ty = select(w.bits[i], py, one);
                EltW tz = select(w.bits[i], one, zero);

                if (i > 0) {
                    doubleE(ax, ay, az, ax, ay, az);
                }

                addE(ax, ay, az, ax, ay, az, tx, ty, tz);

                if (i < kScalarBits128 - 1) {
                    lc_.assert_eq(ax, w.int_x[i]);
                    lc_.assert_eq(ay, w.int_y[i]);
                    lc_.assert_eq(az, w.int_z[i]);

                    ax = w.int_x[i];
                    ay = w.int_y[i];
                    az = w.int_z[i];
                }
            }

            out_x = ax;
            out_y = ay;
            out_z = az;
        }

        void verify_scalar_mul_128(EltW px, // same structure as verify_scalar_mul_256 but for the 128-bit version, using scalar_mul_128 and ScalarMul128Witness.
                                EltW py,
                                EltW rx,
                                EltW ry,
                                const ScalarMul128Witness& w) const {
            is_on_curve(rx, ry);

            EltW out_x;
            EltW out_y;
            EltW out_z;

            scalar_mul_128(out_x, out_y, out_z, px, py, w);

            point_equality(out_x, out_y, out_z, rx, ry);
        }
        // === 128-BIT EXPERIMENT END ===

        // === FIXED-SCALAR EXPERIMENT === 
        // same structure as the variable-scalar version, but we replace the bits of the scalar in the witness with a fixed scalar that is a parameter to the method,
        // and we only add constraints for the addition steps when the bit is 1, instead of using conditional constraints for every bit.
        // We also check that the intermediate points are correct after each addition step, but we don't need to check anything for the doubling steps since they are always executed regardless of the bits.
        template <size_t ScalarBits>
        struct FixedScalarMulWitness {
            EltW int_x[ScalarBits - 1];
            EltW int_y[ScalarBits - 1];
            EltW int_z[ScalarBits - 1];

            void input(const LogicCircuit& lc) {
                for (size_t i = 0; i < ScalarBits - 1; ++i) {
                    int_x[i] = lc.eltw_input();
                    int_y[i] = lc.eltw_input();
                    int_z[i] = lc.eltw_input();
                }
            }
        };

        template <size_t ScalarBits>
        void scalar_mul_fixed(EltW& out_x,
                            EltW& out_y,
                            EltW& out_z,
                            EltW px,
                            EltW py,
                            const typename Field::N& fixed_scalar,
                            const FixedScalarMulWitness<ScalarBits>& w) const {
            auto zero = lc_.konst(lc_.zero());
            auto one = lc_.konst(lc_.one());

            is_on_curve(px, py);

            // projective identity point 0 = (0,1,0)
            EltW ax = zero;
            EltW ay = one;
            EltW az = zero;

            for (size_t i = 0; i < ScalarBits; ++i) {
                bool bit = fixed_scalar.bit(ScalarBits - 1 - i);

                if (i > 0) {
                    doubleE(ax, ay, az, ax, ay, az);
                }

                // This is the essential difference from the variable-scalar version.
                // If the bit is 0, C++ does not emit addE constraints.
                // In the previous case, we added 0 or P based on the bit, but here we only add P when the bit is 1,
                // and we add no constraints when the bit is 0, which should be more efficient in the case of a fixed scalar with few bits set to 1.
                if (bit) {
                    addE(ax, ay, az, ax, ay, az, px, py, one);
                }

                if (i < ScalarBits - 1) {
                    lc_.assert_eq(ax, w.int_x[i]);
                    lc_.assert_eq(ay, w.int_y[i]);
                    lc_.assert_eq(az, w.int_z[i]);

                    ax = w.int_x[i];
                    ay = w.int_y[i];
                    az = w.int_z[i];
                }
            }

            out_x = ax;
            out_y = ay;
            out_z = az;
        }

        template <size_t ScalarBits>
        void verify_scalar_mul_fixed(EltW px,
                                    EltW py,
                                    EltW rx,
                                    EltW ry,
                                    const typename Field::N& fixed_scalar,
                                    const FixedScalarMulWitness<ScalarBits>& w) const {
            is_on_curve(rx, ry);

            EltW out_x;
            EltW out_y;
            EltW out_z;

            scalar_mul_fixed<ScalarBits>(out_x, out_y, out_z, px, py, fixed_scalar, w);

            point_equality(out_x, out_y, out_z, rx, ry);
        }
        // === FIXED-SCALAR EXPERIMENT END ===

        // direct device binding equation zK = H + Q
        void verify_direct_device_binding(EltW kx, EltW ky,
                                  EltW hx, EltW hy,
                                  EltW qx, EltW qy,
                                  const ScalarMulWitness& z_witness) const {
            auto one = lc_.konst(lc_.one());

            is_on_curve(kx, ky);
            is_on_curve(hx, hy);
            is_on_curve(qx, qy);

            // left side of the equation = zK
            EltW left_x;
            EltW left_y;
            EltW left_z;

            scalar_mul_256(left_x, left_y, left_z, kx, ky, z_witness);

            // right side of the equation = H + Q
            EltW right_x;
            EltW right_y;
            EltW right_z;

            addE(right_x, right_y, right_z, hx, hy, one, qx, qy, one);

            point_projective_equality(left_x, left_y, left_z, right_x, right_y, right_z);
        }

        // T = R + cQ relation for the Committed Schnorr Protocol.
        // With a fixed scalar c instead of a variable scalar represented by bits in the witness.
        template <size_t ScalarBits>
        void verify_cschnorr_relation_fixed_c(EltW tx, EltW ty,
                                              EltW rx, EltW ry,
                                              EltW qx, EltW qy,
                                              const typename Field::N& c,
                                              const FixedScalarMulWitness<ScalarBits>& cQ_witness
            ) const {
            auto one = lc_.konst(lc_.one());
            // check points are on the curve
            is_on_curve(tx, ty);
            is_on_curve(rx, ry);
            is_on_curve(qx, qy);

            // Compute cQ.
            EltW cq_x;
            EltW cq_y;
            EltW cq_z;

            // scalar multiplication with fixed scalar c
            scalar_mul_fixed<ScalarBits>(cq_x, cq_y, cq_z, qx, qy, c, cQ_witness);

            // Compute R + cQ.
            EltW right_x;
            EltW right_y;
            EltW right_z;

            addE(right_x, right_y, right_z, rx, ry, one, cq_x, cq_y, cq_z);

            // Check T == R + cQ.
            point_projective_equality(tx, ty, one, right_x, right_y, right_z);
        }


    private:
        const LogicCircuit& lc_;
        const EC& ec_;

        //copied from verify_circuit.h, this is the constraint to check that a point is on the curve.
        void is_on_curve(EltW x, EltW y) const {         
        // Check that y^2 = x^3 + ax + b
            auto yy = lc_.mul(y, y);
            auto xx = lc_.mul(x, x);
            auto xxx = lc_.mul(x, xx);
            auto ax = lc_.mul(ec_.a_, x);
            auto b = lc_.konst(ec_.b_);
            auto axb = lc_.add(ax, b);
            auto rhs = lc_.add(axb, xxx);
            lc_.assert_eq(yy, rhs);
        }

        // copied from verify_circuit.h, this is the constraint to check that a point (x,y,z) in projective coordinates is equal to a point (p_x, p_y) in affine coordinates.
        void point_equality(EltW x, EltW y, EltW z, EltW p_x, EltW p_y) const { 
            lc_.assert_eq(x, lc_.mul(z, p_x));
            lc_.assert_eq(y, lc_.mul(z, p_y));
        } //this avoids the need to compute the inverse of z in the circuit, which is expensive.

        // copied from verify_circuit.h, creates a sequence of arithmetic constraints implementing elliptic-curve addition.
        // (X3,Y3,Z3) = (X1,Y1,Z1) + (X2,Y2,Z2) in projective coordinates.
        void addE(EltW& X3, EltW& Y3, EltW& Z3, EltW X1, EltW Y1, EltW Z1, EltW X2,
                EltW Y2, EltW Z2) const {
        // The general case.
        // Algorithm 1: Complete, projective point addition for arbitrary prime
        // order short Weierstrass curves E/Fq : y^2 = x^3 + ax + b
        // The compiler seems to optimize the cases when Z1,Z2=1.
            EltW t0 = lc_.mul(X1, X2);
            EltW t1 = lc_.mul(Y1, Y2);
            EltW t2 = lc_.mul(Z1, Z2);
            EltW t3 = lc_.add(X1, Y1);
            EltW t4 = lc_.add(X2, Y2);
            t3 = lc_.mul(t3, t4);
            t4 = lc_.add(t0, t1);
            t3 = lc_.sub(t3, t4);
            t4 = lc_.add(X1, Z1);
            EltW t5 = lc_.add(X2, Z2);
            t4 = lc_.mul(t4, t5);
            t5 = lc_.add(t0, t2);
            t4 = lc_.sub(t4, t5);
            t5 = lc_.add(Y1, Z1);
            EltW X3t = lc_.add(Y2, Z2);
            t5 = lc_.mul(t5, X3t);
            X3t = lc_.add(t1, t2);
            t5 = lc_.sub(t5, X3t);
            auto a = lc_.konst(ec_.a_);
            EltW Z3t = lc_.mul(a, t4);
            auto k3b = lc_.konst(ec_.k3b);
            X3t = lc_.mul(k3b, t2);
            Z3t = lc_.add(X3t, Z3t);
            X3t = lc_.sub(t1, Z3t);
            Z3t = lc_.add(t1, Z3t);
            EltW Y3t = lc_.mul(X3t, Z3t);
            t1 = lc_.add(t0, t0);
            t1 = lc_.add(t1, t0);
            t2 = lc_.mul(a, t2);
            t4 = lc_.mul(k3b, t4);
            t1 = lc_.add(t1, t2);
            t2 = lc_.sub(t0, t2);
            t2 = lc_.mul(a, t2);
            t4 = lc_.add(t4, t2);
            t0 = lc_.mul(t1, t4);
            Y3t = lc_.add(Y3t, t0);
            t0 = lc_.mul(t5, t4);
            X3t = lc_.mul(t3, X3t);
            X3t = lc_.sub(X3t, t0);
            t0 = lc_.mul(t3, t1);
            Z3t = lc_.mul(t5, Z3t);
            Z3t = lc_.add(Z3t, t0);

            X3 = X3t;
            Y3 = Y3t;
            Z3 = Z3t;
        }

        // doubleE, also copied from verify_circuit.h, creates a sequence of arithmetic constraints implementing elliptic-curve doubling.
        void doubleE(EltW& X3, EltW& Y3, EltW& Z3, EltW X, EltW Y, EltW Z) const {
        // The general case.
        // Algorithm 3: Exception-free point doubling for arbitrary prime order
        // short Weierstrass curves E/Fq : y^2 = x^3 + ax + b.
        // The compiler will presumably optimize away 0 mults when a=0 and 1
        // mults when Z = 1.
            EltW t0 = lc_.mul(X, X);
            EltW t1 = lc_.mul(Y, Y);
            EltW t2 = lc_.mul(Z, Z);
            EltW t3 = lc_.mul(X, Y);
            t3 = lc_.add(t3, t3);
            EltW Z3t = lc_.mul(X, Z);
            Z3t = lc_.add(Z3t, Z3t);
            auto a = lc_.konst(ec_.a_);
            auto k3b = lc_.konst(ec_.k3b);
            EltW X3t = lc_.mul(a, Z3t);
            EltW Y3t = lc_.mul(k3b, t2);
            Y3t = lc_.add(X3t, Y3t);
            X3t = lc_.sub(t1, Y3t);
            Y3t = lc_.add(t1, Y3t);
            Y3t = lc_.mul(X3t, Y3t);
            X3t = lc_.mul(t3, X3t);
            Z3t = lc_.mul(k3b, Z3t);
            t2 = lc_.mul(a, t2);
            t3 = lc_.sub(t0, t2);
            t3 = lc_.mul(a, t3);
            t3 = lc_.add(t3, Z3t);
            Z3t = lc_.add(t0, t0);
            t0 = lc_.add(Z3t, t0);
            t0 = lc_.add(t0, t2);
            t0 = lc_.mul(t0, t3);
            Y3t = lc_.add(Y3t, t0);
            t2 = lc_.mul(Y, Z);
            t2 = lc_.add(t2, t2);
            t0 = lc_.mul(t2, t3);
            X3t = lc_.sub(X3t, t0);
            Z3t = lc_.mul(t2, t1);
            Z3t = lc_.add(Z3t, Z3t);
            Z3t = lc_.add(Z3t, Z3t);

            X3 = X3t;
            Y3 = Y3t;
            Z3 = Z3t;
        }

        EltW select(EltW b, EltW if_true, EltW if_false) const {
            auto one = lc_.konst(lc_.one());
            return lc_.add( // if b=1, this is if_true + 0 = if_true, if b=0, this is 0 + if_false = if_false. If b is not 0 or 1, then this is a linear interpolation between if_true and if_false based on b, which is still fine for our purposes since we will enforce in the circuit that b is a bit.
                lc_.mul(b, if_true),
                lc_.mul(lc_.sub(one, b), if_false)); 
        }

        void assert_bit(EltW b) const {
            auto zero = lc_.konst(lc_.zero());
            auto one = lc_.konst(lc_.one());
            lc_.assert_eq(lc_.mul(b, lc_.sub(b, one)), zero);
        }
        // This method checks equality of two points in projective coordinates.
        // we need it to check zK = H + Q
        // The method checks that (x1,y1,z1) and (x2,y2,z2) represent the same point in projective coordinates,
        // i.e. that (x1/z1, y1/z1) = (x2/z2, y2/z2) in affine coordinates,
        // without needing to compute the inverse of z in the circuit.
        void point_projective_equality(EltW x1, EltW y1, EltW z1, EltW x2, EltW y2, EltW z2) const {
            lc_.assert_eq(lc_.mul(x1, z2), lc_.mul(x2, z1));
            lc_.assert_eq(lc_.mul(y1, z2), lc_.mul(y2, z1));
        }

    };

    template <class EC>
    struct ScalarMul256WitnessValues { 
        using Field = typename EC::Field;
        using Elt = typename Field::Elt;
        static constexpr size_t kBits = EC::kBits;
        
        Elt bits[kBits];
        Elt int_x[kBits - 1]; 
        Elt int_y[kBits - 1];
        Elt int_z[kBits - 1];

        void fill_witness(DenseFiller<Field>& filler) const {
            for (size_t i = 0; i < kBits; ++i) {
                filler.push_back(bits[i]);

                if (i < kBits - 1) {
                    filler.push_back(int_x[i]);
                    filler.push_back(int_y[i]);
                    filler.push_back(int_z[i]);
                }
            }
        }
    };
    // === 128-BIT EXPERIMENT ===
    template <class EC>
    struct ScalarMul128WitnessValues {
        using Field = typename EC::Field;
        using Elt = typename Field::Elt;
        static constexpr size_t kScalarBits128 = 128;

        Elt bits[kScalarBits128];
        Elt int_x[kScalarBits128 - 1];
        Elt int_y[kScalarBits128 - 1];
        Elt int_z[kScalarBits128 - 1];

        void fill_witness(DenseFiller<Field>& filler) const {
            for (size_t i = 0; i < kScalarBits128; ++i) {
                filler.push_back(bits[i]);

                if (i < kScalarBits128 - 1) {
                    filler.push_back(int_x[i]);
                    filler.push_back(int_y[i]);
                    filler.push_back(int_z[i]);
                }
            }
        }
    };
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    template <class EC, size_t ScalarBits>
    struct FixedScalarMulWitnessValues {
        using Field = typename EC::Field;
        using Elt = typename Field::Elt;

        Elt int_x[ScalarBits - 1];
        Elt int_y[ScalarBits - 1];
        Elt int_z[ScalarBits - 1];

        void fill_witness(DenseFiller<Field>& filler) const {
            for (size_t i = 0; i < ScalarBits - 1; ++i) {
                filler.push_back(int_x[i]);
                filler.push_back(int_y[i]);
                filler.push_back(int_z[i]);
            }
        }
    };
    // === FIXED-SCALAR EXPERIMENT END ===

    template <class EC>
    ScalarMul256WitnessValues<EC>
    compute_scalar_mul_256_witness_values(
        const EC& ec,
        typename EC::ECPoint P,
        typename EC::Field::N scalar) {
        
        using Field = typename EC::Field;
        using Elt = typename Field::Elt;

        const Field& F = ec.f_;
        constexpr size_t kBits = EC::kBits;

        ScalarMul256WitnessValues<EC> w;

        Elt zero = F.zero();
        Elt one = F.one();

        Elt ax = zero;
        Elt ay = one;
        Elt az = zero;

        for (size_t i = 0; i < kBits; ++i) {
            bool bit = scalar.bit(kBits - 1 - i);
            w.bits[i] = bit ? one : zero;

            Elt tx = bit ? P.x : zero;
            Elt ty = bit ? P.y : one;
            Elt tz = bit ? one : zero;

            if (i > 0) {
                ec.doubleE(ax, ay, az, ax, ay, az);
            }

            ec.addE(ax, ay, az,
                    ax, ay, az,
                    tx, ty, tz);

            if (i < kBits - 1) {
                w.int_x[i] = ax;
                w.int_y[i] = ay;
                w.int_z[i] = az;

                ax = w.int_x[i];
                ay = w.int_y[i];
                az = w.int_z[i];
            }
        }

        return w;
    }
    // === 128-BIT EXPERIMENT ===
    template <class EC>
    ScalarMul128WitnessValues<EC>
    compute_scalar_mul_128_witness_values(
        const EC& ec,
        typename EC::ECPoint P,
        typename EC::Field::N scalar) {

        using Field = typename EC::Field;
        using Elt = typename Field::Elt;

        const Field& F = ec.f_;
        static constexpr size_t kScalarBits128 = 128;

        ScalarMul128WitnessValues<EC> w;

        Elt zero = F.zero();
        Elt one = F.one();

        Elt ax = zero;
        Elt ay = one;
        Elt az = zero;

        for (size_t i = 0; i < kScalarBits128; ++i) {
            // Interpret scalar as a 128-bit scalar, from bit 127 down to bit 0.
            bool bit = scalar.bit(kScalarBits128 - 1 - i);

            w.bits[i] = bit ? one : zero;

            Elt tx = bit ? P.x : zero;
            Elt ty = bit ? P.y : one;
            Elt tz = bit ? one : zero;

            if (i > 0) {
                ec.doubleE(ax, ay, az, ax, ay, az);
            }

            ec.addE(ax, ay, az,
                    ax, ay, az,
                    tx, ty, tz);

            if (i < kScalarBits128 - 1) {
                w.int_x[i] = ax;
                w.int_y[i] = ay;
                w.int_z[i] = az;

                ax = w.int_x[i];
                ay = w.int_y[i];
                az = w.int_z[i];
            }
        }

        return w;
    }
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    template <class EC, size_t ScalarBits>
    FixedScalarMulWitnessValues<EC, ScalarBits>
    compute_scalar_mul_fixed_witness_values(
        const EC& ec,
        typename EC::ECPoint P,
        typename EC::Field::N fixed_scalar) {

        using Field = typename EC::Field;
        using Elt = typename Field::Elt;

        const Field& F = ec.f_;

        FixedScalarMulWitnessValues<EC, ScalarBits> w;

        Elt zero = F.zero();
        Elt one = F.one();

        Elt ax = zero;
        Elt ay = one;
        Elt az = zero;

        for (size_t i = 0; i < ScalarBits; ++i) {
            bool bit = fixed_scalar.bit(ScalarBits - 1 - i);

            if (i > 0) {
                ec.doubleE(ax, ay, az, ax, ay, az);
            }

            if (bit) {
                ec.addE(ax, ay, az,
                        ax, ay, az,
                        P.x, P.y, one);
            }

            if (i < ScalarBits - 1) {
                w.int_x[i] = ax;
                w.int_y[i] = ay;
                w.int_z[i] = az;

                ax = w.int_x[i];
                ay = w.int_y[i];
                az = w.int_z[i];
            }
        }

        return w;
    }
    // === FIXED-SCALAR EXPERIMENT END ===

    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_circuit(bool dump = true) {
        // this mimics verify_test.cc make_circuit function from original repo 
        // but for the scalar multiplication circuit instead of the signature verification circuit.
        using CompilerBackend = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
        using ScalarMulCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;

        QuadCircuit<Fp256Base> Q(p256_base);
        const CompilerBackend cbk(&Q);
        const LogicCircuit lc(&cbk, p256_base);

        ScalarMulCircuit circuit(lc, p256);

        EltW px = lc.eltw_input();
        EltW py = lc.eltw_input();
        EltW rx = lc.eltw_input();
        EltW ry = lc.eltw_input();
        
        Q.private_input();

        typename ScalarMulCircuit::ScalarMulWitness w;
        w.input(lc);

        circuit.verify_scalar_mul_256(px, py, rx, ry, w);
        
        auto CIRCUIT = Q.mkcircuit(1);
        if (dump) {
            dump_info("scalar multiplication circuit", Q);
        }
        return CIRCUIT;
    }
    // === 128-BIT EXPERIMENT ===
    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_128_circuit(bool dump = true) {
        using CompilerBackendT = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackendT>;
        using ScalarMulCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;

        QuadCircuit<Fp256Base> Q(p256_base);
        const CompilerBackendT cbk(&Q);
        const LogicCircuit lc(&cbk, p256_base);

        ScalarMulCircuit circuit(lc, p256);

        EltW px = lc.eltw_input();
        EltW py = lc.eltw_input();
        EltW rx = lc.eltw_input();
        EltW ry = lc.eltw_input();

        Q.private_input();

        typename ScalarMulCircuit::ScalarMul128Witness w;
        w.input(lc);

        circuit.verify_scalar_mul_128(px, py, rx, ry, w);

        auto CIRCUIT = Q.mkcircuit(1);
        if (dump){
            dump_info("scalar multiplication 128-bit circuit", Q);
        }
        return CIRCUIT;
    }
    // === 128-BIT EXPERIMENT END ===

    void fill_scalar_mul_input(Dense<Fp256Base>& W, Fp256Base::N scalar, bool prover = true) {
        // this mimics verify_test.cc fill_input function from original repo
        using Field = Fp256Base;
        using EC = P256;
        using Nat = Field::N;

        auto G = p256.generator();
        
        typename EC::ECPoint scalarG;
        scalarG = p256.scalar_multf(G, scalar);
        p256.normalize(scalarG); // affine coordinates

        auto sw = compute_scalar_mul_256_witness_values(p256, G, scalar);

        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as make_scalar_mul_circuit().
        filler.push_back(G.x);
        filler.push_back(G.y);
        filler.push_back(scalarG.x);
        filler.push_back(scalarG.y);

        // private witness inputs
        if (prover) {
            sw.fill_witness(filler);
        }
    }

    // === 128-BIT EXPERIMENT ===
    void fill_scalar_mul_128_input(Dense<Fp256Base>& W,
                               Fp256Base::N scalar,
                               bool prover = true) {
        using Field = Fp256Base;
        using EC = P256;

        auto G = p256.generator();

        typename EC::ECPoint scalarG;
        scalarG = p256.scalar_multf(G, scalar);
        p256.normalize(scalarG);

        auto sw = compute_scalar_mul_128_witness_values(p256, G, scalar);

        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as make_scalar_mul_128_circuit().
        filler.push_back(G.x);
        filler.push_back(G.y);
        filler.push_back(scalarG.x);
        filler.push_back(scalarG.y);

        if (prover) {
            sw.fill_witness(filler);
        }
    }
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    // helpers to generate fixed scalars:
    Fp256Base::N fixed_scalar_256_alternating() {
        // 256-bit scalar with alternating 1/0 bits: 0b1010...
        // Hamming weight = 128.
        return Fp256Base::N(
            StaticString(
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
            )
        );
    }

    Fp256Base::N fixed_scalar_128_alternating() {
        // 128-bit scalar with alternating 1/0 bits.
        // Hamming weight = 64.
        return Fp256Base::N(
            StaticString(
                "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
            )
        );
    }

    Fp256Base::N fixed_scalar_256_all_ones() {
        return Fp256Base::N(
            StaticString(
                "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
            )
        );
    }

    Fp256Base::N fixed_scalar_128_all_ones() {
        return Fp256Base::N(
            StaticString(
                "0xffffffffffffffffffffffffffffffff"
            )
        );
    }


    // circuits for the fixed-scalar experiment:
    template <size_t ScalarBits>
    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_fixed_circuit(Fp256Base::N fixed_scalar,
                                const char* circuit_name,
                                bool dump = true) {
        using CompilerBackendT = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackendT>;
        using ScalarMulCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;

        QuadCircuit<Fp256Base> Q(p256_base);
        const CompilerBackendT cbk(&Q);
        const LogicCircuit lc(&cbk, p256_base);

        ScalarMulCircuit circuit(lc, p256);

        EltW px = lc.eltw_input();
        EltW py = lc.eltw_input();
        EltW rx = lc.eltw_input();
        EltW ry = lc.eltw_input();

        Q.private_input();

        typename ScalarMulCircuit::template FixedScalarMulWitness<ScalarBits> w;
        w.input(lc);

        circuit.template verify_scalar_mul_fixed<ScalarBits>(px, py, rx, ry, fixed_scalar, w);

        auto CIRCUIT = Q.mkcircuit(1);
        if (dump) {
            dump_info(circuit_name, Q);
        }
        return CIRCUIT;
    }

    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_256_fixed_circuit(bool dump = true) {
        return make_scalar_mul_fixed_circuit<256>(
            fixed_scalar_256_alternating(),
            "scalar multiplication 256-bit fixed-scalar circuit",
            dump
        );
    }

    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_128_fixed_circuit(bool dump = true) {
        return make_scalar_mul_fixed_circuit<128>(
            fixed_scalar_128_alternating(),
            "scalar multiplication 128-bit fixed-scalar circuit",
            dump
        );
    }

    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_256_fixed_all_ones_circuit(bool dump = true) {
        return make_scalar_mul_fixed_circuit<256>(
            fixed_scalar_256_all_ones(),
            "scalar multiplication 256-bit fixed-scalar all-ones circuit",
            dump
        );
    }

    std::unique_ptr<Circuit<Fp256Base>>
    make_scalar_mul_128_fixed_all_ones_circuit(bool dump = true) {
        return make_scalar_mul_fixed_circuit<128>(
            fixed_scalar_128_all_ones(),
            "scalar multiplication 128-bit fixed-scalar all-ones circuit",
            dump
        );
    }
    // === FIXED-SCALAR EXPERIMENT END ===

    std::unique_ptr<Circuit<Fp256Base>>
    make_direct_device_binding_circuit(bool dump = true) {
        using CompilerBackend = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
        using DeviceBindingCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;

        QuadCircuit<Fp256Base> Qc(p256_base);
        const CompilerBackend cbk(&Qc);
        const LogicCircuit lc(&cbk, p256_base);

        DeviceBindingCircuit circuit(lc, p256);
        // zK = H + Q
        // Public inputs: K, H, Q
        EltW kx = lc.eltw_input();
        EltW ky = lc.eltw_input();

        EltW hx = lc.eltw_input();
        EltW hy = lc.eltw_input();

        EltW qx = lc.eltw_input();
        EltW qy = lc.eltw_input();

        Qc.private_input();

        // Private witness: bits and intermediate points for zK
        typename DeviceBindingCircuit::ScalarMulWitness z_witness;
        z_witness.input(lc);

        circuit.verify_direct_device_binding(
            kx, ky,
            hx, hy,
            qx, qy,
            z_witness
        );

        auto CIRCUIT = Qc.mkcircuit(1);
        if (dump) {
            dump_info("direct device binding circuit", Qc);
        }
        return CIRCUIT;
    }

    void fill_direct_device_binding_input(Dense<Fp256Base>& W,
                                      const P256::ECPoint& K,
                                      const P256::ECPoint& H,
                                      const P256::ECPoint& Q,
                                      const ScalarMul256WitnessValues<P256>& z_witness_values,
                                      bool prover = true) {
        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as make_direct_device_binding_circuit().
        filler.push_back(K.x);
        filler.push_back(K.y);

        filler.push_back(H.x);
        filler.push_back(H.y);

        filler.push_back(Q.x);
        filler.push_back(Q.y);

        // Private witness inputs.
        if (prover) {
            z_witness_values.fill_witness(filler);
        }
    }
    
    // === FIXED-SCALAR EXPERIMENT ===
    template <size_t ScalarBits>
    void fill_scalar_mul_fixed_input(Dense<Fp256Base>& W,
                                    Fp256Base::N fixed_scalar,
                                    bool prover = true) {
        using EC = P256;

        auto G = p256.generator();

        typename EC::ECPoint scalarG;
        scalarG = p256.scalar_multf(G, fixed_scalar);
        p256.normalize(scalarG);

        auto sw =
            compute_scalar_mul_fixed_witness_values<EC, ScalarBits>(
                p256,
                G,
                fixed_scalar
            );

        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as make_scalar_mul_fixed_circuit().
        filler.push_back(G.x);
        filler.push_back(G.y);
        filler.push_back(scalarG.x);
        filler.push_back(scalarG.y);

        // Private witness: only intermediate points.
        // No scalar bits. No Booleanity witnesses.
        if (prover) {
            sw.fill_witness(filler);
        }
    }

    void fill_scalar_mul_256_fixed_input(Dense<Fp256Base>& W,
                                        bool prover = true) {
        fill_scalar_mul_fixed_input<256>(
            W,
            fixed_scalar_256_alternating(),
            prover
        );
    }

    void fill_scalar_mul_128_fixed_input(Dense<Fp256Base>& W,
                                        bool prover = true) {
        fill_scalar_mul_fixed_input<128>(
            W,
            fixed_scalar_128_alternating(),
            prover
        );
    }

    void fill_scalar_mul_256_fixed_all_ones_input(Dense<Fp256Base>& W,
                                              bool prover = true) {
        fill_scalar_mul_fixed_input<256>(
            W,
            fixed_scalar_256_all_ones(),
            prover
        );
    }

    void fill_scalar_mul_128_fixed_all_ones_input(Dense<Fp256Base>& W,
                                                bool prover = true) {
        fill_scalar_mul_fixed_input<128>(
            W,
            fixed_scalar_128_all_ones(),
            prover
        );
    }
    // === FIXED-SCALAR EXPERIMENT END ===

    std::unique_ptr<Circuit<Fp256Base>>
    make_mac_bound_hidden_q_direct_device_binding_circuit() {
        using CompilerBackend = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
        using DeviceBindingCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;
        using v128 = LogicCircuit::v128;

        // MAC circuit type copied from mac_circuit_test.cc:
        // using MACCircuit =
        //   MAC<LogicCircuit, BitPlucker<LogicCircuit, kMACPluckerBits>>;
        using MACCircuit =
            MAC<LogicCircuit, BitPlucker<LogicCircuit, kMACPluckerBits>>;

        QuadCircuit<Fp256Base> Qc(p256_base);
        const CompilerBackend cbk(&Qc);
        const LogicCircuit lc(&cbk, p256_base);

        DeviceBindingCircuit device_binding(lc, p256);
        MACCircuit mac(lc);

        // Public inputs: K, H.
        // This is copied from make_direct_device_binding_circuit(),
        // except Q is no longer public.
        EltW kx = lc.eltw_input();
        EltW ky = lc.eltw_input();

        EltW hx = lc.eltw_input();
        EltW hy = lc.eltw_input();

        // Public MAC tags for hidden Qx and Qy.
        // This follows the public input pattern from mac_circuit_test.cc:
        // mv[i][0] = LC.vinput<128>(); mv[i][1] = LC.vinput<128>();
        v128 mac_qx[2];
        v128 mac_qy[2];

        mac_qx[0] = lc.template vinput<128>();
        mac_qx[1] = lc.template vinput<128>();

        mac_qy[0] = lc.template vinput<128>();
        mac_qy[1] = lc.template vinput<128>();

        // Public verifier/session MAC share.
        // Same role as a_v in mac_circuit_test.cc and mdoc_signature.h.
        v128 a_v = lc.template vinput<128>();

        Qc.private_input();

        // Private hidden Q.
        // This is the important change from the previous direct device-binding circuit.
        EltW qx = lc.eltw_input();
        EltW qy = lc.eltw_input();

        // Private witness for zK.
        // same as in make_direct_device_binding_circuit().
        typename DeviceBindingCircuit::ScalarMulWitness z_witness;
        z_witness.input(lc);

        // Private MAC witnesses.
        // Copied from mac_circuit_test.cc:
        // vwc[i].input(LC);
        typename MACCircuit::Witness mac_qx_witness;
        typename MACCircuit::Witness mac_qy_witness;

        mac_qx_witness.input(lc);
        mac_qy_witness.input(lc);

        // MAC checks copied from the pattern in mdoc_signature.h:
        // macc.verify_mac(vw.dpkx_, mac_dpkX, a_v, vw.macs_[1], order_);
        // macc.verify_mac(vw.dpky_, mac_dpkY, a_v, vw.macs_[2], order_);
        mac.verify_mac(qx, mac_qx, a_v, mac_qx_witness, n256_order);
        mac.verify_mac(qy, mac_qy, a_v, mac_qy_witness, n256_order);

        // Device-side relation copied from existing direct circuit:
        // zK = H + Q
        device_binding.verify_direct_device_binding(
            kx, ky,
            hx, hy,
            qx, qy,
            z_witness
        );
        auto CIRCUIT = Qc.mkcircuit(1);
        dump_info("direct device binding circuit with MAC-bound hidden Q", Qc);
        return CIRCUIT;
    }

    struct MacBoundHiddenQMaterial {
        using f_128 = GF2_128<>;
        using gf2k = f_128::Elt;

        gf2k a_v;
        gf2k mac_qx[2];
        gf2k mac_qy[2];

        gf2k ap_qx[2];
        gf2k ap_qy[2];

        MacWitness<Fp256Base> mac_qx_witness;
        MacWitness<Fp256Base> mac_qy_witness;

        MacBoundHiddenQMaterial()
            : mac_qx_witness(p256_base, f_128()),
            mac_qy_witness(p256_base, f_128()) {}
    };

    MacBoundHiddenQMaterial make_mac_bound_hidden_q_material(
        const P256::ECPoint& Q) {

        using f_128 = GF2_128<>;

        f_128 gf;
        MACReference<f_128> mac_ref;
        SecureRandomEngine rng;

        MacBoundHiddenQMaterial material;

        uint8_t qx_bytes[32];
        uint8_t qy_bytes[32];

        p256_base.to_bytes_field(qx_bytes, Q.x);
        p256_base.to_bytes_field(qy_bytes, Q.y);

        // Public verifier/session MAC share and private prover MAC shares.
        mac_ref.sample(&material.a_v, 1, &rng);
        mac_ref.sample(material.ap_qx, 2, &rng);
        mac_ref.sample(material.ap_qy, 2, &rng);

        // Public MAC tags.
        mac_ref.compute(
            material.mac_qx,
            material.a_v,
            material.ap_qx,
            qx_bytes
        );

        mac_ref.compute(
            material.mac_qy,
            material.a_v,
            material.ap_qy,
            qy_bytes
        );

        // Private MAC witnesses.
        material.mac_qx_witness.compute_witness(material.ap_qx, qx_bytes);
        material.mac_qy_witness.compute_witness(material.ap_qy, qy_bytes);

        return material;
    }

    void fill_mac_bound_hidden_q_direct_device_binding_input(
        Dense<Fp256Base>& W,
        const P256::ECPoint& K,
        const P256::ECPoint& H,
        const P256::ECPoint& Q,
        const ScalarMul256WitnessValues<P256>& z_witness_values,
        const MacBoundHiddenQMaterial& material,
        bool prover = true) {

        using f_128 = GF2_128<>;

        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as
        // make_mac_bound_hidden_q_direct_device_binding_circuit().

        // Public K.
        filler.push_back(K.x);
        filler.push_back(K.y);

        // Public H.
        filler.push_back(H.x);
        filler.push_back(H.y);

        // Public MAC(Qx).
        fill_gf2k<f_128, Fp256Base>(
            material.mac_qx[0],
            filler,
            p256_base
        );

        fill_gf2k<f_128, Fp256Base>(
            material.mac_qx[1],
            filler,
            p256_base
        );

        // Public MAC(Qy).
        fill_gf2k<f_128, Fp256Base>(
            material.mac_qy[0],
            filler,
            p256_base
        );

        fill_gf2k<f_128, Fp256Base>(
            material.mac_qy[1],
            filler,
            p256_base
        );

        // Public a_v.
        fill_gf2k<f_128, Fp256Base>(
            material.a_v,
            filler,
            p256_base
        );

        if (prover) {
            // Private hidden Q.
            filler.push_back(Q.x);
            filler.push_back(Q.y);

            // Private zK scalar-multiplication witness.
            z_witness_values.fill_witness(filler);

            // Private MAC witnesses.
            material.mac_qx_witness.fill_witness(filler);
            material.mac_qy_witness.fill_witness(filler);
        }
    }

    // Committed Schnorr Protocol Circuit with fixed 128-bit scalar
    std::unique_ptr<Circuit<Fp256Base>>
    make_cschnorr_fixed_c_128_circuit(bool dump = true) {
        using CompilerBackendT = CompilerBackend<Fp256Base>;
        using LogicCircuit = Logic<Fp256Base, CompilerBackendT>;
        using DeviceBindingCircuit = P256DeviceBindingCircuit<LogicCircuit, P256>;
        using EltW = LogicCircuit::EltW;

        QuadCircuit<Fp256Base> Qc(p256_base);
        const CompilerBackendT cbk(&Qc);
        const LogicCircuit lc(&cbk, p256_base);

        DeviceBindingCircuit circuit(lc, p256);

        // Public inputs for the experiment:
        // T, R, Q.
        EltW tx = lc.eltw_input();
        EltW ty = lc.eltw_input();

        EltW rx = lc.eltw_input();
        EltW ry = lc.eltw_input();

        EltW qx = lc.eltw_input();
        EltW qy = lc.eltw_input();

        Qc.private_input();

        typename DeviceBindingCircuit::template FixedScalarMulWitness<128> cQ_witness;
        cQ_witness.input(lc);

        circuit.template verify_cschnorr_relation_fixed_c<128>(
            tx,
            ty,
            rx,
            ry,
            qx,
            qy,
            fixed_scalar_128_alternating(),
            cQ_witness
        );

        auto CIRCUIT = Qc.mkcircuit(1);
        if (dump) {
            dump_info("CSchnorr T = R + cQ fixed-128 circuit", Qc);
        }
        return CIRCUIT;
    }

    void fill_cschnorr_fixed_c_128_input(
        Dense<Fp256Base>& W,
        const P256::ECPoint& Q,
        const P256::ECPoint& R,
        const P256::ECPoint& T,
        const FixedScalarMulWitnessValues<P256, 128>& cQ_witness_values,
        bool prover = true
        ) {
        DenseFiller<Fp256Base> filler(W);

        filler.push_back(p256_base.one());

        // Public inputs, same order as make_cschnorr_fixed_c_128_circuit().
        filler.push_back(T.x);
        filler.push_back(T.y);

        filler.push_back(R.x);
        filler.push_back(R.y);

        filler.push_back(Q.x);
        filler.push_back(Q.y);

        if (prover) {
            cQ_witness_values.fill_witness(filler);
        }
    }

    // Mock data generation for the direct device-binding test.
    // Generates K, H, Q and witness values such that zK = H + Q.
    // Here K and Q are generated from scalar multiples of G only to obtain valid
    // P-256 points for testing. The circuit itself does not prove how K or Q were generated.
    void make_mock_direct_device_binding_values(
        P256::ECPoint& K,
        P256::ECPoint& H,
        P256::ECPoint& Q,
        ScalarMul256WitnessValues<P256>& z_witness_values) {
        
        using Field = Fp256Base;

        auto G = p256.generator();

        Field::N k_point_seed(17);
        Field::N q_point_seed(42);
        Field::N z_scalar(123456789);

        // K = 17G
        K = p256.scalar_multf(G, k_point_seed);
        p256.normalize(K);

        // Q = 42G
        Q = p256.scalar_multf(G, q_point_seed);
        p256.normalize(Q);

        // zK
        P256::ECPoint zK = p256.scalar_multf(K, z_scalar);
        p256.normalize(zK);

        // H = zK - Q
        P256::ECPoint negQ(Q.x, p256_base.negf(Q.y), p256_base.one());

        H = p256.addEf(zK, negQ);
        p256.normalize(H);

        z_witness_values =
            compute_scalar_mul_256_witness_values(p256, K, z_scalar);
    }

    void make_ecdsa_sized_direct_device_binding_values(
        P256::ECPoint& K,
        P256::ECPoint& H,
        P256::ECPoint& Q,
        ScalarMul256WitnessValues<P256>& z_witness_values) {
        
        using BaseField = Fp256Base;
        using ScalarField = Fp256Scalar;
        using Nat = BaseField::N;
        using ScalarElt = ScalarField::Elt;

        auto G = p256.generator();

        Nat x(
            StaticString("0x7a9b3c2d4e5f60718293a4b5c6d7e8f90123456789abcdef0011223344556677")
        );

        Nat e(
            StaticString("0x2c26b46b68ffc68ff99b453c1d30413413422d706483bfa0f98a5e886266e7ae")
        );

        Nat r(
            StaticString("0xc71bcbfb28bbe06299a225f057797aaf5f22669e90475de5f64176b2612671")
        );

        Nat s(
            StaticString("0x42ad2f2ec7b6e91360b53427690dddfe578c10d8cf480a66a6c2410ff4f6dd40")
        );

        // Q = xG
        Q = p256.scalar_multf(G, x);
        p256.normalize(Q);

        // Convert r, s, e to scalar field elements.
        ScalarElt r_fe = p256_scalar.to_montgomery(r);
        ScalarElt s_fe = p256_scalar.to_montgomery(s);
        ScalarElt e_fe = p256_scalar.to_montgomery(e);

        // Compute inverses in scalar field.
        ScalarElt r_inv_fe = r_fe;
        p256_scalar.invert(r_inv_fe);

        ScalarElt s_inv_fe = s_fe;
        p256_scalar.invert(s_inv_fe);

        // e_s_inv = e * s^{-1}
        ScalarElt e_s_inv_fe = p256_scalar.mulf(e_fe, s_inv_fe);

        // r_s_inv = r * s^{-1}
        ScalarElt r_s_inv_fe = p256_scalar.mulf(r_fe, s_inv_fe);

        // e_r_inv = e * r^{-1}
        ScalarElt e_r_inv_fe = p256_scalar.mulf(e_fe, r_inv_fe);

        // z = s * r^{-1}
        ScalarElt z_fe = p256_scalar.mulf(s_fe, r_inv_fe);

        // Convert scalar-field elements back to Nat for scalar_multf.
        Nat e_s_inv = p256_scalar.from_montgomery(e_s_inv_fe);
        Nat r_s_inv = p256_scalar.from_montgomery(r_s_inv_fe);
        Nat e_r_inv = p256_scalar.from_montgomery(e_r_inv_fe);
        Nat z = p256_scalar.from_montgomery(z_fe);

        // K = e*s^{-1}G + r*s^{-1}Q
        P256::ECPoint points_for_K[2] = {G, Q};
        Nat scalars_for_K[2] = {e_s_inv, r_s_inv};

        K = p256.scalar_multf(2, points_for_K, scalars_for_K);
        p256.normalize(K);

        // H = e*r^{-1}G
        H = p256.scalar_multf(G, e_r_inv);
        p256.normalize(H);

        // Witness for zK
        z_witness_values =
            compute_scalar_mul_256_witness_values(p256, K, z);
    }

    void make_real_ecdsa_derived_device_binding_values(
        P256::ECPoint& K,
        P256::ECPoint& H,
        P256::ECPoint& Q,
        ScalarMul256WitnessValues<P256>& z_witness_values) {

        using BaseField = Fp256Base;
        using ScalarField = Fp256Scalar;
        using Nat = BaseField::N;
        using ScalarElt = ScalarField::Elt;

        auto G = p256.generator();
        // values from https://www.rfc-editor.org/rfc/rfc6979.html
        // A.2.5.  ECDSA, 256 Bits (Prime Field)             
        // private key x                                    
        Nat x(StaticString("0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721"));
        // e = SHA-256 hash of ASCII "sample"
        Nat e(StaticString("0xAF2BDBE1AA9B6EC1E2ADE1D694F41FC71A831D0268E9891562113D8A62ADD1BF"));
        // r = RFC signature value r
        Nat r(StaticString("0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716"));
        // RFC signature component s                                                    
        Nat s(StaticString("0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8"));

        // Q = xG. The public key
        Q = P256::ECPoint(
            p256_base.of_string("0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6"),
            p256_base.of_string("0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299"),
            p256_base.one()
        );

        // Convert e, r, s into scalar-field elements modulo the P-256 group order.
        ScalarElt e_fe = p256_scalar.to_montgomery(e);
        ScalarElt r_fe = p256_scalar.to_montgomery(r);
        ScalarElt s_fe = p256_scalar.to_montgomery(s);

        // r^{-1}
        ScalarElt r_inv_fe = r_fe;
        p256_scalar.invert(r_inv_fe);

        // s^{-1}
        ScalarElt s_inv_fe = s_fe;
        p256_scalar.invert(s_inv_fe);

        // e*s^{-1}
        ScalarElt e_s_inv_fe = p256_scalar.mulf(e_fe, s_inv_fe);

        // r*s^{-1}
        ScalarElt r_s_inv_fe = p256_scalar.mulf(r_fe, s_inv_fe);

        // e*r^{-1}
        ScalarElt e_r_inv_fe = p256_scalar.mulf(e_fe, r_inv_fe);

        // z = s*r^{-1}
        ScalarElt z_fe = p256_scalar.mulf(s_fe, r_inv_fe);

        // Convert scalar-field elements back to Nat for p256.scalar_multf().
        Nat e_s_inv = p256_scalar.from_montgomery(e_s_inv_fe);
        Nat r_s_inv = p256_scalar.from_montgomery(r_s_inv_fe);
        Nat e_r_inv = p256_scalar.from_montgomery(e_r_inv_fe);
        Nat z = p256_scalar.from_montgomery(z_fe);

        // K = e*s^{-1}G + r*s^{-1}Q
        P256::ECPoint points_for_K[2] = {G, Q};
        Nat scalars_for_K[2] = {e_s_inv, r_s_inv};

        K = p256.scalar_multf(2, points_for_K, scalars_for_K);
        p256.normalize(K);

        // H = e*r^{-1}G
        H = p256.scalar_multf(G, e_r_inv);
        p256.normalize(H);

        // Witness for zK.
        z_witness_values = compute_scalar_mul_256_witness_values(p256, K, z);
    }

    // mock data generation for Committed Schnorr Protocol T = R + cQ
    void make_mock_cschnorr_values(
        P256::ECPoint& Q,
        P256::ECPoint& R,
        P256::ECPoint& T,
        FixedScalarMulWitnessValues<P256, 128>& cQ_witness_values
        ) {
        auto G = p256.generator();

        Fp256Base::N q_scalar(42);
        Fp256Base::N r_scalar(17);
        Fp256Base::N c = fixed_scalar_128_alternating(); // hardcoded c value with half of the bits set to 1, for testing

        Q = p256.scalar_multf(G, q_scalar); // Q = 42G
        p256.normalize(Q);

        R = p256.scalar_multf(G, r_scalar); // R = 17G
        p256.normalize(R);

        P256::ECPoint cQ = p256.scalar_multf(Q, c); // cQ = c * Q
        p256.normalize(cQ);

        T = p256.addEf(R, cQ); // T = R + cQ
        p256.normalize(T);

        cQ_witness_values =
            compute_scalar_mul_fixed_witness_values<P256, 128>(
                p256,
                Q,
                c
            );
    }


    // These are values for the backend, also in the testing of original longfellow repo (e.g. mdoc_signature_test.cc.):
    // These are proof-system parameters, not elliptic-curve points.
    // we need them for the run2_test_zk function which will tell us proof sizes
    static constexpr char kP256OmegaX[] =
    "112649224146410281873500457609690258373018840430489408729223714171582664"
    "680802";

    static constexpr char kP256OmegaY[] =
        "840879943585409076957404614278186605601821689971823787493130182544504602"
        "12908";

    static constexpr uint64_t kP256OmegaOrder = 1ull << 31;
    // helper for the test. wrapper that uses the mdoc_signature_test.cc run2_test_zk function
    void run_p256_zk_size_test(const Circuit<Fp256Base>& circuit,
                            Dense<Fp256Base>& W,
                            Dense<Fp256Base>& pub) {
        run2_test_zk(
            circuit,
            W,
            pub,
            p256_base,
            p256_base.of_string(kP256OmegaX),
            p256_base.of_string(kP256OmegaY),
            kP256OmegaOrder
        );
    }

    // === TESTS ===

    // SANITY AND WORKING CHECKS

    TEST(p256_device_binding, p256_scalar_mul_256_by_5) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        auto G = ec.generator();

        typename Field::N scalar(5);

        auto sw = compute_scalar_mul_256_witness_values(ec, G, scalar);

        typename EC::ECPoint fiveG;
        fiveG = ec.scalar_multf(G, scalar);
        ec.normalize(fiveG);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>::ScalarMulWitness cw;

        for (size_t i = 0; i < EC::kBits; ++i) {
            cw.bits[i] = lc.konst(sw.bits[i]);

            if (i < EC::kBits - 1) {
                cw.int_x[i] = lc.konst(sw.int_x[i]);
                cw.int_y[i] = lc.konst(sw.int_y[i]);
                cw.int_z[i] = lc.konst(sw.int_z[i]);
            }
        }

        auto gx = lc.konst(G.x);
        auto gy = lc.konst(G.y);
        auto five_gx = lc.konst(fiveG.x);
        auto five_gy = lc.konst(fiveG.y);

        circuit.verify_scalar_mul_256(gx, gy, five_gx, five_gy, cw);

        EXPECT_FALSE(ebk.assertion_failed());
    }

    // === 128-BIT EXPERIMENT ===
    TEST(p256_device_binding, p256_scalar_mul_128_by_5) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        auto G = ec.generator();

        typename Field::N scalar(5);

        auto sw = compute_scalar_mul_128_witness_values(ec, G, scalar);

        typename EC::ECPoint fiveG;
        fiveG = ec.scalar_multf(G, scalar);
        ec.normalize(fiveG);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>::ScalarMul128Witness cw;

        for (size_t i = 0; i < 128; ++i) {
            cw.bits[i] = lc.konst(sw.bits[i]);

            if (i < 127) {
                cw.int_x[i] = lc.konst(sw.int_x[i]);
                cw.int_y[i] = lc.konst(sw.int_y[i]);
                cw.int_z[i] = lc.konst(sw.int_z[i]);
            }
        }

        auto gx = lc.konst(G.x);
        auto gy = lc.konst(G.y);
        auto five_gx = lc.konst(fiveG.x);
        auto five_gy = lc.konst(fiveG.y);

        circuit.verify_scalar_mul_128(gx, gy, five_gx, five_gy, cw);

        EXPECT_FALSE(ebk.assertion_failed());
    }
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    TEST(p256_device_binding, p256_scalar_mul_256_fixed_alternating) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        auto G = ec.generator();
        typename Field::N fixed_scalar = fixed_scalar_256_alternating();

        auto sw =
            compute_scalar_mul_fixed_witness_values<EC, 256>(
                ec,
                G,
                fixed_scalar
            );

        typename EC::ECPoint scalarG;
        scalarG = ec.scalar_multf(G, fixed_scalar);
        ec.normalize(scalarG);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<256> cw;

        for (size_t i = 0; i < 255; ++i) {
            cw.int_x[i] = lc.konst(sw.int_x[i]);
            cw.int_y[i] = lc.konst(sw.int_y[i]);
            cw.int_z[i] = lc.konst(sw.int_z[i]);
        }

        circuit.template verify_scalar_mul_fixed<256>(
            lc.konst(G.x),
            lc.konst(G.y),
            lc.konst(scalarG.x),
            lc.konst(scalarG.y),
            fixed_scalar,
            cw
        );

        EXPECT_FALSE(ebk.assertion_failed());
    }

    TEST(p256_device_binding, p256_scalar_mul_128_fixed_alternating) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        auto G = ec.generator();
        typename Field::N fixed_scalar = fixed_scalar_128_alternating();

        auto sw =
            compute_scalar_mul_fixed_witness_values<EC, 128>(
                ec,
                G,
                fixed_scalar
            );

        typename EC::ECPoint scalarG;
        scalarG = ec.scalar_multf(G, fixed_scalar);
        ec.normalize(scalarG);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<128> cw;

        for (size_t i = 0; i < 127; ++i) {
            cw.int_x[i] = lc.konst(sw.int_x[i]);
            cw.int_y[i] = lc.konst(sw.int_y[i]);
            cw.int_z[i] = lc.konst(sw.int_z[i]);
        }

        circuit.template verify_scalar_mul_fixed<128>(
            lc.konst(G.x),
            lc.konst(G.y),
            lc.konst(scalarG.x),
            lc.konst(scalarG.y),
            fixed_scalar,
            cw
        );

        EXPECT_FALSE(ebk.assertion_failed());
    }
    // === FIXED-SCALAR EXPERIMENT END ===
    TEST(p256_device_binding, ignore_dummy) {
        using EC = P256;
        using Field = Fp256Base;
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_scalar_mul_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);
        typename EC::Field::N scalar(123456789); // some random scalar
        fill_scalar_mul_input(*W, scalar);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "Prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "Verify done");
    }
    
    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_256_by_scalar) {
        using EC = P256;
        using Field = Fp256Base;
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_scalar_mul_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);
        typename EC::Field::N scalar(123456789); // some random scalar
        fill_scalar_mul_input(*W, scalar);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "Prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "Verify done");
    }

    // === 128-BIT EXPERIMENT ===
    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_128_by_scalar) {
        using EC = P256;
        using Field = Fp256Base;

        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        typename EC::Field::N scalar(123456789);

        fill_scalar_mul_128_input(*W, scalar);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "128-bit scalar-mul prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "128-bit scalar-mul verifier done");
    }
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_256_fixed_alternating) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        fill_scalar_mul_256_fixed_input(*W, /*prover=*/true);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "256-bit fixed-scalar prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "256-bit fixed-scalar verifier done");
    }

    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_128_fixed_alternating) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        fill_scalar_mul_128_fixed_input(*W, /*prover=*/true);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "128-bit fixed-scalar prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "128-bit fixed-scalar verifier done");
    }

    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_256_fixed_all_ones) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_all_ones_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        fill_scalar_mul_256_fixed_all_ones_input(*W, /*prover=*/true);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "256-bit fixed-scalar all-ones prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "256-bit fixed-scalar all-ones verifier done");
    }

    TEST(p256_device_binding, prover_verifier_p256_scalar_mul_128_fixed_all_ones) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_all_ones_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        fill_scalar_mul_128_fixed_all_ones_input(*W, /*prover=*/true);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "128-bit fixed-scalar all-ones prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "128-bit fixed-scalar all-ones verifier done");
    }
    // === FIXED-SCALAR EXPERIMENT END ===

    TEST(p256_device_binding, direct_device_binding_mock_values) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        auto G = ec.generator();

        typename Field::N k_scalar(17);
        typename Field::N z_scalar(123456789);
        typename Field::N q_scalar(42);

        // K = 17G
        typename EC::ECPoint K;
        K = ec.scalar_multf(G, k_scalar);
        ec.normalize(K);

        // Q = 42G
        typename EC::ECPoint Q;
        Q = ec.scalar_multf(G, q_scalar);
        ec.normalize(Q);

        // zK
        typename EC::ECPoint zK;
        zK = ec.scalar_multf(K, z_scalar);
        ec.normalize(zK);

        // -Q
        typename EC::ECPoint negQ(Q.x, F.negf(Q.y), F.one());

        // H = zK - Q = zK + (-Q)
        typename EC::ECPoint H;
        ec.addE(H.x, H.y, H.z,
                zK.x, zK.y, zK.z,
                negQ.x, negQ.y, negQ.z);
        ec.normalize(H);

        // Witness for zK.
        auto z_witness_values =
            compute_scalar_mul_256_witness_values(ec, K, z_scalar);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>::ScalarMulWitness z_witness;

        for (size_t i = 0; i < EC::kBits; ++i) {
            z_witness.bits[i] = lc.konst(z_witness_values.bits[i]);

            if (i < EC::kBits - 1) {
                z_witness.int_x[i] = lc.konst(z_witness_values.int_x[i]);
                z_witness.int_y[i] = lc.konst(z_witness_values.int_y[i]);
                z_witness.int_z[i] = lc.konst(z_witness_values.int_z[i]);
            }
        }

        circuit.verify_direct_device_binding(
            lc.konst(K.x), lc.konst(K.y),
            lc.konst(H.x), lc.konst(H.y),
            lc.konst(Q.x), lc.konst(Q.y),
            z_witness
        );

        EXPECT_FALSE(ebk.assertion_failed());
    }

    //Committed Schnorr Protocol test without ZK
    TEST(p256_device_binding, cschnorr_fixed_c_128_relation) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<128> cQ_witness;

        for (size_t i = 0; i < 127; ++i) {
            cQ_witness.int_x[i] = lc.konst(cQ_witness_values.int_x[i]);
            cQ_witness.int_y[i] = lc.konst(cQ_witness_values.int_y[i]);
            cQ_witness.int_z[i] = lc.konst(cQ_witness_values.int_z[i]);
        }

        circuit.template verify_cschnorr_relation_fixed_c<128>(
            lc.konst(T.x),
            lc.konst(T.y),
            lc.konst(R.x),
            lc.konst(R.y),
            lc.konst(Q.x),
            lc.konst(Q.y),
            fixed_scalar_128_alternating(),
            cQ_witness
        );

        EXPECT_FALSE(ebk.assertion_failed());
    }

    TEST(p256_device_binding, cschnorr_fixed_c_128_rejects_wrong_T) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        // Corrupt T by replacing it with the generator.
        P256::ECPoint wrong_T = ec.generator();
        ec.normalize(wrong_T);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<128> cQ_witness;

        for (size_t i = 0; i < 127; ++i) {
            cQ_witness.int_x[i] = lc.konst(cQ_witness_values.int_x[i]);
            cQ_witness.int_y[i] = lc.konst(cQ_witness_values.int_y[i]);
            cQ_witness.int_z[i] = lc.konst(cQ_witness_values.int_z[i]);
        }

        circuit.template verify_cschnorr_relation_fixed_c<128>(
            lc.konst(wrong_T.x),
            lc.konst(wrong_T.y),
            lc.konst(R.x),
            lc.konst(R.y),
            lc.konst(Q.x),
            lc.konst(Q.y),
            fixed_scalar_128_alternating(),
            cQ_witness
        );

        EXPECT_TRUE(ebk.assertion_failed());
    }

    // Committed Schnorr Protocol end-to-end test with mock values
    TEST(p256_device_binding, prover_verifier_cschnorr_fixed_c_128) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_cschnorr_fixed_c_128_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        fill_cschnorr_fixed_c_128_input(
            *W,
            Q,
            R,
            T,
            cQ_witness_values,
            /*prover=*/true
        );

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "CSchnorr fixed-c 128 prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "CSchnorr fixed-c 128 verifier done");
    }
    
    // CSchnorr should reject wrong T
    TEST(p256_device_binding, direct_device_binding_rejects_wrong_h) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        // Corrupt H by replacing it with G.
        auto G = ec.generator();
        ec.normalize(G);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>::ScalarMulWitness z_witness;

        for (size_t i = 0; i < EC::kBits; ++i) {
            z_witness.bits[i] = lc.konst(z_witness_values.bits[i]);

            if (i < EC::kBits - 1) {
                z_witness.int_x[i] = lc.konst(z_witness_values.int_x[i]);
                z_witness.int_y[i] = lc.konst(z_witness_values.int_y[i]);
                z_witness.int_z[i] = lc.konst(z_witness_values.int_z[i]);
            }
        }

        circuit.verify_direct_device_binding(
            lc.konst(K.x), lc.konst(K.y),
            lc.konst(G.x), lc.konst(G.y),   // wrong H
            lc.konst(Q.x), lc.konst(Q.y),
            z_witness
        );

        EXPECT_TRUE(ebk.assertion_failed());
    }
    // CSchnorr should reject wrong R
    TEST(p256_device_binding, cschnorr_fixed_c_128_rejects_wrong_R) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        // Corrupt R by replacing it with 99G.
        P256::ECPoint wrong_R =
            ec.scalar_multf(ec.generator(), Field::N(99));
        ec.normalize(wrong_R);

        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<128> cQ_witness;

        for (size_t i = 0; i < 127; ++i) {
            cQ_witness.int_x[i] = lc.konst(cQ_witness_values.int_x[i]);
            cQ_witness.int_y[i] = lc.konst(cQ_witness_values.int_y[i]);
            cQ_witness.int_z[i] = lc.konst(cQ_witness_values.int_z[i]);
        }

        circuit.template verify_cschnorr_relation_fixed_c<128>(
            lc.konst(T.x),
            lc.konst(T.y),
            lc.konst(wrong_R.x),
            lc.konst(wrong_R.y),
            lc.konst(Q.x),
            lc.konst(Q.y),
            fixed_scalar_128_alternating(),
            cQ_witness
        );

        EXPECT_TRUE(ebk.assertion_failed());
    }
    // CSchnorr should reject wrong Q
    TEST(p256_device_binding, cschnorr_fixed_c_128_rejects_wrong_Q) {
        using EC = P256;
        using Field = Fp256Base;
        using EvalBackend = EvaluationBackend<Field>;
        using LogicCircuit = Logic<Field, EvalBackend>;

        const EC& ec = p256;
        const Field& F = ec.f_;
        const EvalBackend ebk(F, false);
        const LogicCircuit lc(&ebk, F);

        P256DeviceBindingCircuit<LogicCircuit, EC> circuit(lc, ec);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        // Corrupt Q by replacing it with 123G.
        P256::ECPoint wrong_Q =
            ec.scalar_multf(ec.generator(), Field::N(123));
        ec.normalize(wrong_Q);

        // Important: keep the original witness for cQ.
        // This should fail because the witness corresponds to original Q, not wrong_Q.
        typename P256DeviceBindingCircuit<LogicCircuit, EC>
            ::template FixedScalarMulWitness<128> cQ_witness;

        for (size_t i = 0; i < 127; ++i) {
            cQ_witness.int_x[i] = lc.konst(cQ_witness_values.int_x[i]);
            cQ_witness.int_y[i] = lc.konst(cQ_witness_values.int_y[i]);
            cQ_witness.int_z[i] = lc.konst(cQ_witness_values.int_z[i]);
        }

        circuit.template verify_cschnorr_relation_fixed_c<128>(
            lc.konst(T.x),
            lc.konst(T.y),
            lc.konst(R.x),
            lc.konst(R.y),
            lc.konst(wrong_Q.x),
            lc.konst(wrong_Q.y),
            fixed_scalar_128_alternating(),
            cQ_witness
        );

        EXPECT_TRUE(ebk.assertion_failed());
    }


    // PROVER-VERIFIER TESTS

    TEST(p256_device_binding, prover_verifier_direct_device_binding_mock_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_direct_device_binding_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        fill_direct_device_binding_input(*W, K, H, Q, z_witness_values);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "Direct device-binding prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "Direct device-binding verify done");
    }



    TEST(p256_device_binding, prover_verifier_direct_device_binding_ecdsa_sized_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_ecdsa_sized_direct_device_binding_values(
            K,
            H,
            Q,
            z_witness_values
        );

        fill_direct_device_binding_input(
            *W,
            K,
            H,
            Q,
            z_witness_values
        );

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "ECDSA-sized direct device-binding prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "ECDSA-sized direct device-binding verify done");
    }

    TEST(p256_device_binding, prover_verifier_direct_device_binding_mock_values_2) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_direct_device_binding_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        fill_direct_device_binding_input(*W, K, H, Q, z_witness_values);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "Direct device-binding prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "Direct device-binding verify done");
    }

    TEST(p256_device_binding, prover_verifier_direct_device_binding_real_ecdsa_derived_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_real_ecdsa_derived_device_binding_values(
            K,
            H,
            Q,
            z_witness_values
        );

        fill_direct_device_binding_input(
            *W,
            K,
            H,
            Q,
            z_witness_values
        );

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "Real-ECDSA-derived direct device-binding prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "Real-ECDSA-derived direct device-binding verify done");
    }

    TEST(p256_device_binding, prover_verifier_mac_bound_hidden_q_direct_device_binding_mock_values) {
        using EC = P256;
        using Field = Fp256Base;

        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_mac_bound_hidden_q_direct_device_binding_circuit();

        auto W = std::make_unique<Dense<Fp256Base>>(1, CIRCUIT->ninputs);

        typename EC::ECPoint K;
        typename EC::ECPoint H;
        typename EC::ECPoint Q;
        ScalarMul256WitnessValues<EC> z_witness_values;

        // Reuses your existing mock generator:
        // it constructs K,H,Q such that zK = H + Q.
        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        auto material = make_mac_bound_hidden_q_material(Q);

        fill_mac_bound_hidden_q_direct_device_binding_input(
            *W,
            K,
            H,
            Q,
            z_witness_values,
            material,
            /*prover=*/true
        );

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(CIRCUIT.get(), W->clone(), &pr, p256_base);
        log(INFO, "MAC-bound hidden-Q prover done");

        run_verifier<Fp256Base>(CIRCUIT.get(), std::move(W), pr, p256_base);
        log(INFO, "MAC-bound hidden-Q verifier done");
    }

    // tests for sizes using the run2_test_zk function from mdoc_signature_test.cc:
    TEST(p256_device_binding, zk_size_p256_scalar_mul_256_by_scalar) {
        using EC = P256;

        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        typename EC::Field::N scalar(123456789);

        fill_scalar_mul_input(W, scalar, /*prover=*/true);
        fill_scalar_mul_input(pub, scalar, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    // === 128-BIT EXPERIMENT ===
    TEST(p256_device_binding, zk_size_p256_scalar_mul_128_by_scalar) {
        using EC = P256;

        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        typename EC::Field::N scalar(123456789);

        fill_scalar_mul_128_input(W, scalar, /*prover=*/true);
        fill_scalar_mul_128_input(pub, scalar, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }
    // === 128-BIT EXPERIMENT END ===

    // === FIXED-SCALAR EXPERIMENT ===
    TEST(p256_device_binding, zk_size_p256_scalar_mul_256_fixed_alternating) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        fill_scalar_mul_256_fixed_input(W, /*prover=*/true);
        fill_scalar_mul_256_fixed_input(pub, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    TEST(p256_device_binding, zk_size_p256_scalar_mul_128_fixed_alternating) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        fill_scalar_mul_128_fixed_input(W, /*prover=*/true);
        fill_scalar_mul_128_fixed_input(pub, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    TEST(p256_device_binding, zk_size_p256_scalar_mul_256_fixed_all_ones) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_all_ones_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        fill_scalar_mul_256_fixed_all_ones_input(W, /*prover=*/true);
        fill_scalar_mul_256_fixed_all_ones_input(pub, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    TEST(p256_device_binding, zk_size_p256_scalar_mul_128_fixed_all_ones) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_all_ones_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        fill_scalar_mul_128_fixed_all_ones_input(W, /*prover=*/true);
        fill_scalar_mul_128_fixed_all_ones_input(pub, /*prover=*/false);

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }
    // === FIXED-SCALAR EXPERIMENT END ===

    TEST(p256_device_binding, zk_size_direct_device_binding_mock_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        fill_direct_device_binding_input(
            W,
            K,
            H,
            Q,
            z_witness_values,
            /*prover=*/true
        );

        fill_direct_device_binding_input(
            pub,
            K,
            H,
            Q,
            z_witness_values,
            /*prover=*/false
        );

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    TEST(p256_device_binding, zk_size_direct_device_binding_real_ecdsa_derived_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_real_ecdsa_derived_device_binding_values(
            K,
            H,
            Q,
            z_witness_values
        );

        fill_direct_device_binding_input(
            W,
            K,
            H,
            Q,
            z_witness_values,
            /*prover=*/true
        );

        fill_direct_device_binding_input(
            pub,
            K,
            H,
            Q,
            z_witness_values,
            /*prover=*/false
        );

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    TEST(p256_device_binding, zk_size_mac_bound_hidden_q_direct_device_binding_mock_values) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_mac_bound_hidden_q_direct_device_binding_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(K, H, Q, z_witness_values);

        auto material = make_mac_bound_hidden_q_material(Q);

        fill_mac_bound_hidden_q_direct_device_binding_input(
            W,
            K,
            H,
            Q,
            z_witness_values,
            material,
            /*prover=*/true
        );

        fill_mac_bound_hidden_q_direct_device_binding_input(
            pub,
            K,
            H,
            Q,
            z_witness_values,
            material,
            /*prover=*/false
        );

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }

    // Committed Schnorr Protocol size test:
    TEST(p256_device_binding, zk_size_cschnorr_fixed_c_128) {
        set_log_level(INFO);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_cschnorr_fixed_c_128_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(Q, R, T, cQ_witness_values);

        fill_cschnorr_fixed_c_128_input(
            W,
            Q,
            R,
            T,
            cQ_witness_values,
            /*prover=*/true
        );

        fill_cschnorr_fixed_c_128_input(
            pub,
            Q,
            R,
            T,
            cQ_witness_values,
            /*prover=*/false
        );

        run_p256_zk_size_test(*CIRCUIT, W, pub);
    }


    // == BENCHMARKS ==
    // ================================================================
    // Google Benchmark helpers
    // ================================================================

    std::unique_ptr<Dense<Fp256Base>>
    make_scalar_mul_256_input_for_benchmark(const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        Fp256Base::N scalar(123456789);
        fill_scalar_mul_input(*W, scalar, /*prover=*/true);

        return W;
    }

    std::unique_ptr<Dense<Fp256Base>>
    make_scalar_mul_128_input_for_benchmark(const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        Fp256Base::N scalar(123456789);
        fill_scalar_mul_128_input(*W, scalar, /*prover=*/true);

        return W;
    }

    std::unique_ptr<Dense<Fp256Base>>
    make_scalar_mul_128_fixed_input_for_benchmark(
        const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        fill_scalar_mul_128_fixed_input(*W, /*prover=*/true);

        return W;
    }

    std::unique_ptr<Dense<Fp256Base>>
    make_direct_device_binding_input_for_benchmark(
        const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(
            K,
            H,
            Q,
            z_witness_values
        );

        fill_direct_device_binding_input(
            *W,
            K,
            H,
            Q,
            z_witness_values,
            /*prover=*/true
        );

        return W;
    }

    std::unique_ptr<Dense<Fp256Base>>
    make_cschnorr_fixed_c_128_input_for_benchmark(
        const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(
            Q,
            R,
            T,
            cQ_witness_values
        );

        fill_cschnorr_fixed_c_128_input(
            *W,
            Q,
            R,
            T,
            cQ_witness_values,
            /*prover=*/true
        );

        return W;
    }

    // ================================================================
    // Helper-path prover benchmarks: run_prover / run_verifier
    // These measure the same helper path as your current unit tests.
    // They do NOT measure the full run2_test_zk proof-size path.
    // ================================================================

    static void BM_P256ScalarMul256_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_256_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_P256ScalarMul256_RunProver);

    static void BM_P256ScalarMul256_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_256_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_P256ScalarMul256_RunVerifier);

    static void BM_P256ScalarMul128_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_P256ScalarMul128_RunProver);

    static void BM_P256ScalarMul128_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_P256ScalarMul128_RunVerifier);

    static void BM_P256ScalarMul128Fixed_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_fixed_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_P256ScalarMul128Fixed_RunProver);

    static void BM_P256ScalarMul128Fixed_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_fixed_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_P256ScalarMul128Fixed_RunVerifier);

    static void BM_DirectDeviceBinding_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_direct_device_binding_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_DirectDeviceBinding_RunProver);

    static void BM_DirectDeviceBinding_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_direct_device_binding_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_direct_device_binding_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_DirectDeviceBinding_RunVerifier);

    static void BM_CSchnorrFixedC128_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_cschnorr_fixed_c_128_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_cschnorr_fixed_c_128_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_CSchnorrFixedC128_RunProver);

    static void BM_CSchnorrFixedC128_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_cschnorr_fixed_c_128_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_cschnorr_fixed_c_128_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_CSchnorrFixedC128_RunVerifier);

    std::unique_ptr<Dense<Fp256Base>>
    make_scalar_mul_256_fixed_input_for_benchmark(
        const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        fill_scalar_mul_256_fixed_input(*W, /*prover=*/true);

        return W;
    }

    std::unique_ptr<Dense<Fp256Base>>
    make_scalar_mul_128_fixed_all_ones_input_for_benchmark(
        const Circuit<Fp256Base>& circuit) {
        auto W = std::make_unique<Dense<Fp256Base>>(1, circuit.ninputs);

        fill_scalar_mul_128_fixed_all_ones_input(*W, /*prover=*/true);

        return W;
    }


    static void BM_P256ScalarMul256Fixed_RunProver(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_256_fixed_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_P256ScalarMul256Fixed_RunProver);

    static void BM_P256ScalarMul256Fixed_RunVerifier(benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_256_fixed_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_256_fixed_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_P256ScalarMul256Fixed_RunVerifier);

    static void BM_P256ScalarMul128FixedAllOnes_RunProver(
        benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_all_ones_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_fixed_all_ones_input_for_benchmark(*CIRCUIT);

        for (auto _ : state) {
            Proof<Fp256Base> pr(CIRCUIT->nl);

            run_prover<Fp256Base>(
                CIRCUIT.get(),
                W->clone(),
                &pr,
                p256_base
            );

            benchmark::DoNotOptimize(pr);
        }
    }
    BENCHMARK(BM_P256ScalarMul128FixedAllOnes_RunProver);

    static void BM_P256ScalarMul128FixedAllOnes_RunVerifier(
        benchmark::State& state) {
        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT =
            make_scalar_mul_128_fixed_all_ones_circuit();

        std::unique_ptr<Dense<Fp256Base>> W =
            make_scalar_mul_128_fixed_all_ones_input_for_benchmark(*CIRCUIT);

        Proof<Fp256Base> pr(CIRCUIT->nl);

        run_prover<Fp256Base>(
            CIRCUIT.get(),
            W->clone(),
            &pr,
            p256_base
        );

        for (auto _ : state) {
            state.PauseTiming();
            std::unique_ptr<Dense<Fp256Base>> W_verifier = W->clone();
            state.ResumeTiming();

            run_verifier<Fp256Base>(
                CIRCUIT.get(),
                std::move(W_verifier),
                pr,
                p256_base
            );
        }
    }
    BENCHMARK(BM_P256ScalarMul128FixedAllOnes_RunVerifier);
    static void BM_P256ScalarMul256_BuildCircuit(benchmark::State& state) {
    for (auto _ : state) {
        auto circuit = make_scalar_mul_circuit(false);
        benchmark::DoNotOptimize(circuit.get());
        benchmark::ClobberMemory();
    }
    }

    BENCHMARK(BM_P256ScalarMul256_BuildCircuit)->Unit(benchmark::kMillisecond);

    static void BM_P256ScalarMul128_BuildCircuit(benchmark::State& state) {
        for (auto _ : state) {
            auto circuit = make_scalar_mul_128_circuit(false);
            benchmark::DoNotOptimize(circuit.get());
            benchmark::ClobberMemory();
        }
    }
    BENCHMARK(BM_P256ScalarMul128_BuildCircuit)->Unit(benchmark::kMillisecond);

    static void BM_P256ScalarMul256Fixed_BuildCircuit(benchmark::State& state) {
        for (auto _ : state) {
            auto circuit = make_scalar_mul_256_fixed_circuit(false);
            benchmark::DoNotOptimize(circuit.get());
            benchmark::ClobberMemory();
        }
    }
    BENCHMARK(BM_P256ScalarMul256Fixed_BuildCircuit)->Unit(benchmark::kMillisecond);

    static void BM_P256ScalarMul128Fixed_BuildCircuit(benchmark::State& state) {
        for (auto _ : state) {
            auto circuit = make_scalar_mul_128_fixed_circuit(false);
            benchmark::DoNotOptimize(circuit.get());
            benchmark::ClobberMemory();
        }
    }
    BENCHMARK(BM_P256ScalarMul128Fixed_BuildCircuit)->Unit(benchmark::kMillisecond);

    static void BM_DirectDeviceBinding_BuildCircuit(benchmark::State& state) {
        for (auto _ : state) {
            auto circuit = make_direct_device_binding_circuit(false);
            benchmark::DoNotOptimize(circuit.get());
            benchmark::ClobberMemory();
        }
    }
    BENCHMARK(BM_DirectDeviceBinding_BuildCircuit)->Unit(benchmark::kMillisecond);

    static void BM_CSchnorrFixedC128_BuildCircuit(benchmark::State& state) {
        for (auto _ : state) {
            auto circuit = make_cschnorr_fixed_c_128_circuit(false);
            benchmark::DoNotOptimize(circuit.get());
            benchmark::ClobberMemory();
        }
    }
    BENCHMARK(BM_CSchnorrFixedC128_BuildCircuit)->Unit(benchmark::kMillisecond);

    // ================================================================
    // Full Longfellow ZK benchmarks
    // ================================================================
    // These benchmarks use the full ZK path:
    //   ZkProof + ZkProver + ZkVerifier + ReedSolomonFactory
    //
    // This is different from the lower-level helper path:
    //   Proof + run_prover + run_verifier
    //
    // Parameter choice:
    //   rate = 1/7
    //   queries = 132
    //
    // This matches the parameters used in the Longfellow ZK original repository.
    // ================================================================

    static constexpr size_t kFullZKRate = 7;
    static constexpr size_t kFullZKQueries = 132;

    using P256F2 = Fp2<Fp256Base>;
    using P256FftExtConvolutionFactory =
        FFTExtConvolutionFactory<Fp256Base, P256F2>;
    using P256RSFactory =
        ReedSolomonFactory<Fp256Base, P256FftExtConvolutionFactory>;

    static constexpr uint8_t kFullZKTranscriptLabel[] =
        "p256_device_binding_full_zk_bench";

    struct P256FullZKBackend {
        P256F2 f2;
        P256F2::Elt omega;
        P256FftExtConvolutionFactory fft;
        P256RSFactory rsf;

        P256FullZKBackend()
            : f2(p256_base),
            omega(f2.of_string(kP256OmegaX, kP256OmegaY)),
            fft(p256_base, f2, omega, kP256OmegaOrder),
            rsf(fft, p256_base) {}
    };

    using FullZKMakeCircuitFn =
        std::unique_ptr<Circuit<Fp256Base>> (*)();

    using FullZKFillInputFn =
        void (*)(const Circuit<Fp256Base>& circuit,
                Dense<Fp256Base>& W,
                bool prover);

    // ------------------------------------------------------------
    // Circuit makers
    // ------------------------------------------------------------

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_scalar_mul_256_circuit() {
        return make_scalar_mul_circuit(/*dump=*/false);
    }

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_scalar_mul_128_circuit() {
        return make_scalar_mul_128_circuit(/*dump=*/false);
    }

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_scalar_mul_256_fixed_circuit() {
        return make_scalar_mul_256_fixed_circuit(/*dump=*/false);
    }

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_scalar_mul_128_fixed_circuit() {
        return make_scalar_mul_128_fixed_circuit(/*dump=*/false);
    }

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_direct_device_binding_circuit() {
        return make_direct_device_binding_circuit(/*dump=*/false);
    }

    static std::unique_ptr<Circuit<Fp256Base>>
    make_full_zk_cschnorr_fixed_c_128_circuit() {
        return make_cschnorr_fixed_c_128_circuit(/*dump=*/false);
    }

    // ------------------------------------------------------------
    // Input fillers
    // ------------------------------------------------------------

    static void fill_full_zk_scalar_mul_256_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        Fp256Base::N scalar(123456789);
        fill_scalar_mul_input(W, scalar, prover);
    }

    static void fill_full_zk_scalar_mul_128_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        Fp256Base::N scalar(123456789);
        fill_scalar_mul_128_input(W, scalar, prover);
    }

    static void fill_full_zk_scalar_mul_256_fixed_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        fill_scalar_mul_256_fixed_input(W, prover);
    }

    static void fill_full_zk_scalar_mul_128_fixed_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        fill_scalar_mul_128_fixed_input(W, prover);
    }

    static void fill_full_zk_direct_device_binding_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        P256::ECPoint K;
        P256::ECPoint H;
        P256::ECPoint Q;
        ScalarMul256WitnessValues<P256> z_witness_values;

        make_mock_direct_device_binding_values(
            K,
            H,
            Q,
            z_witness_values
        );

        fill_direct_device_binding_input(
            W,
            K,
            H,
            Q,
            z_witness_values,
            prover
        );
    }

    static void fill_full_zk_cschnorr_fixed_c_128_input(
        const Circuit<Fp256Base>& circuit,
        Dense<Fp256Base>& W,
        bool prover) {
        (void)circuit;

        P256::ECPoint Q;
        P256::ECPoint R;
        P256::ECPoint T;
        FixedScalarMulWitnessValues<P256, 128> cQ_witness_values;

        make_mock_cschnorr_values(
            Q,
            R,
            T,
            cQ_witness_values
        );

        fill_cschnorr_fixed_c_128_input(
            W,
            Q,
            R,
            T,
            cQ_witness_values,
            prover
        );
    }

    // ------------------------------------------------------------
    // Generic full-ZK benchmark helpers
    // ------------------------------------------------------------

    static void run_full_zk_commit_benchmark(
        benchmark::State& state,
        FullZKMakeCircuitFn make_circuit,
        FullZKFillInputFn fill_input) {
        set_log_level(ERROR);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        fill_input(*CIRCUIT, W, /*prover=*/true);

        P256FullZKBackend backend;
        SecureRandomEngine rng;

        ZkProof<Fp256Base> zkpr(
            *CIRCUIT,
            kFullZKRate,
            kFullZKQueries
        );

        ZkProver<Fp256Base, P256RSFactory> prover(
            *CIRCUIT,
            p256_base,
            backend.rsf
        );

        state.counters["zk_rate"] = static_cast<double>(kFullZKRate);
        state.counters["zk_queries"] = static_cast<double>(kFullZKQueries);

        for (auto _ : state) {
            Transcript tp(
                const_cast<uint8_t*>(kFullZKTranscriptLabel),
                sizeof(kFullZKTranscriptLabel) - 1
            );

            prover.commit(zkpr, W, tp, rng);

            benchmark::DoNotOptimize(&zkpr);
            benchmark::ClobberMemory();
        }
    }

    static void run_full_zk_commit_prove_benchmark(
        benchmark::State& state,
        FullZKMakeCircuitFn make_circuit,
        FullZKFillInputFn fill_input) {
        set_log_level(ERROR);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        fill_input(*CIRCUIT, W, /*prover=*/true);

        P256FullZKBackend backend;
        SecureRandomEngine rng;

        ZkProof<Fp256Base> zkpr(
            *CIRCUIT,
            kFullZKRate,
            kFullZKQueries
        );

        ZkProver<Fp256Base, P256RSFactory> prover(
            *CIRCUIT,
            p256_base,
            backend.rsf
        );

        state.counters["zk_rate"] = static_cast<double>(kFullZKRate);
        state.counters["zk_queries"] = static_cast<double>(kFullZKQueries);

        for (auto _ : state) {
            Transcript tp(
                const_cast<uint8_t*>(kFullZKTranscriptLabel),
                sizeof(kFullZKTranscriptLabel) - 1
            );

            prover.commit(zkpr, W, tp, rng);
            prover.prove(zkpr, W, tp);

            benchmark::DoNotOptimize(&zkpr);
            benchmark::ClobberMemory();
        }
    }

    static void run_full_zk_verifier_benchmark(
        benchmark::State& state,
        FullZKMakeCircuitFn make_circuit,
        FullZKFillInputFn fill_input) {
        set_log_level(ERROR);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        fill_input(*CIRCUIT, W, /*prover=*/true);

        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);
        fill_input(*CIRCUIT, pub, /*prover=*/false);

        P256FullZKBackend backend;
        SecureRandomEngine rng;

        ZkProof<Fp256Base> zkpr(
            *CIRCUIT,
            kFullZKRate,
            kFullZKQueries
        );

        ZkProver<Fp256Base, P256RSFactory> prover(
            *CIRCUIT,
            p256_base,
            backend.rsf
        );

        {
            Transcript tp(
                const_cast<uint8_t*>(kFullZKTranscriptLabel),
                sizeof(kFullZKTranscriptLabel) - 1
            );

            prover.commit(zkpr, W, tp, rng);
            prover.prove(zkpr, W, tp);
        }

        ZkVerifier<Fp256Base, P256RSFactory> verifier(
            *CIRCUIT,
            backend.rsf,
            kFullZKRate,
            kFullZKQueries,
            p256_base
        );

        state.counters["zk_rate"] = static_cast<double>(kFullZKRate);
        state.counters["zk_queries"] = static_cast<double>(kFullZKQueries);

        for (auto _ : state) {
            Transcript tv(
                const_cast<uint8_t*>(kFullZKTranscriptLabel),
                sizeof(kFullZKTranscriptLabel) - 1
            );

            verifier.recv_commitment(zkpr, tv);
            verifier.verify(zkpr, pub, tv);

            benchmark::DoNotOptimize(&zkpr);
            benchmark::ClobberMemory();
        }
    }

    // ------------------------------------------------------------
    // Sanity tests: full ZK path accepts
    // ------------------------------------------------------------

    static void run_full_zk_acceptance_test(
        FullZKMakeCircuitFn make_circuit,
        FullZKFillInputFn fill_input) {
        set_log_level(ERROR);

        std::unique_ptr<Circuit<Fp256Base>> CIRCUIT = make_circuit();

        auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
        fill_input(*CIRCUIT, W, /*prover=*/true);

        auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);
        fill_input(*CIRCUIT, pub, /*prover=*/false);

        P256FullZKBackend backend;
        SecureRandomEngine rng;

        ZkProof<Fp256Base> zkpr(
            *CIRCUIT,
            kFullZKRate,
            kFullZKQueries
        );

        ZkProver<Fp256Base, P256RSFactory> prover(
            *CIRCUIT,
            p256_base,
            backend.rsf
        );

        Transcript tp(
            const_cast<uint8_t*>(kFullZKTranscriptLabel),
            sizeof(kFullZKTranscriptLabel) - 1
        );

        prover.commit(zkpr, W, tp, rng);
        prover.prove(zkpr, W, tp);

        ZkVerifier<Fp256Base, P256RSFactory> verifier(
            *CIRCUIT,
            backend.rsf,
            kFullZKRate,
            kFullZKQueries,
            p256_base
        );

        Transcript tv(
            const_cast<uint8_t*>(kFullZKTranscriptLabel),
            sizeof(kFullZKTranscriptLabel) - 1
        );

        verifier.recv_commitment(zkpr, tv);
        verifier.verify(zkpr, pub, tv);
    }

    TEST(p256_device_binding_full_zk, scalar_mul_256_accepts) {
        run_full_zk_acceptance_test(
            make_full_zk_scalar_mul_256_circuit,
            fill_full_zk_scalar_mul_256_input
        );
    }

    TEST(p256_device_binding_full_zk, direct_device_binding_accepts) {
        run_full_zk_acceptance_test(
            make_full_zk_direct_device_binding_circuit,
            fill_full_zk_direct_device_binding_input
        );
    }

    TEST(p256_device_binding_full_zk, cschnorr_fixed_c_128_accepts) {
        run_full_zk_acceptance_test(
            make_full_zk_cschnorr_fixed_c_128_circuit,
            fill_full_zk_cschnorr_fixed_c_128_input
        );
    }

    // ------------------------------------------------------------
    // Full-ZK commit benchmarks
    // ------------------------------------------------------------

    static void BM_FullZK_P256ScalarMul256_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_scalar_mul_256_circuit,
            fill_full_zk_scalar_mul_256_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256_Commit)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_scalar_mul_128_circuit,
            fill_full_zk_scalar_mul_128_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128_Commit)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul256Fixed_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_scalar_mul_256_fixed_circuit,
            fill_full_zk_scalar_mul_256_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256Fixed_Commit)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128Fixed_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_scalar_mul_128_fixed_circuit,
            fill_full_zk_scalar_mul_128_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128Fixed_Commit)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_DirectDeviceBinding_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_direct_device_binding_circuit,
            fill_full_zk_direct_device_binding_input
        );
    }
    BENCHMARK(BM_FullZK_DirectDeviceBinding_Commit)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_CSchnorrFixedC128_Commit(benchmark::State& state) {
        run_full_zk_commit_benchmark(
            state,
            make_full_zk_cschnorr_fixed_c_128_circuit,
            fill_full_zk_cschnorr_fixed_c_128_input
        );
    }
    BENCHMARK(BM_FullZK_CSchnorrFixedC128_Commit)
        ->Unit(benchmark::kMillisecond);

    // ------------------------------------------------------------
    // Full-ZK commit + prove benchmarks
    // ------------------------------------------------------------

    static void BM_FullZK_P256ScalarMul256_CommitProve(benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_scalar_mul_256_circuit,
            fill_full_zk_scalar_mul_256_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256_CommitProve)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128_CommitProve(benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_scalar_mul_128_circuit,
            fill_full_zk_scalar_mul_128_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128_CommitProve)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul256Fixed_CommitProve(
        benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_scalar_mul_256_fixed_circuit,
            fill_full_zk_scalar_mul_256_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256Fixed_CommitProve)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128Fixed_CommitProve(
        benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_scalar_mul_128_fixed_circuit,
            fill_full_zk_scalar_mul_128_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128Fixed_CommitProve)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_DirectDeviceBinding_CommitProve(
        benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_direct_device_binding_circuit,
            fill_full_zk_direct_device_binding_input
        );
    }
    BENCHMARK(BM_FullZK_DirectDeviceBinding_CommitProve)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_CSchnorrFixedC128_CommitProve(
        benchmark::State& state) {
        run_full_zk_commit_prove_benchmark(
            state,
            make_full_zk_cschnorr_fixed_c_128_circuit,
            fill_full_zk_cschnorr_fixed_c_128_input
        );
    }
    BENCHMARK(BM_FullZK_CSchnorrFixedC128_CommitProve)
        ->Unit(benchmark::kMillisecond);

    // ------------------------------------------------------------
    // Full-ZK verifier benchmarks
    // ------------------------------------------------------------

    static void BM_FullZK_P256ScalarMul256_Verifier(benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_scalar_mul_256_circuit,
            fill_full_zk_scalar_mul_256_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256_Verifier)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128_Verifier(benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_scalar_mul_128_circuit,
            fill_full_zk_scalar_mul_128_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128_Verifier)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul256Fixed_Verifier(
        benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_scalar_mul_256_fixed_circuit,
            fill_full_zk_scalar_mul_256_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul256Fixed_Verifier)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_P256ScalarMul128Fixed_Verifier(
        benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_scalar_mul_128_fixed_circuit,
            fill_full_zk_scalar_mul_128_fixed_input
        );
    }
    BENCHMARK(BM_FullZK_P256ScalarMul128Fixed_Verifier)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_DirectDeviceBinding_Verifier(benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_direct_device_binding_circuit,
            fill_full_zk_direct_device_binding_input
        );
    }
    BENCHMARK(BM_FullZK_DirectDeviceBinding_Verifier)
        ->Unit(benchmark::kMillisecond);

    static void BM_FullZK_CSchnorrFixedC128_Verifier(benchmark::State& state) {
        run_full_zk_verifier_benchmark(
            state,
            make_full_zk_cschnorr_fixed_c_128_circuit,
            fill_full_zk_cschnorr_fixed_c_128_input
        );
    }
    BENCHMARK(BM_FullZK_CSchnorrFixedC128_Verifier)
        ->Unit(benchmark::kMillisecond);



}  // namespace
}  // namespace proofs