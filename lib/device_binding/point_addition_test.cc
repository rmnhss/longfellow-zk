#include "circuits/logic/evaluation_backend.h" //lets you evaluate constraints directly in a unit test.
#include "circuits/logic/logic.h" //here we have the lc.add() lc.mul() etc. methods to evaluate constraints in the test.
#include "ec/p256.h" // this gives us the P-256 curve object
#include "gtest/gtest.h" //for the testing


// same structure as verify_circuit.h, but instead of verifying a signature, we just test that the point addition constraints are correct.
namespace proofs {
namespace { //anonymous namespace for the test. Nothing outside of this file can see the PointAdditionCircuit class.

template <class LogicCircuit, class EC>
class PointAdditionCircuit {
  using EltW = typename LogicCircuit::EltW; //eltw are circuit field elements/wires.

 public:
    PointAdditionCircuit(const LogicCircuit& lc, const EC& ec) //constructor
      : lc_(lc), ec_(ec) {} //lc_ is the logic circuit, ec_ is the elliptic curve
    
    void verify_addition(EltW px, EltW py,
                         EltW qx, EltW qy,
                         EltW rx, EltW ry) const {
        // This method verifies that (rx,ry) = (px,py) + (qx,qy) using the same constraints as in verify_circuit.h.
        // The point addition constraints are implemented in the addE method below, which is copied from verify_circuit.h.
        // We also check that the input points are on the curve using the is_on_curve method, which is also copied from verify_circuit.h.
        auto one = lc_.konst(lc_.one()); // constant 1 in the circuit, used for projective coordinates.
        
        //these wires will receive the output of the addition formula, which should be equal to (rx,ry,1) in projective coordinates if the addition is correct.                    
        EltW out_x;
        EltW out_y;
        EltW out_z;

        // Check that the three points satisfy the curve equation:
        is_on_curve(px, py);
        is_on_curve(qx, qy);
        is_on_curve(rx, ry);
        // Perform the addition in projective coordinates, which gives us (out_x, out_y, out_z) = (px,py,1) + (qx,qy,1).
        addE(out_x, out_y, out_z,
             px, py, one,
             qx, qy, one);

        // Check that (out_x,out_y,out_z) = (rx,ry,1) using the point_equality method.
        point_equality(out_x, out_y, out_z, rx, ry);
    }

    void verify_doubling(EltW px, EltW py,
                         EltW rx, EltW ry) const {
        // This method verifies that (rx,ry) = 2*(px,py) using the same constraints as in verify_circuit.h.
        // The point doubling constraints are implemented in the doubleE method below, which is copied from verify_circuit.h.
        // We also check that the input point is on the curve using the is_on_curve method, which is also copied from verify_circuit.h.
        auto one = lc_.konst(lc_.one()); // constant 1 in the circuit, used for projective coordinates.

        //these wires will receive the output of the doubling formula, which should be equal to (rx,ry,1) in projective coordinates if the doubling is correct.                    
        EltW out_x;
        EltW out_y;
        EltW out_z;

        // Check that the input points are on the curve:
        is_on_curve(px, py);
        is_on_curve(rx, ry);

        // Perform the doubling in projective coordinates, which gives us (out_x, out_y, out_z) = 2*(px,py) in projective coordinates.
        doubleE(out_x, out_y, out_z,
             px, py, one);

        // Check that (out_x,out_y,out_z) = (rx,ry,1) using the point_equality method.
        point_equality(out_x, out_y, out_z, rx, ry);
    }

    void verify_fixed_scalar_mul_3(EltW px, EltW py, EltW rx, EltW ry) const {
        auto one = lc_.konst(lc_.one());

        EltW double_x;
        EltW double_y;
        EltW double_z;

        EltW out_x;
        EltW out_y;
        EltW out_z;

        is_on_curve(px, py);
        is_on_curve(rx, ry);

        // 2P
        doubleE(double_x, double_y, double_z,
                px, py, one);

        // 3P = 2P + P
        addE(out_x, out_y, out_z,
            double_x, double_y, double_z,
            px, py, one);

        point_equality(out_x, out_y, out_z, rx, ry);
    }

    void verify_fixed_scalar_mul_5(EltW px, EltW py, EltW rx, EltW ry) const {
        // This method verifies that (rx,ry) = 5*(px,py) using the same constraints as in verify_circuit.h.
        // We can implement 5*(px,py) as 2*(2*(px,py)) + (px,py)
        // We also check that the input point is on the curve using the is_on_curve method, which is also copied from verify_circuit.h.

        auto one = lc_.konst(lc_.one()); // constant 1 in the circuit, used for projective coordinates.

        //these wires will receive the output of the first doubling formula, which should be equal to 2*(px,py,1) in projective coordinates.                    
        EltW double_x;
        EltW double_y;
        EltW double_z;

        //these wires will receive the output of the second doubling formula, which should be equal to 4*(px,py,1) in projective coordinates.                    
        EltW double2_x;
        EltW double2_y;
        EltW double2_z;

        // these wires will receive the output of the final addition formula, which should be equal to (rx,ry,1) in projective coordinates if the addition is correct.
        EltW out_x;
        EltW out_y;
        EltW out_z;

        // Check that the input points are on the curve:
        is_on_curve(px, py);
        is_on_curve(rx, ry);

        // Perform the first doubling in projective coordinates, which gives us (double_x, double_y, double_z) = 2*(px,py) in projective coordinates.
        doubleE(double_x, double_y, double_z,
             px, py, one);

        // Perform the second doubling in projective coordinates, which gives us (double2_x, double2_y, double2_z) = 4*(px,py) in projective coordinates.
        doubleE(double2_x, double2_y, double2_z,
             double_x, double_y, double_z);
        
        // Now perform the addition (double2_x,double2_y,double2_z) + (px,py,1), which should give us (rx,ry,1) if 5*(px,py) = (rx,ry).
        addE(out_x, out_y, out_z,
             double2_x, double2_y, double2_z,
             px, py, one);
        
        // finally check the equality
        point_equality(out_x, out_y, out_z, rx, ry);
    }

    void verify_scalar_mul_2bit_1_to_3(EltW px, EltW py, EltW b0, EltW b1, EltW rx, EltW ry) const {
        // Verifies R = kP for k = b0 + 2*b1, only for k in {1,2,3}.
        // The bit pattern b1=0,b0=0 is unsupported because it would require
        // representing the identity point.
        auto one = lc_.konst(lc_.one()); // constant 1 in the circuit, used for projective coordinates.

        assert_bit(b0);
        assert_bit(b1);

        is_on_curve(px, py);
        is_on_curve(rx, ry);

        //2P
        EltW two_x;
        EltW two_y;
        EltW two_z;
        doubleE(two_x, two_y, two_z,
             px, py, one);
        
        //3P = 2P + P
        EltW three_x;
        EltW three_y;
        EltW three_z;
        addE(three_x, three_y, three_z,
             two_x, two_y, two_z,
             px, py, one);

        // select between 2P and 3P based on the value of b0 (if b0=0 we select 2P, if b0=1 we select 3P)
        EltW high_x = select(b0, three_x, two_x);
        EltW high_y = select(b0, three_y, two_y);
        EltW high_z = select(b0, three_z, two_z);

        // select final result:
        // if b1 = 1 -> high = either 2P or 3P depending on b0, if b1=0 -> select (px,py), i.e. P
        EltW final_x = select(b1, high_x, px);
        EltW final_y = select(b1, high_y, py);
        EltW final_z = select(b1, high_z, one);

        point_equality(final_x, final_y, final_z, rx, ry);
    }

    void verify_scalar_mul_3bit_topbit1(EltW px, EltW py, EltW b0, EltW b1, EltW rx, EltW ry) const {
        // Verifies R = kP for k = b0 + 2*b1 + 4, so k is in {4,5,6,7}.
        // The top bit is fixed to 1, so we start the computation from P and we always do the first doubling,
        // which gives us 2P, and then we conditionally add P for b1 and conditionally add P again for b0.
        auto one = lc_.konst(lc_.one());

        assert_bit(b0);
        assert_bit(b1);

        is_on_curve(px, py);
        is_on_curve(rx, ry);

        // Start from P because top bit is fixed to 1.
        // First doubling: acc = 2P
        EltW acc2_x;
        EltW acc2_y;
        EltW acc2_z;

        doubleE(acc2_x, acc2_y, acc2_z, px, py, one);

        // Conditional add for b1:
        // added = 2P + P = 3P
        EltW acc3_x;
        EltW acc3_y;
        EltW acc3_z;

        addE(acc3_x, acc3_y, acc3_z,
            acc2_x, acc2_y, acc2_z,
            px, py, one);

        // acc_after_b1 = b1 ? 3P : 2P
        // here we select between 2P and 3P based on the value of b1 (if b1=0 we select 2P, if b1=1 we select 3P)
        EltW acc_b1_x = select(b1, acc3_x, acc2_x);
        EltW acc_b1_y = select(b1, acc3_y, acc2_y);
        EltW acc_b1_z = select(b1, acc3_z, acc2_z);

        // Second doubling:
        // if previous was 2P -> 4P
        // if previous was 3P -> 6P
        EltW doubled_x;
        EltW doubled_y;
        EltW doubled_z;

        doubleE(doubled_x, doubled_y, doubled_z,
                acc_b1_x, acc_b1_y, acc_b1_z);

        // Conditional add for b0:
        // if b0 = 1, add P, else keep the doubled point
        EltW added_x;
        EltW added_y;
        EltW added_z;

        addE(added_x, added_y, added_z,
            doubled_x, doubled_y, doubled_z,
            px, py, one);

        EltW final_x = select(b0, added_x, doubled_x);
        EltW final_y = select(b0, added_y, doubled_y);
        EltW final_z = select(b0, added_z, doubled_z);

        point_equality(final_x, final_y, final_z, rx, ry);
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

    // auxiliar methods for the verify_scalar_mul_2bit_nonzero test,
    // which implements a 2-bit scalar multiplication with a nonzero scalar (so either 2P or 3P).
    // this method implements a simple 2-bit selector, which returns if_true if b=1 and if_false if b=0.
    EltW select(EltW b, EltW if_true, EltW if_false) const {
        auto one = lc_.konst(lc_.one());
        return lc_.add(
            lc_.mul(b, if_true),
            lc_.mul(lc_.sub(one, b), if_false));
    }
    // this method checks that b is a bit (0 or 1) by enforcing the constraint b*(b-1)=0.
    void assert_bit(EltW b) const {
        auto zero = lc_.konst(lc_.zero());
        auto one = lc_.konst(lc_.one());
        // b * (b - 1) = 0
        lc_.assert_eq(lc_.mul(b, lc_.sub(b, one)), zero);
    }


};

// This test checks that the point addition constraints correctly compute the sum of two points on the P-256 curve.
// We test that G + G = 2G, where G is the generator of the curve.
// The expected output is that the assertion in the circuit does not fail, which means that the point addition constraints are correct.

TEST(point_addition, p256_generator_plus_generator) {
  using EC = P256; //the elliptic curve we are using, in this case P-256
  using Field = Fp256Base; //field where coordinates of the curve live, in this case Fp256Base
  using EvalBackend = EvaluationBackend<Field>; //this is the class that allows us to evaluate constraints directly in the test without needing to generate a proof.
  using LogicCircuit = Logic<Field, EvalBackend>; //lf logic is the class that gives us the lc.add() and lc.mul() methods to evaluate constraints in the test.

  const EC& ec = p256;
  // same as in verify_test.cc, we need to create a logic circuit
  // with an evaluation backend in order to evaluate the constraints directly in the test.
  const Field& F = ec.f_;
  const EvalBackend ebk(F, false); // false disables abort-on-assertion-failure, so negative tests can inspect ebk.assertion_failed().
  const LogicCircuit lc(&ebk, F);
  PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

  auto G = ec.generator();
  // compute 2G outside the circuit:
  typename EC::ECPoint twoG;
  ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z); //gives projective coordinates
  ec.normalize(twoG); //converts to affine coordinates, so twoG.z should be 1.

  auto gx = lc.konst(G.x); //create a constant wire in the circuit for G.x
  auto gy = lc.konst(G.y); //create a constant wire in the circuit for G.y
  auto two_gx = lc.konst(twoG.x); //create a constant wire in the circuit for (2G).x
  auto two_gy = lc.konst(twoG.y); //create a constant wire in the circuit for (2G).y

  circuit.verify_addition(gx, gy, gx, gy, two_gx, two_gy);

  EXPECT_FALSE(ebk.assertion_failed());
}

//failing test, checks that if we give the wrong output for the addition, the assertion fails.
// In this case we claim that G + 2G = G, which is false, so the assertion should fail.
TEST(point_addition, p256_generator_plus_twog_generator_wrong_result_fails) {
  using EC = P256;
  using Field = Fp256Base;
  using EvalBackend = EvaluationBackend<Field>;
  using LogicCircuit = Logic<Field, EvalBackend>;

  const EC& ec = p256;
  const Field& F = ec.f_;

  const EvalBackend ebk(F, false);
  const LogicCircuit lc(&ebk, F);

  PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

  auto G = ec.generator();

  typename EC::ECPoint twoG;
  ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
  ec.normalize(twoG);

  auto gx = lc.konst(G.x);
  auto gy = lc.konst(G.y);
  auto two_gx = lc.konst(twoG.x);
  auto two_gy = lc.konst(twoG.y);

  // False claim: G + 2G = G.
  circuit.verify_addition(gx, gy, two_gx, two_gy, gx, gy);

  EXPECT_TRUE(ebk.assertion_failed());
}

TEST(point_addition, p256_generator_plus_twog_equals_threeg){
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);
    typename EC::ECPoint threeG;
    ec.addE(threeG.x, threeG.y, threeG.z, G.x, G.y, G.z, twoG.x, twoG.y, twoG.z);
    ec.normalize(threeG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto two_gx = lc.konst(twoG.x);
    auto two_gy = lc.konst(twoG.y);
    auto three_gx = lc.konst(threeG.x);
    auto three_gy = lc.konst(threeG.y);

    circuit.verify_addition(gx, gy, two_gx, two_gy, three_gx, three_gy);
    EXPECT_FALSE(ebk.assertion_failed());
}

TEST(point_doubling, p256_generator_doubled_equals_twog){
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto two_gx = lc.konst(twoG.x);
    auto two_gy = lc.konst(twoG.y);

    circuit.verify_doubling(gx, gy, two_gx, two_gy);
    EXPECT_FALSE(ebk.assertion_failed());
}

TEST(hardcoded_multiplication, p256_hardcoded_scalar_mult_by_3){
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);
    typename EC::ECPoint threeG;
    ec.addE(threeG.x, threeG.y, threeG.z, G.x, G.y, G.z, twoG.x, twoG.y, twoG.z);
    ec.normalize(threeG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto three_gx = lc.konst(threeG.x);
    auto three_gy = lc.konst(threeG.y);

    // Check that 3*G = 2*G + G.
    circuit.verify_fixed_scalar_mul_3(gx, gy, three_gx, three_gy);
    EXPECT_FALSE(ebk.assertion_failed());
}

TEST(hardcoded_multiplication, p256_hardcoded_scalar_mult_by_5){
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);
    typename EC::ECPoint fourG;
    ec.doubleE(fourG.x, fourG.y, fourG.z, twoG.x, twoG.y, twoG.z);
    ec.normalize(fourG);

    typename EC::ECPoint fiveG;
    ec.addE(fiveG.x, fiveG.y, fiveG.z, G.x, G.y, G.z, fourG.x, fourG.y, fourG.z);
    ec.normalize(fiveG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto five_gx = lc.konst(fiveG.x);
    auto five_gy = lc.konst(fiveG.y);

    // Check that 5*G = 4*G + G.
    circuit.verify_fixed_scalar_mul_5(gx, gy, five_gx, five_gy);
    EXPECT_FALSE(ebk.assertion_failed());
}

TEST(scalar_multiplication, p256_scalar_mult_2bit_nonzero){
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);
    typename EC::ECPoint threeG;
    ec.addE(threeG.x, threeG.y, threeG.z, G.x, G.y, G.z, twoG.x, twoG.y, twoG.z);
    ec.normalize(threeG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto two_gx = lc.konst(twoG.x);
    auto two_gy = lc.konst(twoG.y);
    auto three_gx = lc.konst(threeG.x);
    auto three_gy = lc.konst(threeG.y);

    // Check that 2*G or 3*G is selected based on the value of the bits b0 and b1.
    // If b1=0 we select G (so the result should be G), if b1=1 and b0=0 we select 2G, if b1=1 and b0=1 we select 3G.

    // k = 1: b0=1, b1=0 -> G
    auto b0_k1 = lc.konst(lc.one());
    auto b1_k1 = lc.konst(lc.zero());
    circuit.verify_scalar_mul_2bit_1_to_3(gx, gy, b0_k1, b1_k1, gx, gy);
    EXPECT_FALSE(ebk.assertion_failed());

    // k = 2: b0=0, b1=1 -> 2G
    auto b0_k2 = lc.konst(lc.zero());
    auto b1_k2 = lc.konst(lc.one());
    circuit.verify_scalar_mul_2bit_1_to_3(gx, gy, b0_k2, b1_k2, two_gx, two_gy);
    EXPECT_FALSE(ebk.assertion_failed());

    // k = 3: b0=1, b1=1 -> 3G
    auto b0_k3 = lc.konst(lc.one());
    auto b1_k3 = lc.konst(lc.one());
    circuit.verify_scalar_mul_2bit_1_to_3(gx, gy, b0_k3, b1_k3, three_gx, three_gy);
    EXPECT_FALSE(ebk.assertion_failed());
}

TEST(scalar_multiplication, p256_scalar_mult_2bit_wrong_result_fails) {
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);

    typename EC::ECPoint threeG;
    ec.addE(threeG.x, threeG.y, threeG.z,
            G.x, G.y, G.z,
            twoG.x, twoG.y, twoG.z);
    ec.normalize(threeG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto two_gx = lc.konst(twoG.x);
    auto two_gy = lc.konst(twoG.y);

    // k = 3, but falsely claim result is 2G.
    auto b0 = lc.konst(lc.one());
    auto b1 = lc.konst(lc.one());

    circuit.verify_scalar_mul_2bit_1_to_3(gx, gy, b0, b1, two_gx, two_gy);

    EXPECT_TRUE(ebk.assertion_failed());
}

TEST(scalar_multiplication, p256_scalar_mult_2bit_invalid_bit_fails) {
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);

    auto two = lc.konst(F.of_scalar(2)); 
    auto one = lc.konst(lc.one());

    circuit.verify_scalar_mul_2bit_1_to_3(gx, gy, two, one, gx, gy);

    EXPECT_TRUE(ebk.assertion_failed());
}

TEST(scalar_multiplication, p256_scalar_mult_3bit_topbit1) {
    using EC = P256;
    using Field = Fp256Base;
    using EvalBackend = EvaluationBackend<Field>;
    using LogicCircuit = Logic<Field, EvalBackend>;

    const EC& ec = p256;
    const Field& F = ec.f_;
    const EvalBackend ebk(F, false);
    const LogicCircuit lc(&ebk, F);

    PointAdditionCircuit<LogicCircuit, EC> circuit(lc, ec);

    auto G = ec.generator();

    typename EC::ECPoint twoG;
    ec.doubleE(twoG.x, twoG.y, twoG.z, G.x, G.y, G.z);
    ec.normalize(twoG);
    typename EC::ECPoint threeG;
    ec.addE(threeG.x, threeG.y, threeG.z,
            G.x, G.y, G.z,
            twoG.x, twoG.y, twoG.z);
    ec.normalize(threeG);
    typename EC::ECPoint fourG;
    ec.doubleE(fourG.x, fourG.y, fourG.z,
              twoG.x, twoG.y, twoG.z);
    ec.normalize(fourG);
    typename EC::ECPoint fiveG;
    ec.addE(fiveG.x, fiveG.y, fiveG.z,
            G.x, G.y, G.z,
            fourG.x, fourG.y, fourG.z);
    ec.normalize(fiveG);
    typename EC::ECPoint sixG;
    ec.addE(sixG.x, sixG.y, sixG.z,
            twoG.x, twoG.y, twoG.z,
            fourG.x, fourG.y, fourG.z);
    ec.normalize(sixG);
    typename EC::ECPoint sevenG;
    ec.addE(sevenG.x, sevenG.y, sevenG.z,
            threeG.x, threeG.y, threeG.z,
            fourG.x, fourG.y, fourG.z);
    ec.normalize(sevenG);

    auto gx = lc.konst(G.x);
    auto gy = lc.konst(G.y);
    auto five_gx = lc.konst(fiveG.x);
    auto five_gy = lc.konst(fiveG.y);
    auto six_gx = lc.konst(sixG.x);
    auto six_gy = lc.konst(sixG.y);
    auto seven_gx = lc.konst(sevenG.x);
    auto seven_gy = lc.konst(sevenG.y);
    
    // Check that 5*G or 6*G or 7*G is selected based on the value of the bits b0 and b1 (b2 is fixed to 1).
    // If b1=0 and b0=0 we select 4G, if b1=0 and b0=1 we select 5G, if b1=1 and b0=0 we select 6G, if b1=1 and b0=1 we select 7G.
    // k = 5: b0=1, b1=0, b2=1 -> 5G
    auto b0_k5 = lc.konst(lc.one());
    auto b1_k5 = lc.konst(lc.zero());
    circuit.verify_scalar_mul_3bit_topbit1(gx, gy, b0_k5, b1_k5, five_gx, five_gy);
    EXPECT_FALSE(ebk.assertion_failed());

    // k = 6: b0=0, b1=1, b2=1 -> 6G
    auto b0_k6 = lc.konst(lc.zero());
    auto b1_k6 = lc.konst(lc.one());
    circuit.verify_scalar_mul_3bit_topbit1(gx, gy, b0_k6, b1_k6, six_gx, six_gy);
    EXPECT_FALSE(ebk.assertion_failed());

    // k = 7: b0=1, b1=1, b2=1 -> 7G
    auto b0_k7 = lc.konst(lc.one());
    auto b1_k7 = lc.konst(lc.one());
    circuit.verify_scalar_mul_3bit_topbit1(gx, gy, b0_k7, b1_k7, seven_gx, seven_gy);
    EXPECT_FALSE(ebk.assertion_failed());
    }
}  // namespace
}  // namespace proofs