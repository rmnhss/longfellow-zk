# Experimental P-256 device-binding circuits.
# These are custom tests, not original Longfellow ECDSA tests.

proofs_add_tests(point_addition_test)
target_link_libraries(point_addition_test ec util)

proofs_add_tests(p256_device_binding_test)
target_link_libraries(p256_device_binding_test ec util)