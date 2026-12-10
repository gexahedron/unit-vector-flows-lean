# Positive recovery smoothness: explicit function goals

Run 48601565607/1, job 149349305273, failed only at the two positive recovery ContDiffAt proofs. The original full decoded log is 153,377 bytes, SHA256 5044b9b2b17be271545b556942f8f23f92f003f93567b19963e045598551d542. After the original simplification, the goal retained the partially applied positiveOrdinaryAmbientDifference definition.

The repair explicitly changes each goal to the pointwise subtraction function given by that exposed definition, then uses the existing signed subtraction/product-negation normalization on the same helper proof. No sphereProductInclusion unfolding is added. Reversing the two exact proof-block changes restores every original59bd byte.

The ambient difference source is unchanged (SHA256269a460507e79d3824b495f7c6957f32de9dea91f5a92dc0b6537cb13cbb826b). All propositions, original C/Q, signed -R shift, numerical weight, tube radius, constants, import surface and compiler budgets remain. This is uncompiled source, not fresh or final audit acceptance.
