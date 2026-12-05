# Retained proper-stage zero energy: source referee

**PASS — source mathematics and the full action contract.** Reviewed the complete three implementation sources below on 2026-12-05, including their final elaboration repairs. This is an independent source review, not a compilation, kernel/axiom-acceptance receipt or blueprint status claim. No Lean invocation, implementation edit, Git operation or blueprint mutation was performed by this referee.

| Source | SHA256 |
| --- | --- |
| `JainFirst/NativePairedCompletedZeroEnergyReadout.lean` | `e40efbed34ef31c17706ba78490fc14b76e8e1e580e4a0516e0be2564a5a0fae` |
| `JainFirst/Floer/V4/PairExistence/SphereProductStripLongitudinalL2.lean` | `5f2c608c44debd9d0558ae6686b1234a0c08d79bc439f6bf37968e4308557213` |
| `JainFirst/Pairwise/NativeSelectedStageZeroEnergy.lean` | `a48704f3c8c4ca0d5728a1a91c80e03181f6e69e0df2653c4172efc980defa98` |

## Exact contract and retained witnesses

`SelectedStageZero.selectedSection_zero_finiteEnergy` proves precisely `IntegrableOn (stripDensity (family.data stage) (C.chart.map b)) openStrip`, where `C` is the original `selectedSection` of the supplied ordinary family, original `StageWeight` delta, nonempty stage, full ordered chord pair and actual centre strip. It covers every state `b` in that same chart's full original region with that same completed section equal to zero. The statement assumes neither smoothness, energy nor a native-strip representative of the unknown state. No smaller region, tube radius, weight, new chart, independent physical representative or replacement complex structure is introduced.

The general `completedPhysicalSection_zero_finiteEnergy` uses the supplied `C`, positive original weight and actual height-Hamiltonian equality. The selected wrapper supplies positivity from `hw.1`; it derives the height branch from the actual full input chord and the empty-chord disjoint branch, without reselecting data. The literal map is definitionally `C.tube.map b`. The unchanged recovery theorem supplies smoothness, the original Hamiltonian equation, both original branes and both entire ordered chord paths for that map. The referenced recovery and geometry sources remain at `e810f59180c3b648308379e0e58a1b7124cb0154b5bc7051f5b28f1733c802db` and `f64be54dc30cc6f7d3f383d94c248eb77c97708de733fc31ed9812772ffbd544`.

## Integrability proof

The actual displacement's smoothness is derived from that same zero-recovery result and its geometric physical readout. The original positive-weight W1,4 raw jet then supplies unweighted L2 displacement and classical longitudinal derivative at the unchanged delta. Unknown-state smoothness is an intermediate conclusion, not an added premise of either public energy theorem.

The finite ambient reader `Lambda` is globally smooth. Its background feature range is compact because it is the image of the original compactified strip square. The exact retained background jets bound the feature's longitudinal derivative. The differential estimate is taken on the closed fibre ball of radius `norm (C.tube.fullBoundedValue b)`: this is a finite bound selected for an arbitrary already supplied state, with no restriction relative to the tube radius. The zero state is included. Constants may depend on that state; this action does not claim a uniform energy bound over all zeros.

Reference subtraction gives the actual reader velocity bounded by the original centre velocity plus `C*B*norm xi + C*norm xi_s`. Thus the bounded background velocity multiplies the L2 displacement; no positive constant is integrated on the infinite strip. Exact readback identities identify the centre reader with the original native centre strip and the displaced reader with the same literal unknown map. Local equality on the closed strip gives equality of the actual derivatives at interior points.

The reference L2 theorem uses finite energy only of the originally supplied native centre `u`. Its coercivity estimate uses the constant family with datum exactly `A`, not a round or limiting structure. Compact time and sphere product provide the uniform tame constant. Applying the existing estimate to `Jv` uses `J^2 v = -v` and invariance `omega(Jv,J^2 v) = omega(v,Jv)`, giving the correct positive sign. The original strip equation identifies this quadratic form with the original physical density. No unknown-zero energy is used.

Finally, `sphereProduct_stripFiniteEnergy_of_longitudinal_memLp` applies the actual recovered map's original equation and L2 ambient longitudinal derivative. Its maintained estimate controls the absolute original Hamiltonian-corrected density by a constant times the squared derivative norm, proving genuine integrability. This is stronger than asserting that a total real-valued integral exists.

## Repairs, audit and scope

The finalized support repairs preserve their public mathematical hypotheses and estimates. Reversing only the final adapter's centre-readback simp-name replacement (`FunLike.coe_zero`, `Pi.zero_apply`, `Function.comp_apply`) reproduces the initially reviewed adapter hash `fff6b0d103953bb3f802ffee66ca2b7f45336d04bc0dd81c4a5703f56da21850`; no public contract changed.

The audit source at `749a5f3f24db3bf3d756fd60b90d7d318ec79aeb7da9f2d460bed83a05f495e8` checks three exact owners and eight exported theorem heads. Its actual-origin inventory includes all private/generated declarations and recursively permits only `propext`, `Classical.choice`, `Quot.sound`. This describes the inspected audit contract, not its execution.

No mathematical or action-contract blocker was found at the pinned hashes. This closes the source-level finite-energy obligation for the recovered zeros; native sliced quotient coverage and smooth completed translation require their separate constructions and are not conclusions of this theorem.
