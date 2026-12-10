# Targeted source/API review after candidate 4b3464

Status: static review of exact locked Lean, Mathlib and TauCeti sources.
This records source repairs, not a successful compiler result. No local
compiler was launched for this review.

## Concrete repairs in the quadratic comparison files

1. CoefficientCompact.ambientTameBilinear_eq_boundedLength now has
   `include hNeg hPos in`. Installed Lean Lean/Elab/MutualDef.lean,
   withHeaderSecVars, removes section hypotheses that occur neither in the
   declaration header nor in an explicit include. The proof uses both
   original exact-end hypotheses. Existing consumers already supply both.
2. EnergyComparison.tendsto_tameDensity_integral_difference now has
   `include normalize hO hi hNormalize hImage hLeft hNeg hPos in`.
   The same rule otherwise removes the original normalization and exact-end
   hypotheses used by its proof. The framed consumer already passes these
   arguments in this order. This restores the intended generic API.
3. EnergyQuadratic.tameDensity_eq_of_germ now finishes its local derivative
   equality with `rfl` after rewriting by he.mfderiv_eq. Exact Mathlib
   Geometry/Manifold/MFDeriv/Basic.lean rewrites to composition with a tangent
   space cast. Installed Lean Init/Tactics.lean specifies that rw only
   attempts reducible reflexivity. Ordinary reflexivity is exactly the
   completion used by the existing ContinuationBreakingPreglue/Coordinates
   theorem continuationNativeResidual_eq_of_germ.

## Exact-collar and reader helper repairs

PreglueBound.continuationStructure_eq_boundedLength explicitly includes
hNeg and hPos and omits the unused finite-dimensionality instance on E.
Its proof is an equality between the original coefficients at two clock
values; it uses both exact-collar identities and no finite-dimensionality.

PreglueBound.exists_uniform_tame_tangent_domination omits the unused
finite-dimensionality instance on A. The original
exists_continuation_tangent_domination requires finite-dimensionality of
the source model E, which is retained.

Readout.readout_velocity_error_le renames the unused explicit nonnegativity
binder hB to _hB. Its finite-dimensionality instance on X is retained:
the imported reference_subtracted_fderiv_apply includes that instance in
its actual signature.

WeightedL2.integral_sq_norm_eq_lpNorm_sq omits the unused NormedSpace ℝ V
instance. It constructs a real-valued Lp element from the norm, uses its real
L2 inner product, and does not use scalar multiplication on V.

## Narrow omissions in root-owned helpers

CompactImage.isCompact_fixedReadoutImage omits IsManifold I ∞ M and
ProperSpace (F × (Point →L[ℝ] F)). The original FixedCoefficients structure
carries neither assumption. Its proof uses the supplied compact feature set,
properness of X for the closed ball, and continuity of the readout.
ProperSpace X is retained.

VelocityL2.velocityErrorSq_aestronglyMeasurable omits ProperSpace X,
FiniteDimensional ℝ X, and IsManifold I ∞ M. Its smoothness hypotheses and
SmoothEmbedding require charted spaces only. Composition, conversion to
flat smoothness, continuity of the ambient derivative, and continuous
restricted-measure measurability use none of those three instances.
The original model and feature assumptions remain present in the subsequent
framed estimates. No linter is disabled.

## Other source/API checks

The locked APIs confirm the argument order and coercions for the real-exponent
Holder inequality, the global two-two Holder instance,
MemLp.integrable_norm_pow, MemLp.integrable_mul, continuous applications of
bilinear coefficients to almost everywhere strongly measurable maps,
integral_mono_ae, currying a two-form, normalization pullback composition,
uniform continuity on the compact coefficient carrier, and restricted-measure
strong measurability. DensityComparison is unchanged by this batch.

The additional review of SpliceIntegral, Preglue and PreglueEnergy checked
dominated-convergence argument order, eventual-equality direction, indicator
integrability, the width-two integral bound, measure-preserving translation
integrals, the ambient chart chain rule, translated derivative identities,
translation-germ transport of the manifold derivative, the autonomous
coefficient conversion, and both signs of the exterior/splice decomposition.
No further concrete source/API defect was identified in those files.

## Publication and limits

The workspace disconnected after the first repairs had been saved locally.
The complete batch was reconstructed from exact published parent
4b3464d8766ba6cf81202ddc2f9e63f5f5eb9cde through the GitHub connector.
Six repaired source hashes were compared with the responsible independent
agent's precomputed hashes. All eight old source hashes match the parent's
pinned SHA256 values. The helper changes only those eight source pins;
the workflow, audit root, contribution manifest and common gates are unchanged.

These corrections change no mathematical estimate, original correction norm,
physical map, full real-neck quantifier, nine-case paper constructor,
blueprint status, or predecessor list. The action remains Open. The candidate
requires successful fresh kernel and exhaustive audit evidence before
acceptance, and the published batch is subject to independent final diff review.

## Follow-up: complete the Holder pointwise inequality

The exact locked CompareExp theorem asks for a pointwise inequality.
In WeightedL2.lpNorm_smul_four_four_two the old
`simp only [norm_smul, NNReal.coe_one, one_mul]` reduces that goal to
a reflexive real inequality but does not prove it. Pinned Lean v4.36.0
Elab/Tactic/Simp.lean defines simpOnlyBuiltins to contain only eq_self and
iff_self, and disables the default simp theorems/simprocs for simp-only.
Meta/Tactic/Simp/Main.lean closes a goal only when simplification returns
True. There is no automatic reflexive-order completion in that proof.

The pointwise bound is now supplied directly by
`le_of_eq (norm_smul (a z) (f z))`, with only the unit coefficient
simplified. This is the same mathematical norm identity and introduces
no additional premise.

WeightedL2 also directly imports Mathlib.MeasureTheory.Function.L2Space,
because its norm-square proof explicitly uses the real L2 inner product and
L2.inner_def. The obvious existing route through StripGluingWeightedEnergy
imports that module privately. The direct import makes the proof dependency
explicit without relying on a possible alternative public import path.
The module was already a transitive byte dependency of the old source.

The complete new WeightedL2 source SHA256 is
`32b24f80dd09bbe98f0019ed2c43d65d81f73f4b41fe29b95ee7851359ceb9b7`.
Two reviewers independently computed this hash from the exact published
parent and the proposed two changes before publication. The evidence helper
changes only that source pin. All theorem statements, Paper/Family sources,
Audit, manifest, workflow and common gates are unchanged. This remains source
review evidence, not a successful compiler receipt.

Primary source checks used the locked Mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Lean v4.36.0:
- https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean
- https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Tactic/Simp.lean
- https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/Simp/Main.lean
