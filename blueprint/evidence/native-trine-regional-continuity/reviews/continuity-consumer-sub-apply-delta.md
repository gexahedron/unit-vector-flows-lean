# Independent review of the continuity consumer's subtraction lemma name

Date: 6 December 2026. Reviewer: `trine_class_design`, independently of the source author `frontier_review`.

**PASS for the exact one-name source correction.** This is a read-only source review, not compiler or artifact acceptance. No source was changed and no compiler, build, helper, test or acceptance path was run by this reviewer.

## Immutable source binding

- Proof: `d010a74756087defeed24f3642741535cae8a0d6`.
- Tree: `ceffe1629610cfc077501b1a6e522826c43cdaf2`.
- Parent: `0695576bfe0dd96ab302df074eccced557fc11ce`.
- Only changed path: `JainFirst/Pairwise/NativeTrineRegionalContinuity.lean`.
- Predecessor file SHA-256: `187ce6d5b323b5fb45ba27424f5f1cd3bcdb187e5af5e57effbed5c4d29944f8`.
- Corrected file SHA-256: `3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd`.

I independently read both Git blobs, verified the commit/tree/parent and sole changed path, and compared every byte. Exactly one occurrence of `BoundedContinuousFunction.sub_apply` becomes `sub_apply`, in the private uniform-distance estimate at line 103:

```lean
simpa only [dist_eq_norm, sub_apply] using
  (f - g).norm_coe_le_norm (s, (t : ℝ))
```

The working file matches the corrected immutable blob. Every other byte is unchanged, including public declarations, their statements and hypotheses, imports, flags, and all other proofs. No declaration or audit head is added or removed.

## Compiler diagnostic and original alias target

I read the failure context in `build/continuity-v4-failed-job.log`, SHA-256 `168c1a067a79ee6d1c3bf2f02e585281800ddd41dd25b320be77fa926a8d6d20`. Its explicit diagnostic at `NativeTrineRegionalContinuity.lean:103:30` says that `BoundedContinuousFunction.sub_apply` is deprecated and directs use of `sub_apply`. This failed v4 run supplies no acceptance.

Pinned mathlib is commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. I verified that the inspected `Mathlib/Topology/ContinuousMap/Bounded/Basic.lean` equals its pinned Git blob, SHA-256 `19b6ce1b6ccc545f77c0c931a192837cb1b75d3d40c08e936a334af81d9c9a2f`. Its subtraction section provides the `IsSubApply (α →ᵇ R)` instance and explicitly declares:

```lean
@[deprecated (since := "2026-10-20")] protected alias sub_apply := sub_apply
```

Thus the new name is precisely the old protected alias's target. `Mathlib/Algebra/Group/IsApply.lean` defines `IsSubApply.sub_apply` as `(f - g) x = f x - g x` and exposes the corresponding global subtraction alias through its additive declaration. For the existing bounded continuous readers `f` and `g`, the same pointwise subtraction identity is used. No new instance, estimate, mathematical assumption or weakened compiler flag is introduced.

A narrow scan of all seven owned roots finds no remaining `BoundedContinuousFunction.sub_apply` reference. This confirms only removal of the identified deprecated name; strict compilation of the corrected package and independent full-artifact acceptance remain required. The same compactified square, source gauges, original packets, full radius, same-C applications and mathematical contracts are unchanged.
