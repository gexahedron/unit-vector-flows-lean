# Retained-target retry2: selected original failure contexts

These are selected, exact timestamp-stripped contexts from completed job 149893739546 of run 48758995803/1. The complete original job and indexed incremental record remain internal. This document does not reproduce the repeated full local telescopes, original index, archive, or audit payload.

The producer is 7baf42f26cfcb6456b454ab061859ed30fbfbca2 and the immutable consumer is 8fa800bd5db863ddecbc60663b426d7e872856bc. The only failing owner is NativeCompactAutonomousRetainedFredholm. All eight error headers and six warning headers are retained below. The downstream missing declaration is recorded as an actual diagnostic, without asserting that it has an independent cause. No receipt checker was invoked and no fresh acceptance is claimed.

## first dependent-radius goal diagnostics

Original decoded-job lines 976–984; timestamp removal only. Exact selected bytes: 564; SHA256: 595d48958a5d400a411b836289d8471b69b89333b01f9a8148def16aa5366c52.

```text
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:177:42: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:177:54: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:172:70: unsolved goals
```

## first dependent-radius goal conclusion

Original decoded-job lines 1042–1055; timestamp removal only. Exact selected bytes: 677; SHA256: b49e19c5c277fa15582cb9901235688cb2ca24a2e9db799c9bf3b9b1d08b0ed2.

```text
S : SpatialStripTube Model δ C.planes := C.tube.withSmallerRadius r hr hrC
hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius)
hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius)
z : ℝ × ℝ
hz : z ∈ openStrip
x : D → R²
hx : x ∈ ball 0 S.radius
hxC : x ∈ ball 0 C.tube.radius
⊢ ↑(C.tube.tube_frame z x hxC) ∘SL
      K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)) ∘SL ↑(C.tube.tube_frame z x hxC).symm =
    if hx : x ∈ ball 0 r then
      ↑(C.tube.tube_frame z x ⋯) ∘SL
        K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)) ∘SL ↑(C.tube.tube_frame z x ⋯).symm
    else 0
```

## second dependent-radius goal diagnostics

Original decoded-job lines 1056–1064; timestamp removal only. Exact selected bytes: 564; SHA256: 3c40ef41bdd3a3f1cf257c14fad33ba536579f37ea77f3d8b153bc770c9ebd34.

```text
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:184:42: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:184:54: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:179:75: unsolved goals
```

## second dependent-radius goal and missing norm

Original decoded-job lines 1122–1148; timestamp removal only. Exact selected bytes: 1616; SHA256: 25c29ead0f37e7f4a9cbce58d3b3a3ca13d46d9d70ea413dc998a3599784f1bc.

```text
S : SpatialStripTube Model δ C.planes := C.tube.withSmallerRadius r hr hrC
hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius)
hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius)
hGnativeS : ∀ z ∈ openStrip, ∀ x ∈ ball 0 S.radius, G (C.background z, x) = S.continuationPrincipalInFrame K z x
z : ℝ × ℝ
hz : z ∈ openStrip
x : D → R²
hx : x ∈ ball 0 S.radius
hxC : x ∈ ball 0 C.tube.radius
⊢ (C.tube.tube_frame z x hxC)
      (((mfderiv% fun w => C.tube.tube (w, x)) z) (1, 0) +
        (K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)))
          (((mfderiv% fun w => C.tube.tube (w, x)) z) (0, 1) -
            Form.hamiltonianVectorField (fun y => K.hamiltonian (z, y)) (C.tube.tube (z, x)))) =
    if hx : x ∈ ball 0 r then
      (C.tube.tube_frame z x ⋯)
        (((mfderiv% fun w => C.tube.tube (w, x)) z) (1, 0) +
          (K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)))
            (((mfderiv% fun w => C.tube.tube (w, x)) z) (0, 1) -
              Form.hamiltonianVectorField (fun y => K.hamiltonian (z, y)) (C.tube.tube (z, x))))
    else 0
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:233:65: failed to synthesize instance of type class
  Norm (TangentSpace Model (stripMap (S.map b) z))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:234:6: failed to synthesize instance of type class
  Norm (TangentSpace Model (stripMap (S.map b) z))
```

## first normalization timeout

Original decoded-job lines 1151–1151; timestamp removal only. Exact selected bytes: 170; SHA256: 1b3565d2acd7d1d7d24ad7199e854157a840b49b22e699876256f4d6c881de8a.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:130:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached
```

## first unused dependent-if argument

Original decoded-job lines 1156–1160; timestamp removal only. Exact selected bytes: 288; SHA256: 1f3a6a69bd73bd895c65d73e8c4c729c122d6cbf8d47ed8c6e33921b899b8f3a.

```text
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:177:42: This simp argument is unused:
  dif_pos hx

Hint: Omit it from the simp argument list.
  [apply] simp only [SpatialStripTube.continuationPrincipalInFrame, S, SpatialStripTube.withSmallerRadius, dif_pos hxC]
```

## second unused dependent-if argument

Original decoded-job lines 1163–1168; timestamp removal only. Exact selected bytes: 297; SHA256: 99f4934b57f7d667f00516686962a3c394eb405beb21fe9bbd39d22b658e474e.

```text
warning: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:184:42: This simp argument is unused:
  dif_pos hx

Hint: Omit it from the simp argument list.
  [apply] simp only [SpatialStripTube.continuationZerothResidualInFrame, S, SpatialStripTube.withSmallerRadius,
    dif_pos hxC]
```

## later pointwise normalization timeout

Original decoded-job lines 1171–1171; timestamp removal only. Exact selected bytes: 171; SHA256: 2b5c1dac0bbaa5d475e5e8aeecaa8ee21923d0318e33d8220e485f36a2df8fb1.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:408:10: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached
```

## later theorem normalization timeout

Original decoded-job lines 1176–1176; timestamp removal only. Exact selected bytes: 170; SHA256: 452e739eb9dfcbde330ba636dab8dce6e202f1023b5e63955215aa49b49c5b1a.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:292:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached
```

## downstream missing declaration and build result

Original decoded-job lines 1181–1184; timestamp removal only. Exact selected bytes: 323; SHA256: 86e8d9341f088f2b6a860f6daa10c6a2621d0e698dfe99c2e8b1b07d0029460c.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:418:8: (kernel) unknown constant 'JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalAutonomousRetainedPacket'
Some required targets logged failures:
- JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm
error: build failed
```
