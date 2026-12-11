# Retained-target repair4: selected original failure contexts

These exact excerpts are from the original completed job149970277916 for run48781337026/1, proof8b44aa64ae3670e687b4fa8b55b7649ef0dd7e48. Only timestamp prefixes were removed. Each range is checked against the hash-exact indexed incremental record. The second diagnostic's repeated global telescope is omitted; its header, restriction locals and entire displayed equality are preserved. Commands, the full incremental/job/index and other original payloads are excluded.

## First coefficient equality: complete emitted context and goal

Original job lines 1002–1070; 3200 bytes, SHA256 `62aa33ed85f4beb0a2578acae7431f2be27ab0a4f5d04f871386b7f29d964bfd`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:172:70: unsolved goals
D : Type
inst✝¹² : Fintype D
B₀ B₁ H₀ H₁ N₀ N₁ : Type
inst✝¹¹ : NormedAddCommGroup B₀
inst✝¹⁰ : NormedSpace ℝ B₀
inst✝⁹ : FiniteDimensional ℝ B₀
inst✝⁸ : NormedAddCommGroup B₁
inst✝⁷ : NormedSpace ℝ B₁
inst✝⁶ : FiniteDimensional ℝ B₁
inst✝⁵ : TopologicalSpace H₀
I₀ : ModelWithCorners ℝ B₀ H₀
inst✝⁴ : TopologicalSpace H₁
I₁ : ModelWithCorners ℝ B₁ H₁
inst✝³ : TopologicalSpace N₀
inst✝² : ChartedSpace H₀ N₀
inst✝¹ : TopologicalSpace N₁
inst✝ : ChartedSpace H₁ N₁
j₀ : SmoothEmbedding I₀ Model ∞ N₀ (D → ↑UnitSphere)
j₁ : SmoothEmbedding I₁ Model ∞ N₁ (D → ↑UnitSphere)
A : StripData Form
K : ContinuationData Form
L₀ L₁ : Set (D → ↑UnitSphere)
input output : HamiltonianChord A L₀ L₁
v : ContinuationStrip K (fun x => range ⇑j₀) (fun x => range ⇑j₁) ↑input ↑output
δ R : ℝ
C : FixedSphereProductReadout j₀ j₁ v δ R
geometry : FixedSphereProductReadoutGeometry C
low high : BraneData Model (D → ↑UnitSphere)
hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low
hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high
hL₀ : low.support = L₀
hL₁ : high.support = L₁
hK : K = ContinuationData.ofStripData A
hδ : 0 < δ
G : Jet × (D → R²) → (D → R²) →L[ℝ] D → R²
F : Jet × (D → R²) → D → R²
hG : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 C.tube.radius)
hF : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 C.tube.radius)
hGnative :
  ∀ z ∈ openStrip, ∀ x ∈ ball 0 C.tube.radius, G (C.background z, x) = C.tube.continuationPrincipalInFrame K z x
hFnative :
  ∀ z ∈ openStrip, ∀ x ∈ ball 0 C.tube.radius, F (C.background z, x) = C.tube.continuationZerothResidualInFrame K z x
hi :
  ∀ (x : D → ↑UnitSphere) (w : TangentSpace Model x),
    ‖(d% ⇑(cobordismFixedBoundary_sphereProductInclusion D) x) w‖ = ‖(tangentSpaceCastModel Model x) w‖
r : ℝ
hr : r > 0
hrC : r ≤ C.tube.radius
B : ℝ
hB : B > 0
hBounds :
  ∀ (b : ↥(StripW1p δ C.planes 4)),
    C.tube.fullBoundedValue b ∈ ball 0 r →
      ∀ z ∈ Floer.closedStrip,
        ∀ (v_1 : TangentSpace Model (stripMap (C.tube.map b) z)),
          ‖(C.tube.frame b z) v_1‖ ≤ B * ‖(tangentSpaceCastModel Model (stripMap (C.tube.map b) z)) v_1‖ ∧
            ‖(tangentSpaceCastModel Model (stripMap (C.tube.map b) z)) v_1‖ ≤ B * ‖(C.tube.frame b z) v_1‖
S : SpatialStripTube Model δ C.planes := C.tube.withSmallerRadius r hr hrC
hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius)
hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius)
z : ℝ × ℝ
hz : z ∈ openStrip
x : D → R²
hx : x ∈ ball 0 r
hxC : x ∈ ball 0 C.tube.radius
⊢ ↑(C.tube.tube_frame z x hxC) ∘SL
      K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)) ∘SL ↑(C.tube.tube_frame z x hxC).symm =
    ↑(S.tube_frame z x ⋯) ∘SL K.complexStructure.tangentEndomorphism (z, S.tube (z, x)) ∘SL ↑(S.tube_frame z x ⋯).symm
```

## Second coefficient equality: diagnostic header

Original job lines 1071–1071; 94 bytes, SHA256 `a92e5a9791f6ed3cfd3f98954152142a78a8f725093a25413f6ffb14ee5fdb6c`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:180:75: unsolved goals
```

## Second coefficient equality: local restriction data and complete goal (repeated earlier telescope omitted)

Original job lines 1129–1147; 1059 bytes, SHA256 `16a7fdc63cb99341f38de36d6e043b1c8b2dc97d33e244bc510f6948eb62267b`.

```text
S : SpatialStripTube Model δ C.planes := C.tube.withSmallerRadius r hr hrC
hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius)
hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius)
hGnativeS : ∀ z ∈ openStrip, ∀ x ∈ ball 0 S.radius, G (C.background z, x) = S.continuationPrincipalInFrame K z x
z : ℝ × ℝ
hz : z ∈ openStrip
x : D → R²
hx : x ∈ ball 0 r
hxC : x ∈ ball 0 C.tube.radius
⊢ (C.tube.tube_frame z x hxC)
      (((mfderiv% fun w => C.tube.tube (w, x)) z) (1, 0) +
        (K.complexStructure.tangentEndomorphism (z, C.tube.tube (z, x)))
          (((mfderiv% fun w => C.tube.tube (w, x)) z) (0, 1) -
            Form.hamiltonianVectorField (fun y => K.hamiltonian (z, y)) (C.tube.tube (z, x)))) =
    (S.tube_frame z x ⋯)
      (((mfderiv% fun w => S.tube (w, x)) z) (1, 0) +
        (K.complexStructure.tangentEndomorphism (z, S.tube (z, x)))
          (((mfderiv% fun w => S.tube (w, x)) z) (0, 1) -
            Form.hamiltonianVectorField (fun y => K.hamiltonian (z, y)) (S.tube (z, x))))
```

## Existing deterministic timeout

Original job lines 1148–1148; 170 bytes, SHA256 `1b3565d2acd7d1d7d24ad7199e854157a840b49b22e699876256f4d6c881de8a`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:130:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached
```

## Downstream missing private helper

Original job lines 1153–1153; 272 bytes, SHA256 `3d1a9e25a43fe914ad88d1674f4b93686b71dd02dda6711710f31280c3b11164`.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:301:8: (kernel) unknown constant '_private.JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm.0.JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_restrictedAutonomousRealization'
```

The original build failed. The later collection, upload and checkpoint preservation succeeded. No fresh acceptance, failed receipt invocation or resource-limit increase is authorized by these observations.
