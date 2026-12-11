# Exact public interface excerpts for compact nonzero-H ambient reuse

These are literal excerpts of already public source. The adjacent findings record pins complete files. No raw runner evidence is reproduced.

## exists_negative_ordinaryAmbientDifference_halfStrip

Source: `45d00a0e0cefcfea5cf6035dda0264f8a481bb1c`, `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryHalfStrip.lean`.

```lean
theorem exists_negative_ordinaryAmbientDifference_halfStrip
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop,
        (∀ z ∈ closedStrip, z.1 ≤ -(R / 4) →
          ‖negativeOrdinaryAmbientDifference C w u i R z‖ ≤
            B * Real.exp (-(rate * (R / 4)))) ∧
        (∀ z ∈ openStrip, z.1 ≤ -(R / 4) →
          ‖negativeOrdinaryAmbientDifference C w u i R z‖ +
            ‖fderiv ℝ (negativeOrdinaryAmbientDifference C w u i R) z‖ ≤
              B * Real.exp (-(rate * (R / 4))))
```

## exists_positive_ordinaryAmbientDifference_halfStrip

Source: `45d00a0e0cefcfea5cf6035dda0264f8a481bb1c`, `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryHalfStrip.lean`.

```lean
theorem exists_positive_ordinaryAmbientDifference_halfStrip
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop,
        (∀ z ∈ closedStrip, R / 4 ≤ z.1 →
          ‖positiveOrdinaryAmbientDifference C w u i R z‖ ≤
            B * Real.exp (-(rate * (R / 4)))) ∧
        (∀ z ∈ openStrip, R / 4 ≤ z.1 →
          ‖positiveOrdinaryAmbientDifference C w u i R z‖ +
            ‖fderiv ℝ (positiveOrdinaryAmbientDifference C w u i R) z‖ ≤
              B * Real.exp (-(rate * (R / 4))))
```

## selectedCompact_endpointRateSupplier

Source: `45d00a0e0cefcfea5cf6035dda0264f8a481bb1c`, `JainFirst/Unconditional/ContinuationPreglueResidual/Paper.lean`.

```lean
theorem selectedCompact_endpointRateSupplier (p : Λ) (i : Finset E × Bool) {δ : ℝ}
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ) :
    EndpointRateSupplier (Q.data p i) G.vertexConstraint (Y i).support δ
```

## paperRateSuppliers

Source: `45d00a0e0cefcfea5cf6035dda0264f8a481bb1c`, `JainFirst/Unconditional/ContinuationPreglueResidual/Paper.lean`.

```lean
theorem paperRateSuppliers (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperRateSuppliers hQ W ordinaryAxes F aL δ problem
```

## NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_index

Source: `f4e275292b54e9d1c00e02f10772f19a95a89bc1`, `docs/research/continuation-readout-retention-6e96/prescribed-compact-endpoint-index-candidate/JainFirst/Pairwise/NativeSelectedCompactPrescribedEndpointIndex.lean`.

```lean
theorem NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_index
    (edge : E) {R₀ : ℝ} {hR₀ : 0 < R₀} [Fact (R₀ < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR₀ edge) (manuscriptUpper_compatible hR₀ edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm D)}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR₀ (Fact.out (p := R₀ < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output)
    (C : StripSectionChart (Q.data p i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p i) input output Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (Q.data p i) input output ⟨u, hu⟩} :
      Set (StripModuli input output)))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wInput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support input.val Z}
    {w : ContinuationStrip K lower upper wInput input.val}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousIndexAt Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
      Qf Qr bf br c u δ T.flow T.spliced.Tu
```

## PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_index

Source: `f4e275292b54e9d1c00e02f10772f19a95a89bc1`, `docs/research/continuation-readout-retention-6e96/prescribed-compact-endpoint-index-candidate/JainFirst/Pairwise/NativeSelectedCompactPrescribedEndpointIndex.lean`.

```lean
theorem PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_index
    (edge : E) {R₀ : ℝ} {hR₀ : 0 < R₀} [Fact (R₀ < 1 / 8)]
    {a : D → Vec3} {U : Set Target}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
      (manuscriptUpper hR₀ edge) (manuscriptUpper_compatible hR₀ edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR₀) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm D)}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR₀ (Fact.out (p := R₀ < 1 / 8)) edge
      (Q.data p i) i}
    (u : Strip (Q.data p i) input output)
    (C : StripSectionChart (Q.data p i) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p i) input output Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i))
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (Q.data p i) input output ⟨u, hu⟩} :
      Set (StripModuli input output)))
    {K : ContinuationData (sphereProductForm D)}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) Target}
    {wOutput : C(ChordInterval, Target)}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {coordinates : ChordFlowCoordinates (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i).support output.val Z}
    {w : ContinuationStrip K lower upper output.val wOutput}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u) :
    RetainedPrescribedAutonomousIndexAt Vertex
      (nativeTraceEndStageBrane hR₀ (Fact.out (p := R₀ < 1 / 8)) edge i)
      Qf Qr bf br c u δ T.flow T.spliced.Tu
```
