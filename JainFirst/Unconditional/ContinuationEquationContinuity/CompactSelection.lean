module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly

/-!
# Canonical compact continuation families in the original admissible types

This repeats the original assembly with two strengthened producer conclusions:
explicit canonical spliced-matrix formulas and the whole-fibre natural readout.
All fixed data are still chosen before the neck, and the original physical
preglue, weight and completed section type are unchanged. Existing retained
selections are not modified by these existence theorems.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance canonicalSelectionJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The uniform readout is natural on its entire fibre and independent
of the bounded longitudinal clock. -/
def CompactReadoutNatural
    (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D) Feature) : Prop :=
  ∃ baseReadout : CobordismFixedBoundaryFeatures Fibre Amb × Fibre → Amb,
    FullFibreReadoutNatural baseReadout ∧ ∀ f v, A.readout (f, v) = baseReadout (f.2, v)

/-- The selected source planes are the exact geometric trace planes, and
both boundary families lie in fixed compact carriers on their branes. -/
def CompactTraceFamily
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {N : ℝ} (P : ℝ → C(Square, D → UnitSphere))
    (Fr : ∀ R, N ≤ R → CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_sphereProductInclusion D) (P R))
    (planes : ∀ R, N ≤ R → Bool → ℝ → Submodule ℝ Fibre) : Prop :=
  (∀ R (hR : N ≤ R),
    ∃ (h₀ : ∀ s, P R (s,chordStart) ∈ range j₀)
      (h₁ : ∀ s, P R (s,chordFinish) ∈ range j₁),
      planes R hR = cobordismFixedBoundaryTracePlanes j₀ j₁ (P R) (Fr R hR).frame h₀ h₁) ∧
  ∃ K₀ K₁ : Set Amb, IsCompact K₀ ∧
    K₀ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₀) ∧ IsCompact K₁ ∧
    K₁ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₁) ∧
    ∀ R (_hR : N ≤ R) q,
      cobordismFixedBoundary_sphereProductInclusion D (P R (q,chordStart)) ∈ K₀ ∧
      cobordismFixedBoundary_sphereProductInclusion D (P R (q,chordFinish)) ∈ K₁

/-- A canonical negative compact family in the original admissible type,
retaining the exact matrix formula and the full nonlinear naturality law. -/
theorem exists_negativeCanonicalCompactFrames
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : NegativeExactCollar (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) P
      (range j₀) (range j₁))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P (range j₀) (range j₁)}
    (C : ChordFlowCoordinates P (range j₀) (range j₁) x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input x.val)
    (u : Strip P x y) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : NegativeCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u,
      NegativeSplicedFormula T.spliced ∧ CompactReadoutNatural T.coefficients ∧
      CompactTraceFamily j₀ j₁ (N := T.start) (negativeBreakingPreglue C w u)
        (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
        (fun R hR ↦ (T.frames R hR).planes) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨n₀, -⟩ := x.property.1
  obtain ⟨n₁, -⟩ := x.property.2.1
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨SF, hSF⟩ := exists_negativeSplicedFormula C w u F hcol hBu hBw
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hKev⟩ := exists_negative_boundaryCompacts C w u hcol
  let p₀ := w.map (mid, mid)
  obtain ⟨A, ℓ, hℓ, hfst, hKFA, hro, hNatural, hA⟩ := exists_uniformFramedSections_natural j₀ j₁ hω family a₀ hδ
    (isCompact_rotationFeatures p₀) (fun f hf ↦ actualFrameFeature_rotationFeature p₀ hf)
    (fun f hf ↦ norm_rotationFeature_le p₀ hf)
    (hK₀.image incl.contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀L)
    (hK₁.image incl.contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁L)
    SF.mapBound (‖RotationField.readMap p₀‖ * SF.frameBound)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hKev
  let start := max (max SF.start S) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : SF.start ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hmid (R : ℝ) (hR : start ≤ R) : negativeBreakingPreglue C w u R (mid, mid) = p₀ := by
    refine (SF.start_at.at_length R (hs₁ R hR)).central_compact (mid, mid) ?_
    change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
    rw [← stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input y.val A
        (negativeBreakingPreglue C w u R),
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature incl (negativeBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.matrix) ∧
        W.planes = cobordismFixedBoundaryTracePlanes j₀ j₁ (negativeBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.frame
          (SF.start_at.at_length R (hs₁ R hR)).atLower
          (SF.start_at.at_length R (hs₁ R hR)).atUpper := by
    have hAt := SF.start_at.at_length R (hs₁ R hR)
    let RF := SF.field R (hs₁ R hR)
    refine hA (negativeBreakingPreglue C w u R) hAt.smooth (fun s ↦ hAt.atLower s)
      (fun s ↦ hAt.atUpper s) RF.ambientFrame (feature_mem_rotationFeatures RF (hmid R hR))
      (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).1, rfl⟩) (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).2, rfl⟩)
      (fun z hz ↦ SF.map_bound R (hs₁ R hR) z hz) (fun z hz ↦ ?_) input y.val
      (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩) (-(R / 2) - 1) (-(R / 2) + 1) (fun z hz hz' ↦ ?_)
    · have h := RF.norm_fderivWithin_ambientFrame_matrix_le hz
      rw [hmid R hR] at h
      exact h.trans (mul_le_mul_of_nonneg_left (SF.field_bound R (hs₁ R hR) z hz)
        (ContinuousLinearMap.opNorm_nonneg _))
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  refine ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := SF.start_at.mono (hs₁ start le_rfl)
           flow := F
           spliced := SF
           spliced_start := hs₁ start le_rfl
           clock := ℓ
           clock_eq := hℓ
           frameFeature_eq := hfst
           readout_centre := hro
           featureSet_rotation := hKFA
           features_eq := fun R hR ↦ (Classical.choose_spec (hframes R hR)).1 }, hSF, hNatural, ?_⟩
  constructor
  · intro R hR
    exact ⟨(SF.start_at.at_length R (hs₁ R hR)).atLower,
      (SF.start_at.at_length R (hs₁ R hR)).atUpper, (Classical.choose_spec (hframes R hR)).2⟩
  · refine ⟨incl '' K₀, incl '' K₁, hK₀.image incl.contMDiff.continuous,
      image_sphereIncl_subset j₀ hK₀L, hK₁.image incl.contMDiff.continuous,
      image_sphereIncl_subset j₁ hK₁L, ?_⟩
    intro R hR q
    exact ⟨⟨_, ((hS R (hs₂ R hR)) q).1, rfl⟩, ⟨_, ((hS R (hs₂ R hR)) q).2, rfl⟩⟩

/-- A canonical positive compact family in the original admissible type,
retaining the exact matrix formula and the full nonlinear naturality law. -/
theorem exists_positiveCanonicalCompactFrames
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData form}
    (hcol : PositiveExactCollar (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) P
      (range j₀) (range j₁))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P (range j₀) (range j₁)}
    (C : ChordFlowCoordinates P (range j₀) (range j₁) x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) x.val output)
    (u : Strip P y x) (F : ChordRotationFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveCompactFrames (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u,
      PositiveSplicedFormula T.spliced ∧ CompactReadoutNatural T.coefficients ∧
      CompactTraceFamily j₀ j₁ (N := T.start) (positiveBreakingPreglue C w u)
        (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
        (fun R hR ↦ (T.frames R hR).planes) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨n₀, -⟩ := x.property.1
  obtain ⟨n₁, -⟩ := x.property.2.1
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨SF, hSF⟩ := exists_positiveSplicedFormula C w u F hcol hBu hBw
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hKev⟩ := exists_positive_boundaryCompacts C w u hcol
  let p₀ := w.map (mid, mid)
  obtain ⟨A, ℓ, hℓ, hfst, hKFA, hro, hNatural, hA⟩ := exists_uniformFramedSections_natural j₀ j₁ hω family a₀ hδ
    (isCompact_rotationFeatures p₀) (fun f hf ↦ actualFrameFeature_rotationFeature p₀ hf)
    (fun f hf ↦ norm_rotationFeature_le p₀ hf)
    (hK₀.image incl.contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀L)
    (hK₁.image incl.contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁L)
    SF.mapBound (‖RotationField.readMap p₀‖ * SF.frameBound)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hKev
  let start := max (max SF.start S) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : SF.start ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hmid (R : ℝ) (hR : start ≤ R) : positiveBreakingPreglue C w u R (mid, mid) = p₀ := by
    refine (SF.start_at.at_length R (hs₁ R hR)).central_compact (mid, mid) ?_
    change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
    rw [← stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) y.val output A
        (positiveBreakingPreglue C w u R),
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature incl (positiveBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.matrix) ∧
        W.planes = cobordismFixedBoundaryTracePlanes j₀ j₁ (positiveBreakingPreglue C w u R)
          (SF.field R (hs₁ R hR)).ambientFrame.frame
          (SF.start_at.at_length R (hs₁ R hR)).atLower
          (SF.start_at.at_length R (hs₁ R hR)).atUpper := by
    have hAt := SF.start_at.at_length R (hs₁ R hR)
    let RF := SF.field R (hs₁ R hR)
    refine hA (positiveBreakingPreglue C w u R) hAt.smooth (fun s ↦ hAt.atLower s)
      (fun s ↦ hAt.atUpper s) RF.ambientFrame (feature_mem_rotationFeatures RF (hmid R hR))
      (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).1, rfl⟩) (fun s ↦ ⟨_, ((hS R (hs₂ R hR)) s).2, rfl⟩)
      (fun z hz ↦ SF.map_bound R (hs₁ R hR) z hz) (fun z hz ↦ ?_) y.val output
      (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩) (R / 2 - 1) (R / 2 + 1) (fun z hz hz' ↦ ?_)
    · have h := RF.norm_fderivWithin_ambientFrame_matrix_le hz
      rw [hmid R hR] at h
      exact h.trans (mul_le_mul_of_nonneg_left (SF.field_bound R (hs₁ R hR) z hz)
        (ContinuousLinearMap.opNorm_nonneg _))
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  refine ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := SF.start_at.mono (hs₁ start le_rfl)
           flow := F
           spliced := SF
           spliced_start := hs₁ start le_rfl
           clock := ℓ
           clock_eq := hℓ
           frameFeature_eq := hfst
           readout_centre := hro
           featureSet_rotation := hKFA
           features_eq := fun R hR ↦ (Classical.choose_spec (hframes R hR)).1 }, hSF, hNatural, ?_⟩
  constructor
  · intro R hR
    exact ⟨(SF.start_at.at_length R (hs₁ R hR)).atLower,
      (SF.start_at.at_length R (hs₁ R hR)).atUpper, (Classical.choose_spec (hframes R hR)).2⟩
  · refine ⟨incl '' K₀, incl '' K₁, hK₀.image incl.contMDiff.continuous,
      image_sphereIncl_subset j₀ hK₀L, hK₁.image incl.contMDiff.continuous,
      image_sphereIncl_subset j₁ hK₁L, ?_⟩
    intro R hR q
    exact ⟨⟨_, ((hS R (hs₂ R hR)) q).1, rfl⟩, ⟨_, ((hS R (hs₂ R hR)) q).2, rfl⟩⟩

end JainFirst.Unconditional.ContinuationEquationContinuity
