module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual
public import JainFirst.Pairwise.NativeCompactPhysicalOriginalDirectional
import all JainFirst.Pairwise.NativeCompactPhysicalOriginalDirectional

/-! Directional estimates for the actual moving component with its tapered planar gauge.
Use the endpoint construction of NativeSelectedContinuationFredholmMovingActual on both collars,
retaining both normalized models for the full interval of slopes. -/

@[expose] public noncomputable section

open JainFirst.Native.StripAnalysis
open Filter MeasureTheory Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance movingSpliceDirectionalRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSpliceDirectionalRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSpliceDirectionalRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingSpliceDirectionalRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingSpliceDirectionalRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance movingSpliceDirectionalContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance movingSpliceDirectionalContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}

/-- Each component at its native centre retains all slopes of the closed spectral interval. -/
theorem moving_state_directional_rightInverse
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (_hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hLower : ∀ a, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart a).support = cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
    (hUpper : ∀ a, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish a).support = range j₁)
    (hLag₀ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₀
      (fun x : N₀ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordStart)) (j₀ x)))
    (hLag₁ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₁
      (fun x : N₁ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordFinish)) (j₁ x)))
    (hZeroPlus : ∀ t y, Pplus.hamiltonian (t,y) = 0) (hZeroMinus : ∀ t y, Pminus.hamiltonian (t,y) = 0)
    (input : HamiltonianChord Pplus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordFinish).support (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordFinish).support)
    (output : HamiltonianChord Pminus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordStart).support (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordStart).support)
    (u : ContinuationStrip (family.data a₀) (fun a ↦ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
      (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordFinish) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordFinish)
      (fun _ x ↦ x) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordStart) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordStart)
      (fun _ x ↦ x) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (planarGaugePullbackCenter W forward u.map) F.matrix)
    (hRotation : MovingFrameRotationData (planarGaugePullbackCenter W forward u.map) F)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (hSides : ∀ b ∈ S.region, ∀ s,
      S.map b (stripParameter s,chordStart) ∈ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward (stripParameter s)) K₀ ∧
      S.map b (stripParameter s,chordFinish) ∈ range j₁)
    (hSide₀ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart (stripParameter s)).TangentAt (stripMap (S.map b) (s,0)) v)
    (hSide₁ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish (stripParameter s)).TangentAt (stripMap (S.map b) (s,1)) v) :
    let v := planarGaugePullbackCenter W forward u.map
    ∀ (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀) (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁),
    let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix))
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius,
      continuationPhysicalReadout W T.smoothReadout (χ z,x) = incl (S.tube (z,x))) →
    Surjective L →
    ∃ M₀ : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
        (volume.restrict Floer.openStrip : Measure Point),
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), ∀ q : Fibre × Fibre × Fibre,
        M₀ z q = q.2.1 + C.statePrincipal z q.2.2 + C.statePotential z q.1) ∧
      stripJetOperator δ planes 4 M₀ = L ∧
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), ∀ v : Fibre,
        M₀ z (0,v,0) = v) ∧
      ∀ a, |a| ≤ δ →
        (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).IsFredholm ∧
        ∃ R : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 planes 4,
          (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).comp R =
            ContinuousLinearMap.id ℝ _ := by
  dsimp only
  intro hv₀ hv₁ hPlanes hbg hRead hOnto
  obtain ⟨r,hr,_,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let v := planarGaugePullbackCenter W forward u.map
  let β (p : Bool) := closedFrozenFeatureJet (movingContinuationFrozenFeature forward v F (!p))
  let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix))
  let q := continuationPhysicalReadout W T.smoothReadout
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hLag (b : Bool) (s : ℝ) :
      (continuationActualForm S hω.isNondegenerate (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (planes b s) := by
    cases b
    · let B₀ := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart (stripParameter s)
      have hAt : stripMap (S.map 0) (s,0) ∈ B₀.support := by
        change S.map 0 (stripParameter s,chordParameter (0 : ℝ)) ∈
          (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart (stripParameter s)).support
        rw [hStart, hLower]
        exact (hSides 0 S.zero_mem_region s).1
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate B₀ (hLag₀ (stripParameter s)) false s hAt
        (hSide₀ 0 S.zero_mem_core s)
    · let B₁ := movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish (stripParameter s)
      have hAt : stripMap (S.map 0) (s,1) ∈ B₁.support := by
        change S.map 0 (stripParameter s,chordParameter (1 : ℝ)) ∈
          (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish (stripParameter s)).support
        rw [hFinish, hUpper]
        exact (hSides 0 S.zero_mem_region s).2
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate B₁ (hLag₁ (stripParameter s)) true s hAt
        (hSide₁ 0 S.zero_mem_core s)
  have heMinus (t : ChordInterval) : output.val t = output.val chordStart := by
    have H := hSpecMinus.1 (t : ℝ) t.property
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
  have hePlus (t : ChordInterval) : input.val t = input.val chordStart := by
    have H := hSpecPlus.1 (t : ℝ) t.property
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
  have hrefMinus : output.val = ContinuousMap.const _ (output.val chordStart) := ContinuousMap.ext heMinus
  have hrefPlus : input.val = ContinuousMap.const _ (input.val chordStart) := ContinuousMap.ext hePlus
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
    output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hgPlus : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ input.val (chordParameter z.2)) Sclosed :=
    input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hMinusConst : ContinuationEndJetsAt u true
      (ContinuousMap.const ChordInterval (output.val chordStart)) r := by
    rw [← hrefMinus]
    exact hMinus
  have hPlusConst : ContinuationEndJetsAt u false
      (ContinuousMap.const ChordInterval (input.val chordStart)) r := by
    rw [← hrefPlus]
    exact hPlus
  have hRawMinus := movingContinuation_rawCentre_fullChordJet W forward u true (output.val chordStart)
    hMinusConst (fun t ↦ (u.atOutput t).trans (heMinus t))
  have hRawPlus := movingContinuation_rawCentre_fullChordJet W forward u false (input.val chordStart)
    hPlusConst (fun t ↦ (u.atInput t).trans (hePlus t))
  have hFMinus := movingContinuation_frame_fullChordJet W forward u true output.val hMinus hgMinus u.atOutput F hRotation
  have hFPlus := movingContinuation_frame_fullChordJet W forward u false input.val hPlus hgPlus u.atInput F hRotation
  have hv := planarGaugePullbackCenter_smooth W forward u.map u.smooth
  obtain ⟨P,Q,hP,hPrange,hPi,hQrange,hQi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ v F hv₀ hv₁ hv
      (fun p ↦ by cases p; exact hRawMinus.1; exact hRawPlus.1)
      (fun p ↦ by cases p; exact hFMinus.1; exact hFPlus.1)
      (fun p ↦ by cases p; exact hRawMinus.2; exact hRawPlus.2)
      (fun p ↦ by cases p; exact hFMinus.2; exact hFPlus.2)
  have hPexact (b : Bool) (s : ℝ) : (P b s).range = planes b s := (hPrange b s).trans
    (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hT₀ (p : Bool) (w : Fibre) : w ∈ (Q p false).range ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (v (face p,chordStart)) (F.frame (face p,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (hv₀ (face p)).choose_spec _ _ (hQrange p false) w
  have hT₁ (p : Bool) (w : Fibre) : w ∈ (Q p true).range ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (v (face p,chordFinish)) (F.frame (face p,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (hv₁ (face p)).choose_spec _ _ (hQrange p true) w
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨U,hU,hiU,_,norm,hN,hleft⟩ := (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let ψMinus := extChartPartialDiffeomorph I ∞ (output.val chordStart)
  let ψPlus := extChartPartialDiffeomorph I ∞ (input.val chordStart)
  have hψMinus : output.val chordStart ∈ ψMinus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hψPlus : input.val chordStart ∈ ψPlus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hNeg := exactMovingOneEnd W forward hω C j₀ j₁ u F hRotation T c hc true rfl hZeroMinus output u.atOutput
    hr hMinus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordStart) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordStart) (hLag₀ chordStart) (hLag₁ chordStart)
    output.property.1 (by rw [← heMinus chordFinish]; exact output.property.2.1) hWeightMinus.2 hSpecMinus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψMinus hψMinus (Q false false).range (Q false true).range
    (by rw [hStart]; rfl) (by rw [hFinish]; rfl)
    (by intro w; rw [hStart]; exact hT₀ false w)
    (by intro w; rw [hFinish]; exact hT₁ false w) hbg hRead
  have hPos := exactMovingOneEnd W forward hω C j₀ j₁ u F hRotation T c hc false rfl hZeroPlus input u.atInput
    hr hPlus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordFinish) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordFinish) (hLag₀ chordFinish) (hLag₁ chordFinish)
    input.property.1 (by rw [← hePlus chordFinish]; exact input.property.2.1) hWeightPlus.2 hSpecPlus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψPlus hψPlus (Q true false).range (Q true true).range
    (by rw [hStart]; rfl) (by rw [hFinish]; rfl)
    (by intro w; rw [hStart]; exact hT₀ true w)
    (by intro w; rw [hFinish]; exact hT₁ true w) hbg hRead
  have hχ : ContDiffOn ℝ ∞ χ Sclosed := (movingContinuation_fullFeatureJet W forward u true (output.val chordStart)
    hMinusConst (fun t ↦ (u.atOutput t).trans (heMinus t)) F c hc hFMinus.1 hFMinus.2).1
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W T.readout_smooth
  have hJp := C.statePrincipal_eq_native_on_closedStrip S family a₀ incl χ hχ q hq hRead
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hNeg.1
    · exact hPos.1
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hNeg.2.1
    · exact hPos.2.1
  have hEnds (p : Bool) : Nonempty (NormalizedEndAttachment δ (Q p false).range (Q p true).range
      (fun t ↦ C.principal (a₀, β p t,0)) (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β p t,x)) 0)) := by
    cases p
    · exact hNeg.2.2
    · exact hPos.2.2
  classical
  exact actualNormalizedEnds_directional_rightInverse C hω.isNondegenerate hr hJp hLag
    β hBs hTs P Q hP hPexact hPi hQi hRate (fun p ↦ Classical.choice (hEnds p)) hOnto

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
