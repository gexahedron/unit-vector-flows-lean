module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedMovingFrame
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFeature
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTraceWitness
import all JainFirst.Native.BlockF2TraceBound

/-! The exact full Hilbert-parametric section for a given original cylindrical
moving-boundary continuation strip. The moving tracks and collars are inputs
of the given selected family; no endpoint, weight or parameter is reselected. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "Y" => StripLp (E := Fibre) 4
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance continuationFredholmBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance continuationFredholmBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance continuationFredholmPhysicalFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance continuationFredholmPhysicalFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance continuationFredholmPhysicalJetNormedSpace : NormedSpace ℝ Jet :=
  Prod.normedSpace
local instance continuationFredholmFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Around an actual solution of the retained moving family, construct one
physical weighted chart, including the same two complete asymptotic chord
maps and the original moving tracks. The full continuation residual and both
derivatives of the whole Hilbert family use exactly that chart. -/
theorem exists_planarGauge_nativeContinuationSection_withGeometry
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    {form : SmoothTwoForm I Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : Λ) {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (family.data a₀)
      (fun c ↦ cobordismFixedBoundaryLower (movingProfile W forward c) K₀)
      (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → Y)
      (L : StripW1p δ planes 4 →L[ℝ] Y) (B : Λ →L[ℝ] Y),
      S.map 0 = u.map ∧
      (∀ b t, S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈
          cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) K₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
        ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
          (planarGaugeDiffeomorph W (taperedGaugeClock forward (stripParameter s, chordStart)))).TangentAt (stripMap (S.map b) (s,0)) v) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
        ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
          (planarGaugeDiffeomorph W (taperedGaugeClock forward (stripParameter s, chordFinish)))).TangentAt (stripMap (S.map b) (s,1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧ Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun b ↦ Ψ (b, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
      (∀ b : StripW1p δ planes 4, L b =ᵐ[ν] fun z ↦
        (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
          fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1) ∧
      (∀ a : Λ, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ S.frame 0 z
          (continuationNativeResidual (family.data a') (S.map 0) z)) a₀ a) ∧
      (∀ b ∈ S.core, ∀ a : Λ,
        ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip ∧
          Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            S.frame b z (continuationNativeResidual (family.data a) (S.map b) z)) ∧
      (∀ b ∈ S.core, ∀ a : Λ, Ψ (b, a) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map b) z = 0) ∧
      let v := planarGaugePullbackCenter W forward u.map
      ∃ (F : CobordismFixedBoundaryAmbientFrame i v)
        (T : CobordismFixedBoundaryCompactTube i j₀ j₁ v F.matrix)
        (c : C(ChordInterval, ℝ))
        (Raw : SpatialStripTube I (M := Target) δ planes)
        (hv₀ : ∀ s, v (s, chordStart) ∈ range j₀)
        (hv₁ : ∀ s, v (s, chordFinish) ∈ range j₁)
        (Cav : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L),
      let χ := stripMap (compactContinuationPhysicalFeature forward c
        (cobordismFixedBoundaryFeature i v F.matrix))
      planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ ∧
      Raw.compactTube = T.tube ∧ Raw.radius ≤ T.radius ∧
      (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
        ((Raw.tube_frame w 0 h0).symm a : Fibre) =
          (F.frame (stripParameter w.1, chordParameter w.2) a : Fibre)) ∧
      S = Raw.postcomposeContinuationGauge (taperedContinuationTubeGauge W forward) ∧
      S.radius ≤ T.radius ∧
      (∀ q x, S.compactTube (q, x) = planarGaugeMotion W (taperedGaugeClock forward q) (T.tube (q, x))) ∧
      (∀ s, c (stripParameter s) = continuationBoundedLength 1 s) ∧
      (∀ z ∈ Floer.closedStrip, Cav.background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z)) ∧
      (∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
        continuationPhysicalReadout W T.smoothReadout (χ z, x) = i (S.tube (z, x))) ∧
      MovingFrameRotationData v F := by
  let v := planarGaugePullbackCenter W forward u.map
  obtain ⟨F, ⟨BF, hBF, hFrame⟩, hRotation⟩ :=
    exists_planarGauge_fullAmbientFrameBounded_of_actualEndJets_withTransport W forward u hEnd
  obtain ⟨T, hTube⟩ :=
    exists_planarGauge_movingWeightedTube_with_traceWitness W forward j₀ j₁ K₀ hj₀ u.map F u.smooth
      u.atLower u.atUpper δ hδ
  obtain ⟨c, hc, _, _⟩ := exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let feature : C(Square, Feature) := compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature i v F.matrix)
  let χ := stripMap feature
  let q : Feature × Fibre → A := continuationPhysicalReadout W T.smoothReadout
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W T.readout_smooth
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    contDiffOn_compactContinuationPhysicalFeature forward c hc _
      (contDiffOn_cobordismFixedBoundary_physicalFeatures i v F
        (planarGaugePullbackCenter_smooth W forward u.map u.smooth))
  obtain ⟨Bχ, _, hBχ⟩ :=
    exists_planarGauge_movingFeature_firstJetBound W forward u hEnd F hBF hFrame c hc
  let _ : Nonempty Target := ⟨u.map (chordStart, chordStart)⟩
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ :=
    (cobordismFixedBoundary_fullAmbientInclusion D).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  have hCenter (p : Square) : Injective (vertical q (feature p, 0)) ∧ q (feature p, 0) ∈ Oa := by
    obtain ⟨hI, heq⟩ := continuationPhysicalReadout_centerFiniteDomain W forward F T c p
    refine ⟨hI, ?_⟩
    rw [show q (feature p, 0) = i
      (planarGaugeMotion W (taperedGaugeClock forward p) (planarGaugePullbackCenter W forward u.map p)) from heq,
      planarGaugePullbackCenter_push]
    exact hiO (mem_range_self (u.map p))
  obtain ⟨bg, U, r, hU, hr, hrT, hbg, hBg, hDomain⟩ :=
    exists_nativeContinuationCoefficientRadius feature hχ hBχ q hq hOa T.radius_pos hCenter
  obtain ⟨hv₀, hv₁, Raw, S, hRaw, hRawRad, hOriginFrame, hGauge, hRad, hPhysical, hMap, hEnds, hSides⟩ := hTube r hr hrT
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁
  have hTraces := cobordismFixedBoundary_movingWeightedTube_sideTangents F T hv₀ hv₁ hδ
    Raw hRaw (hRawRad.trans_le hrT) (taperedContinuationTubeGauge W forward)
  let J := continuationSpatialAmbientStructure i ρ D₀.complexStructure
  let XH := selectedContinuationAmbientHamiltonian i ρ family
  let G := principal q Prod.fst J
  let H := zeroth q Prod.fst J XH
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure i ρ D₀.complexStructure hOa (i).contMDiff hρ
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ Oa) :=
    contDiffOn_selectedContinuationAmbientHamiltonian i ρ family hω (i).contMDiff hρ
  have hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q Oa := hRad.symm ▸ hDomain
  obtain ⟨hG₀, hH₀⟩ := contDiffOn_coefficients q Prod.fst hq contDiff_fst hJ hXH
  have hG := hG₀.mono (prod_mono (subset_rfl : (univ : Set Λ) ⊆ univ) hDom)
  have hH := hH₀.mono (prod_mono (subset_rfl : (univ : Set Λ) ⊆ univ) hDom)
  have hRead (z : Point) (_ : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = i (S.tube (z, x)) :=
    continuationPhysicalReadout_eq_tube W forward F T c S (hRad.trans_le hrT) hPhysical z hx
  have hClock (z : Point) (hz : z ∈ Floer.closedStrip) :
      (χ z).1 = (continuationBoundedLength 1 z.1, z.2) :=
    compactContinuationPhysicalFeature_clock forward c hc _ hz
  have hCoeffs (a : Λ) (z : Point) (hz : z ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball (0 : Fibre) S.radius) :
      G (a, bg z, x) = S.continuationPrincipalInFrame (family.data a) z x ∧
      H (a, bg z, x) = S.continuationZerothResidualInFrame (family.data a) z x := by
    have hcZ := Ioo_subset_Icc_self hz
    have hI : Injective (vertical q (χ z, x)) := by
      have hzU : bg z ∈ U := hBg (subset_closure (mem_range_self z))
      have hp : (bg z, x) ∈ domain q Oa := hDom (Set.mem_prod.2 ⟨hzU, hx⟩)
      have hInjective : Injective (vertical q ((bg z).1, x)) := hp.1
      rw [hbg z hcZ] at hInjective
      exact hInjective
    rw [hbg z hcZ]
    exact coefficients_match_native q Prod.fst S i ρ hOa (i).contMDiff hρ
      (fun p _ ↦ hiO (mem_range_self p)) hleft family χ hχ hq hClock hRead a (z := z) hz (x := x) hx hI
  let Ψ := S.spatialRelativeSection bg U hU a₀ G H hG hH 1
  let L := S.spatialLinearization bg U hU (fun x ↦ G (a₀, x)) (fun x ↦ H (a₀, x))
    (contDiffOn_coeff_freeze a₀ hG) (contDiffOn_coeff_freeze a₀ hH)
  have hG' := fun a z hz x hx ↦ (hCoeffs a z hz x hx).1
  have hH' := fun a z hz x hx ↦ (hCoeffs a z hz x hx).2
  obtain ⟨hSmooth, hL, hCore, hState, _⟩ :=
    S.nativeContinuation_relativeSection_realizes family a₀ u hMap bg U hU G H hG hH hBg hG' hH'
  obtain ⟨hZ, B, hTotal, hParam⟩ :=
    S.nativeContinuation_relativeSection_jointAtCenter family a₀ u hMap bg U hU G H hG hH hBg hG' hH'
  have hLiteralState (b : StripW1p δ planes 4) : L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1 := by
    filter_upwards [hState b, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hFormula hz
    have hFnear : (fun x ↦ H (a₀, bg z, x)) =ᶠ[𝓝 (0 : Fibre)]
        S.continuationZerothResidualInFrame (family.data a₀) z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self S.radius_pos : (0 : Fibre) ∈ ball 0 S.radius)]
        with x hx
      exact hH' a₀ z hz x hx
    rwa [hG' a₀ z hz 0 (mem_ball_self S.radius_pos), hFnear.fderiv_eq] at hFormula
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) Floer.closedStrip :=
    (hχ.prodMk (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))).congr hbg
  let Meta : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L :=
    { background := bg
      domain := U
      domain_open := hU
      background_mem := hBg
      background_smooth := hBgSmooth
      principal := G
      zeroth := H
      principal_smooth := hG
      zeroth_smooth := hH
      principal_native := hG'
      zeroth_native := hH'
      section_eq := rfl
      linearization_eq := rfl }
  refine ⟨planes, S, Ψ, L, B, hMap, ?_, hSides, ?_, ?_, hSmooth, hZ, hL, hTotal, hLiteralState, hParam, hCore, ?_, ?_⟩
  · intro b t
    exact ⟨(hEnds b t).1.trans (u.atOutput t), (hEnds b t).2.trans (u.atInput t)⟩
  · rw [hGauge]
    exact hTraces.1
  · rw [hGauge]
    exact hTraces.2
  · exact fun _ hb a ↦ S.nativeContinuation_core_zero_iff_nativeEquation
      family a₀ u hMap bg U hU G H hG hH hBg hG' hH' hb a

  · exact ⟨F, T, c, Raw, hv₀, hv₁, Meta, rfl, hRaw, hRawRad.trans_le hrT, hOriginFrame,
      hGauge, hRad.trans_le hrT, hPhysical, hc, hbg, hRead, hRotation⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_planarGauge_nativeContinuationSection_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_planarGauge_nativeContinuationSection_withGeometry

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
