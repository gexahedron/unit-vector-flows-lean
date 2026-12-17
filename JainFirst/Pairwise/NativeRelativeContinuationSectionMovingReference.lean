module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Construct the actual finite readout at every moving reference neck

One native solution fixes one weighted tube.  The identity-neck chart is
constructed only as a spatial coordinate chart and is pushed back to the
original reference strip.  Its radius, finite source features, first jet,
open coefficient domain and both full chord paths are retained together.
The ambient domain is the full product of the nonzero sphere coordinates;
it is invariant under every physical planar shear.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- Finite features of the full physical cylinder, with the original
bounded longitudinal source clock as the first coordinate. -/
abbrev ReferenceFeature (D : Type) [Fintype D] :=
  ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

/-- The actual full first jet of those fixed features. -/
abbrev ReferenceJet (D : Type) [Fintype D] :=
  ReferenceFeature D × (Point →L[ℝ] ReferenceFeature D)

instance referenceFeatureFinite (D : Type) [Fintype D] :
    FiniteDimensional ℝ (ReferenceFeature D) := by
  let _ : FiniteDimensional ℝ
      (((ℂ × (R² × R²)) × (D → R²)) →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (D → Vec3))) :=
    ContinuousLinearMap.finiteDimensional
  infer_instance

instance referenceJetProper (D : Type) [Fintype D] :
    ProperSpace (ReferenceJet D) := by
  let _ : NormedSpace ℝ (ReferenceFeature D) := by
    unfold ReferenceFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (ReferenceFeature D) :=
    smulCommClass_self ℝ (ReferenceFeature D)
  let _ : Module ℝ (Point →L[ℝ] ReferenceFeature D) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] ReferenceFeature D) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedSpace ℝ (ReferenceJet D) := Prod.normedSpace
  let _ : FiniteDimensional ℝ (Point →L[ℝ] ReferenceFeature D) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (ReferenceJet D)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- One complete native reference chart with a genuine finite readout.
All coefficient inputs refer to the same tube and its original radius. -/
structure MovingReferenceReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)} (T₀ : ℝ)
    (u : ContinuationStrip K
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
      (fun _ ↦ range j₁) input output) (δ : ℝ) where
  planes : Bool → ℝ → Submodule ℝ Fibre
  tube : SpatialStripTube I (M := Target) δ planes
  map_zero : tube.map 0 = u.map
  ends : ∀ b t, tube.map b (chordStart, t) = output t ∧
    tube.map b (chordFinish, t) = input t
  sides : ∀ b ∈ tube.region, ∀ s,
    tube.map b (stripParameter s, chordStart) ∈
      cobordismFixedBoundaryLower (profile W forward T₀ (stripParameter s)) K₀ ∧
    tube.map b (stripParameter s, chordFinish) ∈ range j₁
  lower_tangent : ∀ b ∈ tube.core, ∀ s v,
    tube.frame b (s, 0) v ∈ planes false s ↔
      ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordStart))).TangentAt
          (stripMap (tube.map b) (s, 0)) v
  upper_tangent : ∀ b ∈ tube.core, ∀ s v,
    tube.frame b (s, 1) v ∈ planes true s ↔
      ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordFinish))).TangentAt
          (stripMap (tube.map b) (s, 1)) v
  feature : Point → Feature
  feature_smooth : ContDiffOn ℝ ∞ feature Floer.closedStrip
  readout : Feature × Fibre → Ambient
  readout_smooth : ContDiff ℝ ∞ readout
  clock : Feature → Point
  clock_smooth : ContDiff ℝ ∞ clock
  clock_eq : ∀ z ∈ Floer.closedStrip,
    clock (feature z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2)
  readout_eq : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
    readout (feature z, x) = incl (tube.tube (z, x))
  background : Point →ᵇ Jet
  backgroundDomain : Set Jet
  backgroundDomain_open : IsOpen backgroundDomain
  background_mem : background ∈ boundedCompositionDomain backgroundDomain
  background_jet : ∀ z ∈ Floer.closedStrip,
    background z = (feature z, fderivWithin ℝ feature Floer.closedStrip z)
  coefficientDomain : backgroundDomain ×ˢ ball (0 : Fibre) tube.radius ⊆
    domain readout (ambientSphereOpen (D := D))
  /-- Retain the actual compact feature, rather than only its finite-strip restriction. -/
  compactFeature : C(Square, Feature)
  feature_eq_stripMap : feature = stripMap compactFeature
  /-- The literal spatially straightened original map and its chosen full frame. -/
  referenceFrame : CobordismFixedBoundaryAmbientFrame incl
    (sectionGaugePhysicalMap W forward T₀ 0 u.map)
  referenceLower : ∀ c,
    sectionGaugePhysicalMap W forward T₀ 0 u.map (c, chordStart) ∈ range j₀
  referenceUpper : ∀ c,
    sectionGaugePhysicalMap W forward T₀ 0 u.map (c, chordFinish) ∈ range j₁
  referenceCompactTube : CobordismFixedBoundaryCompactTube incl j₀ j₁
    (sectionGaugePhysicalMap W forward T₀ 0 u.map) referenceFrame.matrix
  planes_eq_reference : planes = cobordismFixedBoundaryTracePlanes j₀ j₁
    (sectionGaugePhysicalMap W forward T₀ 0 u.map) referenceFrame.frame referenceLower referenceUpper
  referenceFeature_firstJetBound : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap (cobordismFixedBoundaryFeature incl
      (sectionGaugePhysicalMap W forward T₀ 0 u.map) referenceFrame.matrix))
        Floer.closedStrip z‖ ≤ B
  /-- Preserve the chosen raw weighted tube, including its original compact geometry. -/
  rawTube : SpatialStripTube I (M := Target) δ planes
  raw_compactTube : rawTube.compactTube = referenceCompactTube.tube
  raw_radius : rawTube.radius = tube.radius
  raw_radius_le_compact : rawTube.radius ≤ referenceCompactTube.radius
  raw_map_zero : rawTube.map 0 = sectionGaugePhysicalMap W forward T₀ 0 u.map
  raw_frame_zero : ∀ z ξ (h0 : (0 : Fibre) ∈ ball 0 rawTube.radius),
    ((rawTube.tube_frame z 0 h0).symm ξ : Fibre) =
      (referenceFrame.frame (stripParameter z.1, chordParameter z.2) ξ : Fibre)
  tube_eq_relative_raw : tube = relativeMovingTube W forward rawTube 0 T₀

/-- Construct the reference chart from the actual original native solution,
its retained positive weight and its genuine full end jets. The source
straightening preserves both full chords and all sphere factors. -/
theorem exists_movingReferenceReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : ∀ c, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 c) K₀)
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)} (T₀ : ℝ)
    (u : ContinuationStrip K
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
      (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    Nonempty (MovingReferenceReadout W forward j₀ j₁ K₀ T₀ u δ) := by
  let v := sectionGaugePhysicalMap W forward T₀ 0 u.map
  have hv := referencePullback_smooth W forward T₀ u.map u.smooth
  have hv₀ (c : ChordInterval) : v (c, chordStart) ∈ range j₀ := by
    rw [hj₀ c]
    exact (sectionGaugePhysicalMap_lower_iff W forward T₀ 0 u.map c K₀).2 (u.atLower c)
  have hv₁ (c : ChordInterval) : v (c, chordFinish) ∈ range j₁ := by
    change sectionGaugePhysicalMap W forward T₀ 0 u.map (c, chordFinish) ∈ range j₁
    rw [sectionGaugePhysicalMap_upper]
    exact u.atUpper c
  obtain ⟨Fr, BF, hBF, hFr⟩ := exists_reference_fullAmbientFrameBounded W forward u hEnd T₀
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube incl j₀ j₁ v
    Fr.matrix Fr.frame Fr.matrix_eq hv₀ hv₁
  obtain ⟨l, hl, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := |T₀| + 2) (by positivity)
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let t : C(Square, ℝ) := ⟨fun a ↦ (a.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let p : C(Square, Ambient) := ⟨incl ∘ v, (incl).contMDiff.continuous.comp v.continuous⟩
  let compactFeature : C(Square, Feature) := ℓ.prodMk (cobordismFixedBoundaryFeature incl v Fr.matrix)
  let χ := stripMap compactFeature
  let rawReadout (x : Feature × Fibre) := T.smoothReadout (x.1.2, x.2)
  let clock (x : Feature) : Point := (x.1, x.2.1)
  let q : Feature × Fibre → Ambient := fun p ↦
    relativePhysicalReadout W forward 0 clock rawReadout (T₀, p)
  have hRawReadout : ContDiff ℝ ∞ rawReadout :=
    T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hclock : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_relativePhysicalReadout W forward 0 hclock hRawReadout).comp
      (contDiff_const.prodMk contDiff_id)
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn hv).contDiffOn
  have tSmooth : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hℓ : stripMap ℓ = fun z : Point ↦ continuationBoundedLength (|T₀| + 2) z.1 :=
    funext fun z ↦ hl z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [hℓ]
    exact ((contDiff_continuationBoundedLength (|T₀| + 2)).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl v Fr hv)
  obtain ⟨BP, hBP, hP⟩ := exists_reference_ambient_firstJetBound W forward u hEnd T₀
  obtain ⟨BL, hBL, hL⟩ := exists_continuationBoundedLength_firstJetBound_at (|T₀| + 2) (by positivity)
  have ht (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap t) Floer.closedStrip z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap t) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip z hz)]
  obtain ⟨Bpf, hBpf, hpf⟩ := exists_nativeContinuation_prodMk_firstJetBound p Fr.matrix
    pSmooth Fr.matrix_smooth hBP hBF hP hFr
  obtain ⟨Bb, hBb, hB⟩ := exists_nativeContinuation_prodMk_firstJetBound t (p.prodMk Fr.matrix)
    tSmooth (pSmooth.prodMk Fr.matrix_smooth) (norm_nonneg _) hBpf ht hpf
  have hBase : t.prodMk (p.prodMk Fr.matrix) = cobordismFixedBoundaryFeature incl v Fr.matrix := rfl
  rw [hBase] at hB
  obtain ⟨Bχ, _, hBχ⟩ := exists_nativeContinuation_prodMk_firstJetBound ℓ
    (cobordismFixedBoundaryFeature incl v Fr.matrix) ℓSmooth
    (tSmooth.prodMk (pSmooth.prodMk Fr.matrix_smooth)) hBL hBb (by rwa [hℓ]) hB
  have hclockEq (z : Point) (hz : z ∈ Floer.closedStrip) :
      clock (χ z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2) :=
    Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hCenter (a : Square) :
      Injective (vertical q (compactFeature a, 0)) ∧ q (compactFeature a, 0) ∈ ambientSphereOpen (D := D) := by
    let f := cobordismFixedBoundaryFeature incl v Fr.matrix a
    have hV : vertical rawReadout (compactFeature a, 0) = fiberDerivative T.smoothReadout (f, 0) := by
      have hQ := hasFDerivAt_fiberDerivative rawReadout
        (hRawReadout.differentiable (by simp) (compactFeature a, 0))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (f, 0))
      simpa only [vertical, fiberDerivative] using hQ.unique hT
    have hI : Injective (vertical rawReadout (compactFeature a, 0)) :=
      hV.symm ▸ T.readout_deriv_injective a 0 (mem_ball_self T.radius_pos)
    have hI' : Injective (vertical q (compactFeature a, 0)) :=
      (injective_vertical_shearReadout_iff W
        ((contDiff_relativeFiniteClock forward 0).comp
          (contDiff_fst.prodMk (hclock.comp contDiff_snd)))
        hRawReadout T₀ (compactFeature a) 0).2 hI
    refine ⟨hI', ?_⟩
    change planarGaugeAmbientMotion W _ (T.smoothReadout (f, 0)) ∈ ambientSphereOpen (D := D)
    rw [planarGaugeAmbientMotion_mem_ambientSphereOpen,
      ← T.exact_readout a 0 (mem_ball_self T.radius_pos)]
    exact inclusion_mem_ambientSphereOpen _
  obtain ⟨bg, U, r, hU, hr, hrT, hbg, hBg, hDomain⟩ :=
    exists_nativeContinuationCoefficientRadius compactFeature hχ hBχ q hq
      isOpen_ambientSphereOpen T.radius_pos hCenter
  obtain ⟨Raw, hCompact, hRad, hMap, hOriginFrame, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ v Fr.matrix Fr.frame
      Fr.matrix_eq hv₀ hv₁ hv Fr.matrix_smooth T r hr hrT δ hδ
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁
  let S := relativeMovingTube W forward Raw 0 T₀
  have hSrad : S.radius = r := hRad
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let a := (stripParameter z.1, chordParameter z.2)
    have hRaw : rawReadout (χ z, x) = incl (Raw.tube (z, x)) := by
      change T.smoothReadout (cobordismFixedBoundaryFeature incl v Fr.matrix a, x) = _
      rw [← T.exact_readout a x (ball_subset_ball (hRad.trans_le hrT) hx),
        ← hCompact, Raw.compactTube_pullback]
    change planarGaugeAmbientMotion W
      (relativeFiniteClock forward 0 (T₀, clock (χ z))) (rawReadout (χ z, x)) = _
    rw [hclockEq z hz, hRaw]
    have hclockRead : relativeFiniteClock forward 0
        (T₀, (continuationBoundedLength (|T₀| + 2) z.1, z.2)) =
        sectionGaugeClock forward 0 T₀ a := by
      rw [relativeFiniteClock_eq_sectionGaugeClock forward 0 T₀
        (show (continuationBoundedLength (|T₀| + 2) z.1, z.2) ∈ Floer.closedStrip from hz)]
      exact referenceClock_at_boundedLength forward T₀ z.1 (chordParameter z.2)
    rw [hclockRead, planarGaugeAmbientMotion_inclusion]
    rfl
  have hSmap : S.map 0 = u.map := by
    rw [relativeMovingTube_map, hMap]
    exact sectionGaugePhysicalMap_inverse W forward T₀ 0 u.map
  have hSEnds (b) (t : ChordInterval) :
      S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t := by
    have he := relativeMovingTube_chords W forward Raw 0 T₀ b t
    have hvEnds := sectionGaugePhysicalMap_chords W forward T₀ 0 u.map t
    exact ⟨he.1.trans ((hEnds b t).1.trans (hvEnds.1.trans (u.atOutput t))),
      he.2.trans ((hEnds b t).2.trans (hvEnds.2.trans (u.atInput t)))⟩
  have hSSides (b) (hb : b ∈ S.region) (s : ℝ) :
      S.map b (stripParameter s, chordStart) ∈
          cobordismFixedBoundaryLower (profile W forward T₀ (stripParameter s)) K₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁ := by
    obtain ⟨hlo, hup⟩ := hSides b hb s
    rw [hj₀ (stripParameter s)] at hlo
    refine ⟨(relativeMovingTube_lower_iff W forward Raw 0 T₀ b (stripParameter s) K₀).2 hlo, ?_⟩
    change (relativeMovingTube W forward Raw 0 T₀).map b (stripParameter s, chordFinish) ∈ range j₁
    rw [relativeMovingTube_upper]
    exact hup
  have hTangents := cobordismFixedBoundary_movingWeightedTube_sideTangents Fr T hv₀ hv₁
    hδ Raw hCompact (hRad.trans_le hrT) (relativeContinuationTubeGauge W forward 0 T₀)
  exact ⟨{
    planes := planes
    tube := S
    map_zero := hSmap
    ends := hSEnds
    sides := hSSides
    lower_tangent := hTangents.1
    upper_tangent := hTangents.2
    feature := χ
    feature_smooth := hχ
    readout := q
    readout_smooth := hq
    clock := clock
    clock_smooth := hclock
    clock_eq := hclockEq
    readout_eq := hRead
    background := bg
    backgroundDomain := U
    backgroundDomain_open := hU
    background_mem := hBg
    background_jet := hbg
    coefficientDomain := hSrad.symm ▸ hDomain
    compactFeature := compactFeature
    feature_eq_stripMap := rfl
    referenceFrame := Fr
    referenceLower := hv₀
    referenceUpper := hv₁
    referenceCompactTube := T
    planes_eq_reference := rfl
    referenceFeature_firstJetBound := ⟨Bb, hBb, hB⟩
    rawTube := Raw
    raw_compactTube := hCompact
    raw_radius := rfl
    raw_radius_le_compact := hRad.trans_le hrT
    raw_map_zero := hMap
    raw_frame_zero := hOriginFrame
    tube_eq_relative_raw := rfl }⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
