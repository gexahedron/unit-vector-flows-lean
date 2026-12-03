module

public import JainFirst.Pairwise.MixedStageSpatialSection
public import JainFirst.Pairwise.MixedStageSpatialEndFrame
public import JainFirst.Pairwise.MixedStageNormalizedEndC1
public import JainFirst.Pairwise.MixedStageSpatialTraceSpan
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex
public import JainFirst.Native.StripAnalysis.TwoEndDecay
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual weighted Fredholm linearization of mixed-stage strips

The full nonlinear section, literal moving boundary traces, and normalized
end comparisons give the index of the actual completed derivative. Its
integer index is the round moving-boundary index on the very same domain.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "endCoord" b:max => (ite (b = true) chordFinish chordStart)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem strip_slice_norm_le_of_open {Z : Type} [NormedAddCommGroup Z]
    {K : Point → Z} (hK : ContinuousOn K closedStrip) {s C : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ‖K (s, t)‖ ≤ C) :
    ∀ t ∈ Width, ‖K (s, t)‖ ≤ C := by
  intro t ht
  have hc : ContinuousOn (fun t : ℝ ↦ ‖K (s, t)‖) Width :=
    (hK.norm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw ↦ hw))
  have ht' : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact ContinuousWithinAt.closure_le ht' ((hc t ht).mono Ioo_subset_Icc_self) continuousWithinAt_const h

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "data" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (data axes) stage

/-- A realized mixed-stage chart with the actual Fredholm derivative and
its round moving-boundary index on the exact same weighted domain. -/
@[expose] def MixedStageSpatialFredholmChart
    (axes : D → Vec3) {stage : Finset E} {i o : Ch axes stage}
    (u : Strip (data axes) i o) (δ : ℝ) : Prop :=
  let A := data axes
  ∃ T : StripProductTransport (chordFlowStraightenedMap hω u),
    (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (chordFlowStraightenedMap hω u) d)
      (T.coords d).matrix) ∧
    ∃ b : Point →ᵇ Jets,
      (∀ z ∈ closedStrip, b z = mixedStageSpatialJetAt G axes u T z) ∧
      let planes := mixedStageSpatialPlanes G φ axes u T
      let g := mixedStageSpatialPrincipal G φ axes u A.complexStructure
      let f := mixedStageSpatialZerothResidual G φ axes u A.complexStructure
      ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
        (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
        (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
        b ∈ boundedCompositionDomain U ∧
        S.compactTube = mixedStageSpatialCompactTube G φ axes u T ∧ S.map 0 = u.map ∧
        let c := S.spatialSectionChart b U hU g f hG hF A i o
        let D₀ := S.spatialLinearization b U hU g f hG hF
        let Jr := (mixedStageSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap
        c.SectionRealized A i o B₀ (nativeStageBrane stage) ∧ HasFDerivAt c.sectionMap D₀ 0 ∧
        D₀.IsFredholm ∧ D₀.index = (stripConstantPrincipal Jr δ planes 4).index ∧
        (stripConstantPrincipal Jr δ planes 4).IsFredholm

/-- Every actual finite transverse height datum gives Fredholm realized
sections for all native strips at every sufficiently small positive weight. -/
theorem exists_mixedStage_fredholm_spatialSectionCharts_of_nondegenerate (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (data axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (data axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (Ch axes stage)) :
    ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage) (u : Strip (data axes) i o)
      (δ : ℝ), 0 < δ → δ < ε → MixedStageSpatialFredholmChart G φ axes u δ := by
  obtain ⟨ε, hε, γ, hγ, hRef⟩ := exists_mixedStage_uniform_normalizedEndC1 G φ axes hnd hfinite
  refine ⟨ε, hε, fun stage i o u δ hδ hδε ↦ ?_⟩
  obtain ⟨T, hCert, b, hJet, hSection⟩ := exists_mixedStage_fullSection G φ axes u (hnd stage) δ hδ
  let A := mixedStageRoundData axes
  let Straight := chordFlowStraightenedMap hω u
  let planes := mixedStageSpatialPlanes G φ axes u T
  let g := mixedStageSpatialPrincipal G φ axes u A.complexStructure
  let f := mixedStageSpatialZerothResidual G φ axes u A.complexStructure
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, _, hRealized, hFD⟩ := hSection
  refine ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hRealized, hFD, ?_⟩
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  let Jround := mixedStageSpatialReferenceComplex G axes u
  let J : Point → AlmostComplexStructure Fibre := fun _ ↦ Jround
  let K := fun z : Point ↦ fderiv ℝ (fun x : Fibre ↦ f (b z, x)) 0
  have hZero (z : Point) (hz : z ∈ openStrip) : S.pairZerothResidualInFrame A z 0 = 0 :=
    S.pairZerothResidualInFrame_eq_zero_of_strip A u hMap hz
  have hLocal (positive : Bool) :
      ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame planes (stripAlmostComplexPrincipal J) κ,
        {z : Point | if positive then R < z.1 else z.1 < -R} ⊆ F.region ∧
        (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible ∧
        ∃ C ≥ (0 : ℝ), ∀ z ∈ F.region ∩ openStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    let chord := if positive then i else o
    obtain ⟨ψ, hψ, c, hzero, _, h₀, h₁, hc, hInv, hProfiles⟩ := hRef stage chord
    have hData : (∀ t, Straight (endCoord positive, t) = chord.val chordStart) ∧
        ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
          stripMap Straight (s, t) ∈ ψ.source ∧ ‖ψ (stripMap Straight (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap Straight) closedStrip (s, t)‖ ≤
              C * Real.exp (-κ * |s|) := by
      cases positive
      · obtain ⟨ha, hp⟩ := hProfiles true i u
        obtain ⟨C, hC, hProf⟩ := hp κ hκ hκγ
        refine ⟨ha, C, hC, ?_⟩
        rw [closedStrip_eq_stripProduct]
        exact hProf
      · obtain ⟨ha, hp⟩ := hProfiles false o u
        obtain ⟨C, hC, hProf⟩ := hp κ hκ hκγ
        refine ⟨ha, C, hC, ?_⟩
        rw [closedStrip_eq_stripProduct]
        exact hProf
    obtain ⟨ha, C, hC, hProfile⟩ := hData
    obtain ⟨R, hR, F, hModel, hCoverage, hK⟩ := exists_mixedStageSpatial_endFrame G φ axes u T hCert
      S hTube positive ha ψ hψ hzero c h₀ h₁ hc hκ hC hProfile hZero b hJet
    refine ⟨R, hR, F, hCoverage, ?_, hK⟩
    rw [hModel]
    exact hInv δ (by rwa [abs_of_nonneg hδ.le])
  obtain ⟨R₀, hR₀, left, hLeft, hLeftInv, C₀, _, hK₀⟩ := hLocal false
  obtain ⟨R₁, _, right, hRight, hRightInv, C₁, _, hK₁⟩ := hLocal true
  let R := max R₀ R₁
  have hR : 0 ≤ R := hR₀.trans (le_max_left _ _)
  have hLeft' : {z : Point | z.1 < -R} ⊆ left.region := by
    intro z hz
    apply hLeft
    change z.1 < -R at hz
    change z.1 < -R₀
    exact hz.trans_le (neg_le_neg (le_max_left _ _))
  have hRight' : {z : Point | R < z.1} ⊆ right.region := by
    intro z hz
    apply hRight
    change R < z.1 at hz
    change R₁ < z.1
    exact lt_of_le_of_lt (le_max_right _ _) hz
  have hK : Continuous K := by
    let q : Point → Jets × Fibre := fun z ↦ (b z, 0)
    have hq : Continuous q := b.continuous.prodMk continuous_const
    have hd : MapsTo q univ (U ×ˢ ball (0 : Fibre) S.radius) :=
      fun z _ ↦ ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
    have hC := continuousOn_univ.1 ((S.spatialHadamard_smooth U hU f hF).continuousOn.comp
      hq.continuousOn hd)
    refine hC.congr ?_
    intro z
    exact fiberHadamardFactor_zero f (b z)
  have hKdec : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    apply exists_global_strip_expDecay_of_tailBounds K hK.continuousOn hκ.le (R := R) (C₀ := C₀) (C₁ := C₁)
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₀ (z.1, t) ⟨hLeft' hs, ht⟩) z.2 hz
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₁ (z.1, t) ⟨hRight' hs, ht⟩) z.2 hz
  obtain ⟨C, hC, hKd⟩ := hKdec
  let Ω := StripProductTransport.modelSymplecticForm Straight
  have hLag (q : Bool) (s : ℝ) : Ω.IsLagrangian (planes q s) :=
    mixedStageSpatialPlanes_isLagrangian G φ axes u T q s
  have hComp : Ω.Compatible Jround := mixedStageSpatialReferenceComplex_compatible G axes u
  let Jpath : C(PUnit, AlmostComplexStructure Fibre) := ContinuousMap.const _ Jround
  let qpath : C(Point, PUnit) := ContinuousMap.const _ PUnit.unit
  have hJ : ContDiffOn ℝ ∞ (fun z : Point ↦ (Jpath (qpath z)).toLinearMap.toContinuousLinearMap)
      closedStrip := by
    simpa only [Jpath, qpath, ContinuousMap.const_apply] using
      (contDiffOn_const (c := Jround.toLinearMap.toContinuousLinearMap) :
        ContDiffOn ℝ ∞ _ closedStrip)
  have hPrincipal (z : Point) (hz : z ∈ openStrip) : g (b z, 0) =
      (Jpath (qpath z)).toLinearMap.toContinuousLinearMap := by
    have hc := Ioo_subset_Icc_self hz
    rw [hJet z hc]
    change mixedStageSpatialPrincipal G φ axes u (A).complexStructure
      ((mixedStageSpatialFeatureMap G axes u T z, _), 0) = Jround.toLinearMap.toContinuousLinearMap
    rw [mixedStageSpatialReferenceComplex_matrix]
    exact mixedStageSpatialPrincipal_eq_fixedRound G φ axes u T z hc _ _
  have hIndex := S.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm
    hδ.le b U hU g f hG hF hBg right.model Ω (planes false 0) (hLag false 0) Jround hComp
      Jpath (fun _ ↦ hComp) qpath hJ K hPrincipal (fun _ _ ↦ rfl) hκ
      ⟨C, hC, fun z hz ↦ hKd z (Ioo_subset_Icc_self hz)⟩
      R hR left right hLeft' hRight' (fun _ _ ↦ rfl) hRightInv hLeftInv hRightInv (by
        intro side s _
        obtain ⟨n, e, hSmooth, hSpan⟩ := exists_mixedStageSpatialTraceSpan G φ axes u T side
        exact ⟨Fin n, inferInstance, univ, isOpen_univ, mem_univ s, fun t i ↦ e i t,
          fun i ↦ (hSmooth i).contDiffOn, fun t _ ↦ hLag side t, fun t _ ↦ hSpan t⟩)
  rwa [(S.spatialSection_hasFDerivAt_zero b U hU g f hG hF hBg).fderiv] at hIndex

/-- One actual finite transverse height selection, independently of the
strips, realizes all these Fredholm charts on one open weight interval. -/
theorem exists_mixedStage_uniform_fredholm_spatialSectionCharts :
    ∃ axes : D → Vec3, ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage)
      (u : Strip (data axes) i o) (δ : ℝ), 0 < δ → δ < ε → MixedStageSpatialFredholmChart G φ axes u δ := by
  obtain ⟨axes, hnd, hfinite⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData D)
  exact ⟨axes, exists_mixedStage_fredholm_spatialSectionCharts_of_nondegenerate G φ axes hnd hfinite⟩

end JainFirst.Pairwise
