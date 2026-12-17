module

public import JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialEndFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex
public import JainFirst.Native.StripAnalysis.TwoEndDecay
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
# Fredholm reduction for an actual compatible proper-stage strip

For the fixed height Hamiltonian, the actual nonlinear section at an
arbitrary strip with locally round ends has the Fredholm index of the
constant round principal on the same completed moving-plane domain.
There is no global roundness, surjectivity or count hypothesis.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 175000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Q" z:max => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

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

/-- The actual weighted section, in the original nonlinear spatial chart.
The reference operator acts on the identical moving-boundary completion. -/
@[expose] def MixedStageCompatibleCoreFredholmAt (axes : D → Vec3)
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage}
    (u : Strip A i o) (δ : ℝ) : Prop :=
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let w := m.straightened axes
  ∃ (T : StripProductTransport w) (b : Point →ᵇ Jets),
    (∀ z ∈ closedStrip, b z = mixedStageCompatibleCoreSpatialJetAt G axes m T z) ∧
    let planes := mixedStageCompatibleCoreSpatialPlanes G φ axes m T
    let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure
    let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure
    ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
      (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
      (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
      b ∈ boundedCompositionDomain U ∧ S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T ∧
      S.map 0 = u.map ∧
      let c := S.spatialSectionChart b U hU g f hG hF A i o
      let D₀ := S.spatialLinearization b U hU g f hG hF
      let Jr := (mixedStageCompatibleCoreSpatialReferenceComplex G axes m).toLinearMap.toContinuousLinearMap
      c.SectionRealized A i o B₀ (nativeStageBrane stage) ∧ HasFDerivAt c.sectionMap D₀ 0 ∧
      D₀.IsFredholm ∧ D₀.index = (stripConstantPrincipal Jr δ planes 4).index ∧
      (stripConstantPrincipal Jr δ planes 4).IsFredholm

/-- Uniform in the finite actual proper-stage ends, every true strip for
the chosen height and an arbitrary compatible core has the round-model
index on the exact same moving-plane domain at all permitted weights. -/
theorem exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      (A.hamiltonian = (mixedStageRoundData axes).hamiltonian) →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ (stage : Finset E) (i o : mixedStageChord G A stage) (u : Strip A i o)
        (δ : ℝ), 0 < δ → δ < ε → MixedStageCompatibleCoreFredholmAt G φ axes u δ := by
  obtain ⟨ε, hε, hProfiles⟩ := exists_mixedStageCompatibleCore_uniform_normalizedEndC1 G φ axes hnd hfinite
  refine ⟨ε, hε, fun A hH hRound stage i o u δ hδ hδε ↦ ?_⟩
  obtain ⟨γ, hγ, hProfiles⟩ := hProfiles A hH hRound
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let w := m.straightened axes
  have hw : w = chordFlowStraightenedMap hω u := MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH u
  have hw' : w = (chordFlowStraightenedStrip hσ u).map := hw
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified w (m.straightened_smooth axes)
  have hLocalGeometry (positive : Bool) :
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (c : StripTransverseModel Fibre),
        let a := (if positive then i else o).val chordStart
        (∀ t, w (side positive, t) = a) ∧ a ∈ ψ.source ∧ ψ a = 0 ∧
        ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (mixedStageRoundData axes) 0 1 ⁻¹' edgeStage stage)
          c.upperPlane ∧
        (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
        (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible ∧
        ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
          stripMap w (s, t) ∈ ψ.source ∧ ‖ψ (stripMap w (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap w) closedStrip (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
    let g := if positive then i else o
    obtain ⟨ψ, hψ, c, hz, hl, hu, hc, hinv, hp⟩ := hProfiles stage g
    refine ⟨ψ, c, ?_, hψ, hz, hl, ?_, hc, hinv δ (by rwa [abs_of_pos hδ]), ?_⟩
    · rw [hw]
      cases positive
      · exact chordFlowStraightenedMap_atOutput hω u
      · exact chordFlowStraightenedMap_atInput hω u
    · rwa [mixedStageCompatibleCore_chordFlow_eq axes hH] at hu
    · rw [hw', closedStrip_eq_stripProduct]
      cases positive
      · exact (hp true i u).2 κ hκ hκγ
      · exact (hp false o u).2 κ hκ hκγ
  have hBackgroundEnds (positive : Bool) :
      ∃ (a : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞),
        (∀ t, w (side positive, t) = a) ∧ a ∈ ψ.source ∧ ψ a = 0 ∧
        ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
          stripMap w (s, t) ∈ ψ.source ∧ ‖ψ (stripMap w (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap w) closedStrip (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
    obtain ⟨ψ, _, ha, hψ, hz, _, _, _, _, hp⟩ := hLocalGeometry positive
    exact ⟨_, ψ, ha, hψ, hz, hp⟩
  obtain ⟨b, _, hCompact, hJet⟩ := exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails
    G axes m T (subset_univ _) hCert hκ hBackgroundEnds
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, _, hRealized, hFD⟩ :=
    exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground G φ axes u T hH δ hδ b hJet hCompact
  refine ⟨T, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hRealized, hFD, ?_⟩
  let planes := mixedStageCompatibleCoreSpatialPlanes G φ axes m T
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure
  let Jround := mixedStageCompatibleCoreSpatialReferenceComplex G axes m
  let Jpath : C(Square, AlmostComplexStructure Fibre) :=
    ⟨mixedStageCompatibleCoreSpatialCompactCentreComplex G axes m T A,
      continuous_mixedStageCompatibleCoreSpatialCompactCentreComplex G φ axes m T A⟩
  let qpath : C(Point, Square) :=
    ⟨fun z ↦ Q z, (continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)⟩
  let J := Jpath ∘ qpath
  let K := fun z : Point ↦ fderiv ℝ (fun x : Fibre ↦ f (b z, x)) 0
  have hZero (z : Point) (hz : z ∈ openStrip) : S.pairZerothResidualInFrame A z 0 = 0 :=
    S.pairZerothResidualInFrame_eq_zero_of_strip A u hMap hz
  have hCentre (z : Point) : S.tube (z, 0) = stripMap u.map z := by
    calc
      _ = S.compactTube (Q z, 0) := (S.compactTube_pullback z 0).symm
      _ = m.map (Q z) := by rw [hTube, mixedStageCompatibleCoreSpatialCompactTube_zero]
      _ = _ := rfl
  have hLocal (positive : Bool) :
      ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame planes (stripAlmostComplexPrincipal J) κ,
        {z : Point | if positive then R < z.1 else z.1 < -R} ⊆ F.region ∧
        (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible ∧
        (∀ z ∈ F.region ∩ closedStrip, J z = Jround) ∧
        ∃ C ≥ (0 : ℝ), ∀ z ∈ F.region ∩ openStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    obtain ⟨ψ, c, ha, hψ, hz, hl, hu, hc, hinv, C, hC, hProfile⟩ := hLocalGeometry positive
    obtain ⟨W, hW, hChord, hJW⟩ := hRound stage (if positive then i else o)
    have hChord' : ∀ t ∈ Width, (t, (if !positive then o else i).val (chordParameter t)) ∈ W := by
      cases positive <;> exact hChord
    obtain ⟨r, _, hEndW⟩ := u.exists_endGraph_mapsTo_of_isOpen (!positive) isCompact_Icc hW hChord'
    have hFar : ∀ᶠ s : ℝ in tail positive, if !positive then s ≤ -r else r ≤ s := by
      cases positive
      · exact eventually_le_atBot (-r)
      · exact eventually_ge_atTop r
    have hFrozen : ∀ᶠ s in tail positive, ∀ t ∈ Width, (t, S.tube ((s, t), 0)) ∈ W := by
      filter_upwards [hFar] with s hs t ht
      rw [hCentre]
      exact hEndW s t ht hs
    obtain ⟨R, hR, F, hModel, hCoverage, hFixed, hK⟩ :=
      exists_mixedStageCompatibleCoreSpatial_endFrame G φ axes m T hH hCert S hTube positive ha ψ hψ hz c
        hl hu hc hκ hC hProfile hW hJW hFrozen hZero b hJet
    refine ⟨R, hR, F, hCoverage, ?_, hFixed, hK⟩
    rw [hModel]
    exact hinv
  obtain ⟨R₀, hR₀, left, hLeft, hLeftInv, hFixedLeft, C₀, _, hK₀⟩ := hLocal false
  obtain ⟨R₁, _, right, hRight, hRightInv, hFixedRight, C₁, _, hK₁⟩ := hLocal true
  let R := max R₀ R₁
  have hR : 0 ≤ R := hR₀.trans (le_max_left _ _)
  have hLeft' : {z : Point | z.1 < -R} ⊆ left.region := by
    intro z hz
    apply hLeft
    change z.1 < -(max R₀ R₁) at hz
    change z.1 < -R₀
    linarith [le_max_left R₀ R₁]
  have hRight' : {z : Point | R < z.1} ⊆ right.region :=
    fun z hz ↦ hRight ((le_max_right R₀ R₁).trans_lt hz)
  have hK : Continuous K := by
    let q : Point → Jets × Fibre := fun z ↦ (b z, 0)
    have hq : Continuous q := b.continuous.prodMk continuous_const
    have hd : MapsTo q univ (U ×ˢ ball (0 : Fibre) S.radius) :=
      fun z _ ↦ ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
    have hC := continuousOn_univ.1 ((S.spatialHadamard_smooth U hU f hF).continuousOn.comp
      hq.continuousOn hd)
    refine hC.congr fun z ↦ ?_
    exact fiberHadamardFactor_zero f (b z)
  have hKdec : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    apply exists_global_strip_expDecay_of_tailBounds K hK.continuousOn hκ.le (R := R) (C₀ := C₀) (C₁ := C₁)
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₀ (z.1, t) ⟨hLeft' hs, ht⟩) z.2 hz
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₁ (z.1, t) ⟨hRight' hs, ht⟩) z.2 hz
  obtain ⟨C, hC, hKd⟩ := hKdec
  let Ω := StripProductTransport.modelSymplecticForm w
  have hLag (q : Bool) (s : ℝ) : Ω.IsLagrangian (planes q s) :=
    mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ axes m T q s
  have hPrincipal (z : Point) (hz : z ∈ openStrip) : g (b z, 0) =
      (Jpath (qpath z)).toLinearMap.toContinuousLinearMap := by
    rw [hJet z (Ioo_subset_Icc_self hz)]
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet G φ axes m T A (Q z) _ _
  let leftRound := left.congrPrincipal
    (K := fun _ : Point ↦ Jround.toLinearMap.toContinuousLinearMap)
    (fun z hz ↦ congrArg (fun F : AlmostComplexStructure Fibre ↦ F.toLinearMap.toContinuousLinearMap)
      (hFixedLeft z hz).symm)
  let rightRound := right.congrPrincipal
    (K := fun _ : Point ↦ Jround.toLinearMap.toContinuousLinearMap)
    (fun z hz ↦ congrArg (fun F : AlmostComplexStructure Fibre ↦ F.toLinearMap.toContinuousLinearMap)
      (hFixedRight z hz).symm)
  have hIndex := S.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm
    hδ.le b U hU g f hG hF hBg right.model Ω (planes false 0) (hLag false 0) Jround
      (mixedStageCompatibleCoreSpatialReferenceComplex_compatible G axes m)
      Jpath (mixedStageCompatibleCoreSpatialCompactCentreComplex_compatible G axes m T A)
      qpath (contDiffOn_mixedStageCompatibleCoreSpatialCompactPrincipal_pullback G φ axes m T A)
      K hPrincipal (fun _ _ ↦ rfl) hκ ⟨C, hC, fun z hz ↦ hKd z (Ioo_subset_Icc_self hz)⟩
      R hR leftRound rightRound hLeft' hRight' (by
        rintro z ⟨hz | hz, hcl⟩
        · exact hFixedLeft z ⟨hz, hcl⟩
        · exact hFixedRight z ⟨hz, hcl⟩)
      hRightInv hLeftInv hRightInv (by
        intro s t _
        obtain ⟨n, e, hSmooth, hSpan⟩ := exists_mixedStageCompatibleCoreSpatialTraceSpan G φ axes m T s
        exact ⟨Fin n, inferInstance, univ, isOpen_univ, mem_univ t, fun t i ↦ e i t,
          fun i ↦ (hSmooth i).contDiffOn, fun t _ ↦ hLag s t, fun t _ ↦ hSpan t⟩)
  rwa [(S.spatialSection_hasFDerivAt_zero b U hU g f hG hF hBg).fderiv] at hIndex

end JainFirst.Pairwise
