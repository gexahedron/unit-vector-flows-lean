module

public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
public import JainFirst.Pairwise.SpatialStripTubeOpenRange
import all JainFirst.NativeInterface.V2.Strips

/-! Transfer unchanged physical residuals to the completed weighted
state derivative, without choosing a new slice or a new boundary frame. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance frozenJointFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := E) 4
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

local instance frozenJointFiniteMaps : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance frozenJointFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance frozenJointFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance frozenJointJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance frozenJointJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance frozenJointFiniteFeaturesMap : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance frozenJointProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance frozenJointProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

namespace CobordismFixedBoundaryNormedJointSection

variable {B : Λ → StripData form} {a₀ : Λ}
variable {paramSection : Λ → StripLp (E := E) 4}
variable {paramDerivative : Λ →L[ℝ] StripLp (E := E) 4}
variable {K : Set (ℝ × M)} {margin : ℝ}
  (J : CobordismFixedBoundaryNormedJointSection u C B a₀ paramSection paramDerivative K margin)

/-- If two parameters give the same physical residual on all nearby
smooth states, their original weighted linearizations agree. -/
theorem stateFDeriv_eq_of_eqOn_nearbyResidual
    (a : Λ) {V : Set State} (hV : IsOpen V) (hV₀ : 0 ∈ V)
    (hVU : V ⊆ C.S.fullBoundedValue ⁻¹' ball 0 J.radius)
    (hResidual : ∀ b ∈ V ∩ C.S.core, ∀ z ∈ openStrip,
      stripResidual (B a) (C.S.map b) z = stripResidual (B a₀) (C.S.map b) z) :
    fderiv ℝ (fun b : State ↦ J.sectionMap (b,a)) 0 = C.linearization := by
  let f : State → Range := fun b ↦ J.sectionMap (b,a)
  let g : State → Range := fun b ↦ J.sectionMap (b,a₀)
  have hc (p : Λ) : ContinuousOn (fun b : State ↦ J.sectionMap (b,p)) V :=
    J.joint_smooth.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb ↦ ⟨hVU hb, mem_univ p⟩)
  have hcore : EqOn f g (V ∩ C.S.core) := by
    intro b hb
    obtain ⟨ξ, hξ, hjet⟩ := C.S.core_realized hb.2
    apply Lp.ext
    filter_upwards [J.actual_smooth_residual b (hVU hb.1) ξ hξ hjet a,
      J.actual_smooth_residual b (hVU hb.1) ξ hξ hjet a₀,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hf hg hz
    dsimp [f,g] at *
    rw [hf,hg,hResidual b hb z hz]
  have hd : V ⊆ closure (V ∩ C.S.core) := fun b hb ↦
    hV.inter_closure ⟨hb, C.S.region_subset_closure_core (J.slice_subset_region (hVU hb))⟩
  have he : EqOn f g V :=
    hcore.of_subset_closure (hc a) (hc a₀) inter_subset_left hd
  have hg : EqOn g C.sectionMap V := fun b hb ↦ J.state_reference b (hVU hb)
  change fderiv ℝ f 0 = C.linearization
  exact ((he.trans hg).eventuallyEq_of_mem (hV.mem_nhds hV₀)).fderiv_eq.trans
    C.section_hasFDerivAt_zero.fderiv

/-- Equality of the physical time term on an open target neighborhood
of the compactified centre persists to the derivative of the original
completed weighted section. -/
theorem stateFDeriv_eq_of_eqOn_openTimeTerm
    (a : Λ) {U : Set M} (hU : IsOpen U) (hCentre : ∀ q, C.S.map 0 q ∈ U)
    (hTime : ∀ (m : C(ChordInterval × ChordInterval, M)) (z : Point),
      z ∈ openStrip → stripMap m z ∈ U →
      (B a).complexStructure.tangentEndomorphism (z.2, stripMap m z)
          (stripTimeDerivative (B a) m z) =
        (B a₀).complexStructure.tangentEndomorphism (z.2, stripMap m z)
          (stripTimeDerivative (B a₀) m z)) :
    fderiv ℝ (fun b : State ↦ J.sectionMap (b,a)) 0 = C.linearization := by
  obtain ⟨r, hr, _, hMaps⟩ := C.S.exists_stripMap_mem_open_of_smallValue hU hCentre
  let V : Set State := C.S.fullBoundedValue ⁻¹' ball 0 (min r J.radius)
  have hV : IsOpen V := isOpen_ball.preimage C.S.fullBoundedValue.continuous
  have hV₀ : (0 : State) ∈ V := by
    change C.S.fullBoundedValue 0 ∈ ball 0 (min r J.radius)
    rw [map_zero]
    exact mem_ball_self (lt_min hr J.radius_pos)
  have hVU : V ⊆ C.S.fullBoundedValue ⁻¹' ball 0 J.radius :=
    fun _ hb ↦ ball_subset_ball (min_le_right _ _) hb
  apply stateFDeriv_eq_of_eqOn_nearbyResidual u C J a hV hV₀ hVU
  intro b hb z hz
  have hb' : ‖C.S.fullBoundedValue b‖ < r :=
    (mem_ball_zero_iff.mp hb.1).trans_le (min_le_left _ _)
  have hz' : z ∈ closedStrip := ⟨hz.1.le, hz.2.le⟩
  unfold stripResidual
  rw [hTime (C.S.map b) z hz (hMaps b hb' z hz')]

end CobordismFixedBoundaryNormedJointSection

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection.stateFDeriv_eq_of_eqOn_nearbyResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection.stateFDeriv_eq_of_eqOn_nearbyResidual

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection.stateFDeriv_eq_of_eqOn_openTimeTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection.stateFDeriv_eq_of_eqOn_openTimeTerm
