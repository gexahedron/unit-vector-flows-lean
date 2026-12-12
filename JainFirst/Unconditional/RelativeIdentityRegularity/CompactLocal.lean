module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Bridge
public import JainFirst.NativeInterface.V2.StripSectionChartRelative
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.Sobolev

/-!
# Regularity on the original tube with a local frame bound

The frame estimate is needed only on a neighbourhood of the centre.
Restrict the region and its dense core together. Keep the section, the
weighted space, the full physical maps and the frames unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
  JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
  (T : SpatialStripTube I (M := M) δ planes)

local notation "State" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
/-- Restrict just the region and its dense core, with the supplied section. -/
def compactRestrictedChart (N : Set State) (f : State → Y) :
    StripSectionChart A input output 4 δ where
  planes := planes
  region := N
  core := T.core ∩ N
  map := T.map
  frame := T.frame
  sectionMap := f

/-- The tube of the restricted chart is the original tube. -/
def compactRestrictedRealTube (N : Set State) (f : State → Y) (hSub : N ⊆ T.region) :
    RealTube (compactRestrictedChart A input output T N f) where
  val b z := if hz : z ∈ closedStrip then T.value b ⟨z,hz⟩ else 0
  val_add_smul b v t z := by
    by_cases hz : z ∈ closedStrip
    · simp only [hz,dite_true,map_add,map_smul,_root_.add_apply,_root_.smul_apply]
    · simp only [hz,dite_false,smul_zero,add_zero]
  tube := T.tube
  radius := T.radius
  radius_pos := T.radius_pos
  smooth := T.tube_smooth
  map_eq b hb z hz := by
    simp only [hz,dite_true]
    exact ⟨T.value_ball (hSub hb) _,T.stripMap_eq_tube (hSub hb) hz⟩
  val_eq ξ v hξ hv z hz := by
    simp only [hz,dite_true]
    exact T.value_smooth ξ v hξ hv ⟨z,hz⟩
  core_smooth b hb := T.core_realized hb.1

/-- The vertical differential at zero is the inverse frame in ambient
coordinates, including both boundary lines. -/
theorem compactRestrictedRealTube_vertical
    [FiniteDimensional ℝ E] {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (N : Set State) (f : State → Y) (hSub : N ⊆ T.region)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {z : Point} (hz : z ∈ closedStrip) (e : E) :
    let R := compactRestrictedRealTube A input output T N f hSub
    vertical (R.ambient i) z (R.val 0 z) e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (T.map 0) z) ((T.frame 0 z).symm e) := by
  intro R
  have hv : R.val 0 z = 0 := by
    change (if ha : z ∈ closedStrip then T.value 0 ⟨z,ha⟩ else 0) = 0
    simp only [hz,dite_true,_root_.map_zero,_root_.zero_apply]
  rw [hv,R.vertical_ambient_apply i hi hz (mem_ball_self R.radius_pos) e,
    frame_zero_symm_apply T hz e]
  exact RealTube.mfderiv_congr_point i (stripMap_zero_eq_tube T z).symm _

/-- A restricted region suffices to realize the original state derivative.
The section can also be the literal frozen slice of a joint section. -/
theorem local_spatial_realization
    (lower upper : BraneData I M) (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hδ : 0 < δ) (f : State → Y) (hf : ContDiffOn ℝ ∞ f T.region)
    (hResidual : ∀ b ∈ T.core, (f b : Point → E) =ᵐ[μ]
      fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual A (T.map b) w))
    (hlower : ∀ b ∈ T.core, ∀ s v,
      T.frame b (s,0) v ∈ planes false s ↔ lower.TangentAt (stripMap (T.map b) (s,0)) v)
    (hupper : ∀ b ∈ T.core, ∀ s v,
      T.frame b (s,1) v ∈ planes true s ↔ upper.TangentAt (stripMap (T.map b) (s,1)) v)
    (N : Set State) (hN : IsOpen N) (hSub : N ⊆ T.region)
    (hNorm : ∃ K : ℝ, 0 < K ∧ ∀ b ∈ N, ∀ w ∈ closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ K * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ K * ‖T.frame b w v‖) :
    (compactRestrictedChart A input output T N f).SectionRealized A input output lower upper := by
  obtain ⟨K,hK,hB⟩ := hNorm
  refine ⟨hL₀,hL₁,by norm_num [NativeInterface.AdmissibleExponent],hδ,hN,inter_subset_right,
    ?_,hf.mono hSub,?_,?_,?_,?_,strip_growing_trace_acceptance δ planes hδ.le,?_,K,hK,hB⟩
  · intro b hb
    exact mem_closure_iff_frequently.2
      ((mem_closure_iff_frequently.1 (T.region_subset_closure_core (hSub hb))).and_eventually
        (hN.mem_nhds hb))
  · obtain ⟨value,tube,rad,hRad,hValue,hCore,hSmooth,hMap,hInj⟩ := T.tubularChartRealization
    refine ⟨stripComplexJets,stripComplexJets_ae_eq,
      value,tube,rad,hRad,hValue,(fun b hb ↦ hCore b hb.1),
      hSmooth.mono ?_,(fun b hb ↦ hMap b (hSub hb)),(fun b hb ↦ hInj b (hSub hb))⟩
    rintro q ⟨⟨b,hb,hq⟩,hrest⟩
    exact ⟨⟨b,hSub hb,hq⟩,hrest⟩
  · exact fun b hb ↦ ⟨T.map_smooth_on_core hb.1,hResidual b hb.1⟩
  · exact fun b hb ↦ hlower b hb.1
  · exact fun b hb ↦ hupper b hb.1
  · intro b hb ξ v hξ hjet w hw
    exact T.hasMFDerivAt_map_variation (T.core_subset_region hb.1) ξ v hξ hjet w hw

/-- Apply the original chart-independence theorem to the unchanged real
tube, with only the base region restricted. -/
theorem local_spatial_surjective
    [FiniteDimensional ℝ E] {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hiNorm : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hJs : ∀ t x, ContDiffAt ℝ 1 Jt (t, i x))
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t, i x))
    (lower upper : BraneData I M) (u : Strip A input output)
    (hreg : ActualStripStateRegular lower upper δ u)
    (f : State → Y) (N : Set State) (hSub : N ⊆ T.region) (h0 : (0 : State) ∈ N)
    (hReal : (compactRestrictedChart A input output T N f).SectionRealized A input output lower upper)
    (hMap : T.map 0 = u.map)
    (hFred : (fderiv ℝ f 0).IsFredholm) :
    Surjective (fderiv ℝ f 0) := by
  exact surjective_of_actualStripStateRegular_of_realTube A i hi hiNorm Jt hJt hJs X hX hXs
    lower upper u hreg (compactRestrictedChart A input output T N f) hReal
    ⟨T.zero_mem_core,h0⟩ hMap (compactRestrictedRealTube A input output T N f hSub)
    (fun _ hz e ↦ compactRestrictedRealTube_vertical A input output T N f hSub i hi hz e) hFred

end JainFirst.Unconditional.RelativeIdentityRegularity
