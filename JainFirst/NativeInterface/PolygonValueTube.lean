module

public import JainFirst.NativeInterface.PolygonSmoothCore
public import JainFirst.NativeInterface.V2.Analysis

/-! A geometric target tube with the actual completed polygon value
readout has the native dense smooth core and exact first variations. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface

open V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (d : Domain n) (S : SobolevData) (F : Fin (n + 1) → ℂ → Submodule ℝ E)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "W" => PolygonW1p S d F p

/-- A geometric tube equipped with its exact completed polygon value readout. -/
structure PolygonValueTube where
  radius : ℝ
  radius_pos : 0 < radius
  read : W →L[ℝ] (↥d.surface →ᵇ E)
  read_realizes : ∀ (ξ : ℂ → E) (v : W), ContDiffOn ℝ ∞ ξ d.surface →
    (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ →
    ∀ w : d.surface, read v w = ξ w.val
  tube : ℂ × E → M
  tube_smooth : ContMDiffOn 𝓘(ℝ, ℂ × E) I ∞ tube (d.surface ×ˢ univ)
  tube_fibre_smooth : ∀ w : ℂ, ContMDiff 𝓘(ℝ, E) I ∞ (fun v ↦ tube (w, v))
  tube_injective : ∀ w ∈ d.surface, InjOn (fun v ↦ tube (w, v)) (ball 0 radius)
  vertical : ∀ w v, v ∈ ball (0 : E) radius → E ≃L[ℝ] TangentSpace I (tube (w, v))
  vertical_eq : ∀ w v (hv : v ∈ ball 0 radius), (vertical w v hv).toContinuousLinearMap =
    mfderiv 𝓘(ℝ, E) I (fun a ↦ tube (w, a)) v

namespace PolygonValueTube

variable {d S F p} (T : PolygonValueTube (I := I) (M := M) d S F p)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Value-only map radius with the open actual domain-parameter region. -/
def region (U : Set P) : Set (W × P) :=
  (fun b : W × P ↦ ‖T.read b.1‖) ⁻¹' Iio T.radius ∩ Prod.snd ⁻¹' U

omit [IsManifold I ∞ M] [NormedSpace ℝ P] in
theorem isOpen_region {U : Set P} (hU : IsOpen U) : IsOpen (T.region U) :=
  (isOpen_Iio.preimage (T.read.continuous.comp continuous_fst).norm).inter
    (hU.preimage continuous_snd)

/-- Dense smooth arbitrary representatives in the actual native state coordinates. -/
def core (U : Set P) : Set (W × P) :=
  T.region U ∩ (range (polygonRepresentedInclusion S d F p) ×ˢ univ)

omit [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem core_subset (U : Set P) : T.core U ⊆ T.region U := inter_subset_left

omit [IsManifold I ∞ M] [NormedSpace ℝ P] in
theorem region_subset_closure_core {U : Set P} (hU : IsOpen U) :
    T.region U ⊆ closure (T.core U) := by
  have hd := denseRange_polygonRepresentedInclusion S d F p
  intro b hb
  apply (T.isOpen_region hU).inter_closure
  refine ⟨hb, ?_⟩
  rw [closure_prod_eq, closure_univ]
  exact ⟨hd b.1, mem_univ _⟩

omit [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem core_has_rawJet {U : Set P} {b : W × P} (hb : b ∈ T.core U) :
    ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d.surface ∧
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ := by
  obtain ⟨a, ha⟩ := hb.2.1
  change a.val.2 = b.1 at ha
  exact ⟨a.val.1, a.property.1, ha ▸ a.property.2⟩

/-- The unweighted displacement on the actual surface, extended by zero
only for the original ambient function type. -/
def valueAt (v : W) (w : ℂ) : E := by
  classical
  exact if hw : w ∈ d.surface then T.read v ⟨w, hw⟩ else 0

omit [IsManifold I ∞ M] in
theorem valueAt_eq {w : ℂ} (hw : w ∈ d.surface) (v : W) :
    T.valueAt v w = T.read v ⟨w, hw⟩ := dite_eq_left hw

omit [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem valueAt_ball {U : Set P} {b : W × P} (hb : b ∈ T.region U)
    {w : ℂ} (hw : w ∈ d.surface) : T.valueAt b.1 w ∈ ball (0 : E) T.radius := by
  rw [T.valueAt_eq hw, mem_ball, dist_zero_right]
  exact ((T.read b.1).norm_coe_le_norm ⟨w, hw⟩).trans_lt hb.1

/-- Actual off-shell map on the original source. -/
def map (v : W) (w : ℂ) : M :=
  T.tube (w, T.valueAt v w)

omit [IsManifold I ∞ M] in
theorem contMDiffOn_map_of_smooth_value (v : W) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hreal : (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map v) d.surface := by
  have h := T.tube_smooth.comp (contDiffOn_id.prodMk hξ).contMDiffOn
    (fun _ hw ↦ ⟨hw, mem_univ _⟩)
  refine h.congr fun w hw ↦ ?_
  rw [map, T.valueAt_eq hw, T.read_realizes ξ v hξ hreal ⟨w, hw⟩]
  rfl

/-- Inverse true vertical derivative on the chart, with a total ambient
value only for the frame's function type. -/
def frame (v : W) (w : ℂ) : TangentSpace I (T.map v w) ≃L[ℝ] E := by
  classical
  exact if hv : T.valueAt v w ∈ ball (0 : E) T.radius then (T.vertical w _ hv).symm
    else tangentSpaceCastModel I (T.map v w)

omit [IsManifold I ∞ M] in
theorem frame_eq {v : W} {w : ℂ} (hv : T.valueAt v w ∈ ball (0 : E) T.radius) :
    T.frame v w = (T.vertical w _ hv).symm := dite_eq_left hv

/-- Forget the value bound into the native compact-open topology. -/
def continuousRead : W →L[ℝ] C(d.surface, E) where
  toLinearMap := (BoundedContinuousFunction.toContinuousMapLinearMap ↥d.surface E ℝ).comp
    T.read.toLinearMap
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp ((T.read.continuous.comp continuous_fst).prodMk
      continuous_snd))

omit [IsManifold I ∞ M] in
/-- The original completed coordinates exhibit the native tubular realization. -/
theorem tubularChartRealization (U : Set P) :
    TubularChartRealization (I := I) d.surface S.measure p (weightedJet S d)
      (ContinuousLinearMap.fst ℝ (↥W) P) (W).subtypeL Prod.snd
      (T.region U) (T.core U) (fun b ↦ T.map b.1) := by
  refine ⟨T.continuousRead, fun q : P × ℂ × E ↦ T.tube q.2, T.radius, T.radius_pos,
    T.read_realizes, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact T.core_has_rawJet hb
  · exact T.tube_smooth.comp contDiffOn_snd.contMDiffOn (fun _ h ↦ ⟨h.2.1, mem_univ _⟩)
  · intro b hb w
    have h := T.valueAt_ball hb w.property
    rw [mem_ball, dist_zero_right, T.valueAt_eq w.property] at h
    refine ⟨h, ?_⟩
    change T.tube (w.val, T.valueAt b.1 w.val) = T.tube (w.val, T.read b.1 w)
    rw [T.valueAt_eq w.property]
  · intro b _ w hw
    exact T.tube_injective w hw

omit [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The actual first map variation in chart direction is read by the
inverse vertical frame at the same off-shell graph point. -/
theorem hasMFDerivAt_map_direction {U : Set P} {b : W × P} (hb : b ∈ T.region U)
    (v : W) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hreal : (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ)
    {w : ℂ} (hw : w ∈ d.surface) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ T.map (b.1 + t • v) w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((T.frame b.1 w).symm (ξ w))) := by
  let q := T.valueAt b.1 w
  let k (t : ℝ) : E := q + t • ξ w
  have hk : HasFDerivAt k ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ w)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (ξ w)).const_add q
  have hk₀ : k 0 = q := by simp [k]
  have hv : q ∈ ball (0 : E) T.radius := T.valueAt_ball hb hw
  have hf := (T.tube_fibre_smooth w).mdifferentiableAt (by simp) (x := k 0)
  have h := hf.hasMFDerivAt.comp 0 hk.hasMFDerivAt
  have he : (fun t : ℝ ↦ T.map (b.1 + t • v) w) =
      (fun a ↦ T.tube (w, a)) ∘ k := by
    funext t
    have hξw : T.read v ⟨w, hw⟩ = ξ w := T.read_realizes ξ v hξ hreal ⟨w, hw⟩
    simp only [map, valueAt_eq T hw, Function.comp_apply, k, q, T.read.map_add, T.read.map_smul,
      add_apply, smul_apply, hξw]
  rw [he]
  convert h using 1
  rw [hk₀, T.frame_eq hv, ContinuousLinearEquiv.symm_symm, ← T.vertical_eq w q hv]
  ext
  change (1 : ℝ) • T.vertical w q hv (ξ w) = T.vertical w q hv ((1 : ℝ) • ξ w)
  simp only [one_smul]

end PolygonValueTube
end JainFirst.NativeInterface
