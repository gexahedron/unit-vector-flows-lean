module

public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Tube
import all Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Compactified maps and genuine tubular coordinates on the native strip source

A smooth family of injective fibre charts on a fixed ball, together with the
native continuous value reader, gives full compactified strip maps. The actual
first variation in the fibre frame and the literal tubular realization follow.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Clamp only the transverse coordinate to the actual closed strip. -/
def closedStripValuePoint (z : ℝ × ℝ) : ClosedStripDomain :=
  ⟨(z.1, (chordParameter z.2 : ℝ)), (chordParameter z.2).property⟩

theorem closedStripValuePoint_coe {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    (closedStripValuePoint z).val = z :=
  Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)

local notation "W" => StripW1p δ planes 4
local notation "μ" => (volume.restrict Floer.openStrip)

/-- A smooth fibre chart and the actual unweighted value reader on the completed
source. The tangent equivalence is the inverse of the actual fibre derivative. -/
structure StripValueTube where
  value : W →L[ℝ] C₀(ClosedStripDomain, E)
  value_smooth : ∀ (ξ : ℝ × ℝ → E) (v : W),
    ContDiffOn ℝ ∞ ξ closedStrip →
    (v.val : ℝ × ℝ → E × E × E) =ᵐ[μ] stripJet δ ξ →
    ∀ z : ClosedStripDomain, value v z = ξ z.val
  radius : ℝ
  radius_pos : 0 < radius
  tube : ℝ × E → M
  tube_smooth : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ tube (univ ×ˢ ball 0 radius)
  tube_injective : ∀ t : ℝ, InjOn (fun v : E ↦ tube (t, v)) (ball 0 radius)
  tube_frame : ∀ (t : ℝ) (q : E), q ∈ ball 0 radius → TangentSpace I (tube (t, q)) ≃L[ℝ] E
  tube_frame_symm : ∀ (t : ℝ) (q : E) (hq : q ∈ ball 0 radius) (v : E),
    (tube_frame t q hq).symm v = mfderiv 𝓘(ℝ, E) I (fun a ↦ tube (t, a)) q v

variable {I δ planes}

namespace StripValueTube

variable (T : StripValueTube I (M := M) δ planes)

/-- The region where every completed point value lies strictly inside the chart ball. -/
def region : Set W := {b | ‖T.value b‖ < T.radius}

omit [IsManifold I ∞ M] in
theorem region_isOpen : IsOpen T.region :=
  isOpen_lt T.value.continuous.norm continuous_const

omit [IsManifold I ∞ M] in
theorem zero_mem_region : (0 : W) ∈ T.region := by
  change ‖T.value 0‖ < T.radius
  simpa only [map_zero, norm_zero] using T.radius_pos

/-- The smooth represented vectors in the full-state open region. -/
def core : Set W := T.region ∩ range (representedInclusion δ planes)

omit [IsManifold I ∞ M] in
theorem core_subset_region : T.core ⊆ T.region := inter_subset_left

omit [IsManifold I ∞ M] in
theorem region_subset_closure_core : T.region ⊆ closure T.core := by
  intro b hb
  exact T.region_isOpen.inter_closure ⟨hb, denseRange_representedInclusion δ planes b⟩

omit [IsManifold I ∞ M] in
theorem zero_mem_core : (0 : W) ∈ T.core :=
  ⟨T.zero_mem_region, ⟨0, map_zero _⟩⟩

omit [IsManifold I ∞ M] in
theorem core_realized {b : W} (hb : b ∈ T.core) :
    ∃ ξ : ℝ × ℝ → E, ContDiffOn ℝ ∞ ξ closedStrip ∧
      (b.val : ℝ × ℝ → E × E × E) =ᵐ[μ] stripJet δ ξ := by
  obtain ⟨a, rfl⟩ := hb.2
  exact ⟨a.val.1, a.property.1, a.property.2⟩

private def compactValues (b : W) : C(ChordInterval × ChordInterval, E) := by
  classical
  exact if b ∈ T.region then (exists_stripValueCompactification (T.value b)).choose else 0

omit [IsManifold I ∞ M] in
private theorem compactValues_ball (b : W) (z : ChordInterval × ChordInterval) :
    T.compactValues b z ∈ ball (0 : E) T.radius := by
  by_cases hb : b ∈ T.region
  · rw [mem_ball, dist_zero_right, compactValues, ite_eq_left hb]
    exact ((exists_stripValueCompactification (T.value b)).choose_spec.2.2.2 z).trans_lt hb
  · rw [mem_ball, dist_zero_right, compactValues, ite_eq_right hb]
    simpa only [ContinuousMap.zero_apply, norm_zero] using T.radius_pos

omit [IsManifold I ∞ M] in
private theorem compactValues_pullback (b : W) (hb : b ∈ T.region) (w : ℝ × ℝ) :
    T.compactValues b (stripParameter w.1, chordParameter w.2) =
      T.value b (closedStripValuePoint w) := by
  rw [compactValues, ite_eq_left hb]
  exact (exists_stripValueCompactification (T.value b)).choose_spec.1 _ _

omit [IsManifold I ∞ M] in
private theorem tube_continuousOn :
    ContinuousOn T.tube ((univ : Set ℝ) ×ˢ ball 0 T.radius) :=
  T.tube_smooth.continuousOn

/-- The actual continuous map on the native compactified square. -/
def map (b : W) : C(ChordInterval × ChordInterval, M) where
  toFun z := T.tube ((z.2 : ℝ), T.compactValues b z)
  continuous_toFun := T.tube_continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk (T.compactValues b).continuous)
    (fun z ↦ ⟨mem_univ _, T.compactValues_ball b z⟩)

omit [IsManifold I ∞ M] in
theorem stripMap_eq_tube {b : W} (hb : b ∈ T.region) {w : ℝ × ℝ}
    (hw : w ∈ closedStrip) :
    stripMap (T.map b) w = T.tube (w.2, T.value b ⟨w, hw⟩) := by
  change T.tube ((chordParameter w.2 : ℝ),
    T.compactValues b (stripParameter w.1, chordParameter w.2)) = _
  have hcoord : closedStripValuePoint w = ⟨w, hw⟩ :=
    Subtype.ext (closedStripValuePoint_coe hw)
  have htime : (chordParameter w.2 : ℝ) = w.2 :=
    congrArg Subtype.val (projIcc_of_mem _ hw)
  rw [T.compactValues_pullback b hb, hcoord, htime]

omit [IsManifold I ∞ M] in
theorem map_at_start (b : W) (t : ChordInterval) :
    T.map b (chordStart, t) = T.tube ((t : ℝ), 0) := by
  change T.tube ((t : ℝ), T.compactValues b (chordStart, t)) = _
  by_cases hb : b ∈ T.region
  · rw [compactValues, ite_eq_left hb, (exists_stripValueCompactification _).choose_spec.2.1 t]
  · rw [compactValues, ite_eq_right hb, ContinuousMap.zero_apply]

omit [IsManifold I ∞ M] in
theorem map_at_finish (b : W) (t : ChordInterval) :
    T.map b (chordFinish, t) = T.tube ((t : ℝ), 0) := by
  change T.tube ((t : ℝ), T.compactValues b (chordFinish, t)) = _
  by_cases hb : b ∈ T.region
  · rw [compactValues, ite_eq_left hb, (exists_stripValueCompactification _).choose_spec.2.2.1 t]
  · rw [compactValues, ite_eq_right hb, ContinuousMap.zero_apply]

omit [IsManifold I ∞ M] in
/-- The zero coordinate is the central path of the tube on the whole compactified square. -/
theorem map_zero_eq_tube (z : ChordInterval × ChordInterval) :
    T.map 0 z = T.tube ((z.2 : ℝ), 0) := by
  change T.tube ((z.2 : ℝ), T.compactValues 0 z) = _
  have hv := (exists_stripValueCompactification (T.value 0)).choose_spec.2.2.2 z
  have hbound : ‖T.compactValues 0 z‖ ≤ ‖T.value 0‖ := by
    rw [compactValues, ite_eq_left T.zero_mem_region]
    exact hv
  rw [map_zero, norm_zero] at hbound
  rw [norm_le_zero_iff.mp hbound]

/-- The actual tangent frame at the map value, taken from the fibre chart. -/
def frame (b : W) (w : ℝ × ℝ) : TangentSpace I (stripMap (T.map b) w) ≃L[ℝ] E :=
  T.tube_frame (chordParameter w.2) (T.compactValues b (stripParameter w.1, chordParameter w.2))
    (T.compactValues_ball b _)

omit [IsManifold I ∞ M] in
theorem value_ball {b : W} (hb : b ∈ T.region) (z : ClosedStripDomain) :
    T.value b z ∈ ball (0 : E) T.radius := by
  rw [mem_ball, dist_zero_right]
  exact (show ‖(T.value b).toBCF z‖ ≤ ‖T.value b‖ by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (T.value b).toBCF.norm_coe_le_norm z).trans_lt hb

omit [IsManifold I ∞ M] in
theorem frame_eq_tubeFrame {b : W} (hb : b ∈ T.region) {w : ℝ × ℝ} (hw : w ∈ closedStrip) :
    (T.frame b w : E ≃L[ℝ] E) = T.tube_frame w.2 (T.value b ⟨w, hw⟩) (T.value_ball hb _) := by
  change (T.tube_frame (chordParameter w.2)
    (T.compactValues b (stripParameter w.1, chordParameter w.2)) _ : E ≃L[ℝ] E) = _
  have htime : (chordParameter w.2 : ℝ) = w.2 :=
    congrArg Subtype.val (projIcc_of_mem _ hw)
  have hpoint : closedStripValuePoint w = ⟨w, hw⟩ :=
    Subtype.ext (closedStripValuePoint_coe hw)
  have hval := (T.compactValues_pullback b hb w).trans (congrArg (T.value b) hpoint)
  let F (t : ℝ) (q : E) : E ≃L[ℝ] E := by
    classical
    exact if h : q ∈ ball 0 T.radius then T.tube_frame t q h else ContinuousLinearEquiv.refl ℝ E
  have hF (t : ℝ) (q : E) (hq : q ∈ ball 0 T.radius) :
      F t q = T.tube_frame t q hq := by simp only [F, dite_eq_left hq]
  rw [← hF _ _ (T.compactValues_ball b _), ← hF _ _ (T.value_ball hb _), htime, hval]

omit [IsManifold I ∞ M] in
theorem map_smooth_on_core {b : W} (hb : b ∈ T.core) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (T.map b)) closedStrip := by
  obtain ⟨ξ, hξ, hj⟩ := T.core_realized hb
  refine ((T.tube_smooth.comp ((contDiff_snd.contDiffOn.prodMk hξ).contMDiffOn)
    (fun w hw ↦ ⟨mem_univ _, ?_⟩)).congr (fun w hw ↦ ?_))
  · change ξ w ∈ ball 0 T.radius
    exact T.value_smooth ξ b hξ hj ⟨w, hw⟩ ▸ T.value_ball hb.1 _
  · exact (T.stripMap_eq_tube hb.1 hw).trans
      (congrArg (fun a ↦ T.tube (w.2, a)) (T.value_smooth ξ b hξ hj ⟨w, hw⟩))

omit [IsManifold I ∞ M] in
/-- The literal native first variation along every smooth represented direction. -/
theorem hasMFDerivAt_map_variation {b : W} (hb : b ∈ T.region)
    (ξ : ℝ × ℝ → E) (v : W) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (v.val : ℝ × ℝ → E × E × E) =ᵐ[μ] stripJet δ ξ)
    (w : ℝ × ℝ) (hw : w ∈ closedStrip) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ stripMap (T.map (b + t • v)) w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((T.frame b w).symm (ξ w))) := by
  let x := T.value b ⟨w, hw⟩
  let η : ℝ → E := fun t ↦ x + t • ξ w
  let f : E → M := fun q ↦ T.tube (w.2, q)
  have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ w)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (ξ w)).const_add x
  have hη₀ : η 0 = x := by simp [η]
  have hxs : x ∈ ball 0 T.radius := T.value_ball hb _
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x := by
    have hs : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 T.radius) :=
      T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ ha ↦ ⟨mem_univ _, ha⟩)
    exact ((hs x hxs).contMDiffAt (isOpen_ball.mem_nhds hxs)).mdifferentiableAt (by simp)
  have he : (fun t : ℝ ↦ stripMap (T.map (b + t • v)) w) =ᶠ[𝓝 0] (f ∘ η) := by
    have hc : Continuous (fun t : ℝ ↦ b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hv : ∀ᶠ t : ℝ in 𝓝 0, b + t • v ∈ T.region :=
      hc.continuousAt.preimage_mem_nhds
        (T.region_isOpen.mem_nhds (show b + (0 : ℝ) • v ∈ T.region by simpa using hb))
    filter_upwards [hv] with t ht
    rw [T.stripMap_eq_tube ht hw]
    change T.tube (w.2, T.value (b + t • v) ⟨w, hw⟩) = T.tube (w.2, x + t • ξ w)
    rw [map_add, map_smul]
    change T.tube (w.2, T.value b ⟨w, hw⟩ + t • T.value v ⟨w, hw⟩) = _
    rw [T.value_smooth ξ v hξ hjet]
  have hD := (show MDifferentiableAt 𝓘(ℝ, E) I f (η 0) from hη₀ ▸ hf).hasMFDerivAt.comp
    0 hη.hasMFDerivAt
  have hv := hD.congr_of_eventuallyEq he
  convert hv using 1
  apply ContinuousLinearMap.ext
  intro r
  change r • (T.frame b w).symm (ξ w) =
    mfderiv 𝓘(ℝ, E) I f (η 0) (r • ξ w)
  have hsymm : ((T.frame b w).symm (ξ w) : E) = mfderiv 𝓘(ℝ, E) I f x (ξ w) := by
    have hf' := T.frame_eq_tubeFrame hb hw
    have hF := T.tube_frame_symm w.2 x hxs (ξ w)
    exact (congrArg (fun a : E ≃L[ℝ] E ↦ a.symm (ξ w)) hf').trans hF
  rw [map_smul]
  exact congrArg (r • ·) (hsymm.trans
    (congrArg (fun q ↦ (mfderiv 𝓘(ℝ, E) I f q (ξ w) : E)) hη₀.symm))

/-- The value reader as a bounded continuous function, used by stationary
coefficient superposition on the whole closed strip. -/
@[expose] def boundedValue : W →L[ℝ] (ClosedStripDomain →ᵇ E) :=
  ({ toFun := fun b ↦ (T.value b).toBCF
     map_add' := fun _ _ ↦ by rw [map_add]; rfl
     map_smul' := fun _ _ ↦ by rw [map_smul]; rfl } :
    W →ₗ[ℝ] (ClosedStripDomain →ᵇ E)).mkContinuous ‖T.value‖
      (fun b ↦ (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm).trans_le (T.value.le_opNorm b))

omit [IsManifold I ∞ M] in
theorem boundedValue_apply (b : W) (z : ClosedStripDomain) :
    T.boundedValue b z = T.value b z := rfl

omit [IsManifold I ∞ M] in
theorem region_eq_boundedValue_preimage :
    T.region = T.boundedValue ⁻¹' ball 0 T.radius := by
  ext b
  change ‖T.value b‖ < T.radius ↔ T.boundedValue b ∈ ball 0 T.radius
  rw [mem_ball, dist_zero_right]
  exact (congrArg (· < T.radius) ZeroAtInftyContinuousMap.norm_toBCF_eq_norm).symm.to_iff

private abbrev ComplexStripDomain := {z : ℂ // (z.re, z.im) ∈ closedStrip}

private def complexToRealPoint (z : ComplexStripDomain) : ClosedStripDomain :=
  ⟨(z.val.re, z.val.im), z.property⟩

private theorem continuous_complexToRealPoint : Continuous complexToRealPoint :=
  ((Complex.continuous_re.prodMk Complex.continuous_im).comp continuous_subtype_val).subtype_mk _

private def complexValue : W →L[ℝ] C(ComplexStripDomain, E) where
  toFun b := ⟨fun z ↦ T.value b (complexToRealPoint z),
    (map_continuous (T.value b)).comp continuous_complexToRealPoint⟩
  map_add' b c := by
    apply ContinuousMap.ext
    intro z
    change T.value (b + c) _ = T.value b _ + T.value c _
    rw [map_add]
    rfl
  map_smul' a b := by
    apply ContinuousMap.ext
    intro z
    change T.value (a • b) _ = a • T.value b _
    rw [map_smul]
    rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun q : W × ComplexStripDomain ↦
      T.boundedValue q.1 (complexToRealPoint q.2))
    exact continuous_eval.comp ((T.boundedValue.continuous.comp continuous_fst).prodMk
      (continuous_complexToRealPoint.comp continuous_snd)))

omit [IsManifold I ∞ M] in
/-- The exact tubular realization at the complex cylinder and restricted
Lebesgue measure used by the V2 section chart. -/
theorem tubularChartRealization :
    TubularChartRealization (I := I) {z : ℂ | (z.re, z.im) ∈ closedStrip}
      complexStripMeasure 4
      (fun ξ z ↦ stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re, z.im))
      (ContinuousLinearMap.id ℝ _) stripComplexJets (fun _ ↦ (0 : Fin 0 → ℝ))
      T.region T.core (fun b z ↦ stripMap (T.map b) (z.re, z.im)) := by
  let tube : (Fin 0 → ℝ) × ℂ × E → M := fun q ↦ T.tube (q.2.1.im, q.2.2)
  refine ⟨T.complexValue, tube, T.radius, T.radius_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ v hξ hj z
    let ξr := fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)
    have hξr : ContDiffOn ℝ ∞ ξr closedStrip := by
      have hmaps : MapsTo Complex.equivRealProdCLM.symm closedStrip
          {z : ℂ | (z.re, z.im) ∈ closedStrip} := by
        intro w hw
        change Complex.measurableEquivRealProd (Complex.measurableEquivRealProd.symm w) ∈ closedStrip
        rwa [Complex.measurableEquivRealProd.apply_symm_apply]
      have hcomp := hξ.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contDiffOn hmaps
      convert hcomp using 1
      funext w
      exact congrArg ξ (complexRealProd_symm_apply w).symm
    have hr := T.value_smooth ξr v hξr ((stripComplexJets_raw_iff v ξ).1 hj) (complexToRealPoint z)
    change T.value v (complexToRealPoint z) = ξ z.val
    rw [hr]
    exact congrArg ξ ((complexRealProd_symm_apply (z.val.re, z.val.im)).symm.trans
      (Complex.measurableEquivRealProd.symm_apply_apply z.val))
  · intro b hb
    obtain ⟨ξ, hξ, hj⟩ := T.core_realized hb
    let ξc := ξ ∘ Complex.equivRealProdCLM
    have hξc : ContDiffOn ℝ ∞ ξc {z : ℂ | (z.re, z.im) ∈ closedStrip} :=
      hξ.comp Complex.equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
    refine ⟨ξc, hξc, (stripComplexJets_raw_iff b ξc).2 ?_⟩
    have he : (fun w : ℝ × ℝ ↦ ξc (w.1 + w.2 * Complex.I)) = ξ := by
      funext w
      rw [← complexRealProd_symm_apply w]
      exact congrArg ξ (Complex.measurableEquivRealProd.apply_symm_apply w)
    simpa only [he] using hj
  · have hs : ContDiff ℝ ∞ (fun q : (Fin 0 → ℝ) × ℂ × E ↦ (q.2.1.im, q.2.2)) :=
      (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact T.tube_smooth.comp hs.contDiffOn.contMDiffOn (fun q hq ↦
      ⟨mem_univ _, mem_ball_zero_iff.mpr hq.2.2⟩)
  · intro b hb z
    have hball := T.value_ball hb (complexToRealPoint z)
    refine ⟨mem_ball_zero_iff.mp hball, ?_⟩
    exact T.stripMap_eq_tube hb z.property
  · intro b _ z _
    exact T.tube_injective z.im

end StripValueTube

end JainFirst.NativeInterface.V2
