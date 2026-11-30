module

public import JainFirst.Floer.V4.PairExistence.StripTubeValueReader
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Tube

/-!
# Spatial tubular coordinates on the literal native strip source

The compactified value reader is the same native map reader as for a
time-only tube. The fibre chart and its derivative depend on both
coordinates of the closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)

local notation "W" => StripW1p δ planes 4
local notation "μ" => (volume.restrict Floer.openStrip)

/-- A spatial chart with an actual continuous compactification and its
native tangent derivative. -/
structure SpatialStripTube where
  value : W →L[ℝ] C₀(ClosedStripDomain, E)
  value_smooth : ∀ (ξ : Point → E) (v : W), ContDiffOn ℝ ∞ ξ closedStrip →
    (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ →
    ∀ z : ClosedStripDomain, value v z = ξ z.val
  radius : ℝ
  radius_pos : 0 < radius
  tube : Point × E → M
  compactTube : Square × E → M
  compactTube_continuous : ContinuousOn compactTube (univ ×ˢ ball 0 radius)
  compactTube_pullback : ∀ w v,
    compactTube ((stripParameter w.1, chordParameter w.2), v) = tube (w, v)
  tube_smooth : ContMDiffOn 𝓘(ℝ, Point × E) I ∞ tube (closedStrip ×ˢ ball 0 radius)
  tube_injective : ∀ w, InjOn (fun v : E ↦ tube (w, v)) (ball 0 radius)
  tube_frame : ∀ w v, v ∈ ball 0 radius → TangentSpace I (tube (w, v)) ≃L[ℝ] E
  tube_frame_symm : ∀ w v (hv : v ∈ ball 0 radius) a,
    (tube_frame w v hv).symm a = mfderiv 𝓘(ℝ, E) I (fun b ↦ tube (w, b)) v a

variable {I δ planes}

namespace SpatialStripTube

variable (T : SpatialStripTube I (M := M) δ planes)

/-- Reuse the native compactified value construction on the identity chart. -/
def valueTube : StripValueTube 𝓘(ℝ, E) (M := E) δ planes where
  value := T.value
  value_smooth := T.value_smooth
  radius := T.radius
  radius_pos := T.radius_pos
  tube := Prod.snd
  tube_smooth := contDiff_snd.contDiffOn.contMDiffOn
  tube_injective := fun _ _ _ _ _ h ↦ h
  tube_frame := fun _ _ _ ↦ ContinuousLinearEquiv.refl ℝ E
  tube_frame_symm := fun _ _ _ a ↦ by
    change a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id _ a
    rw [mfderiv_id]
    rfl

def region : Set W := T.valueTube.region

def core : Set W := T.valueTube.core

omit [IsManifold I ∞ M] in
theorem region_isOpen : IsOpen T.region := T.valueTube.region_isOpen

omit [IsManifold I ∞ M] in
theorem zero_mem_core : (0 : W) ∈ T.core := T.valueTube.zero_mem_core

omit [IsManifold I ∞ M] in
theorem zero_mem_region : (0 : W) ∈ T.region := T.valueTube.zero_mem_region

omit [IsManifold I ∞ M] in
theorem core_subset_region : T.core ⊆ T.region := T.valueTube.core_subset_region

omit [IsManifold I ∞ M] in
theorem region_subset_closure_core : T.region ⊆ closure T.core :=
  T.valueTube.region_subset_closure_core

omit [IsManifold I ∞ M] in
theorem core_realized {b : W} (hb : b ∈ T.core) :
    ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip ∧
      (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ :=
  T.valueTube.core_realized hb

omit [IsManifold I ∞ M] in
theorem value_ball {b : W} (hb : b ∈ T.region) (z : ClosedStripDomain) :
    T.value b z ∈ ball (0 : E) T.radius := T.valueTube.value_ball hb z

/-- The maintained compactified coordinate reader, in the identity target chart. -/
def compactValues (b : W) : C(Square, E) := T.valueTube.map b

omit [IsManifold I ∞ M] in
theorem compactValues_ball (b : W) (z : Square) :
    T.compactValues b z ∈ ball (0 : E) T.radius :=
  T.valueTube.compactValues_ball b z

omit [IsManifold I ∞ M] in
theorem compactValues_pullback (b : W) (hb : b ∈ T.region) (w : Point) :
    T.compactValues b (stripParameter w.1, chordParameter w.2) =
      T.value b (closedStripValuePoint w) :=
  T.valueTube.compactValues_pullback b hb w

/-- The actual compactified map of every point of the completed coordinate region. -/
def map (b : W) : C(Square, M) :=
  ⟨fun z ↦ T.compactTube (z, T.compactValues b z),
    T.compactTube_continuous.comp_continuous
      (continuous_id.prodMk (T.compactValues b).continuous)
      (fun z ↦ ⟨mem_univ _, T.compactValues_ball b z⟩)⟩

omit [IsManifold I ∞ M] in
theorem stripMap_eq_tube {b : W} (hb : b ∈ T.region) {w : Point} (hw : w ∈ closedStrip) :
    stripMap (T.map b) w = T.tube (w, T.value b ⟨w, hw⟩) := by
  change T.compactTube ((stripParameter w.1, chordParameter w.2),
    T.compactValues b (stripParameter w.1, chordParameter w.2)) = _
  rw [T.compactTube_pullback, T.compactValues_pullback b hb,
    show closedStripValuePoint w = ⟨w, hw⟩ from Subtype.ext (closedStripValuePoint_coe hw)]

omit [IsManifold I ∞ M] in
theorem map_zero (z : Square) : T.map 0 z = T.compactTube (z, 0) := by
  change T.compactTube (z, T.compactValues 0 z) = _
  have h := T.valueTube.map_zero_eq_tube z
  change T.compactValues 0 z = 0 at h
  rw [h]

omit [IsManifold I ∞ M] in
theorem map_at_start (b : W) (t : ChordInterval) :
    T.map b (chordStart, t) = T.compactTube ((chordStart, t), 0) := by
  change T.compactTube ((chordStart, t), T.compactValues b (chordStart, t)) = _
  have h := T.valueTube.map_at_start b t
  change T.compactValues b (chordStart, t) = 0 at h
  rw [h]

omit [IsManifold I ∞ M] in
theorem map_at_finish (b : W) (t : ChordInterval) :
    T.map b (chordFinish, t) = T.compactTube ((chordFinish, t), 0) := by
  change T.compactTube ((chordFinish, t), T.compactValues b (chordFinish, t)) = _
  have h := T.valueTube.map_at_finish b t
  change T.compactValues b (chordFinish, t) = 0 at h
  rw [h]

/-- The exact fibre derivative frame, transported to the value of the actual map. -/
def frame (b : W) (w : Point) : TangentSpace I (stripMap (T.map b) w) ≃L[ℝ] E :=
  (tangentSpaceCast I _ _).trans (T.tube_frame w
    (T.compactValues b (stripParameter w.1, chordParameter w.2))
    (T.compactValues_ball b _))

omit [IsManifold I ∞ M] in
theorem frame_eq_tubeFrame {b : W} (hb : b ∈ T.region) {w : Point} (hw : w ∈ closedStrip) :
    (T.frame b w : E ≃L[ℝ] E) = T.tube_frame w (T.value b ⟨w, hw⟩) (T.value_ball hb _) := by
  classical
  change (ContinuousLinearEquiv.refl ℝ E).trans
    (T.tube_frame w (T.compactValues b (stripParameter w.1, chordParameter w.2)) _) = _
  have hrefl (e : E ≃L[ℝ] E) : (ContinuousLinearEquiv.refl ℝ E).trans e = e := by
    ext v
    rfl
  rw [hrefl]
  have he := (T.compactValues_pullback b hb w).trans (congrArg (T.value b)
    (show closedStripValuePoint w = ⟨w, hw⟩ from Subtype.ext (closedStripValuePoint_coe hw)))
  let F (q : E) : E ≃L[ℝ] E :=
    if h : q ∈ ball 0 T.radius then T.tube_frame w q h else ContinuousLinearEquiv.refl ℝ E
  have hF (q : E) (hq : q ∈ ball 0 T.radius) : F q = T.tube_frame w q hq := by
    simp only [F, dite_eq_left hq]
  rw [← hF _ (T.compactValues_ball b _), ← hF _ (T.value_ball hb _), he]

omit [IsManifold I ∞ M] in
theorem map_smooth_on_core {b : W} (hb : b ∈ T.core) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (T.map b)) closedStrip := by
  obtain ⟨ξ, hξ, hj⟩ := T.core_realized hb
  refine (T.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hξ).contMDiffOn)
    (fun w hw ↦ ⟨hw, ?_⟩)).congr (fun w hw ↦ ?_)
  · change ξ w ∈ ball 0 T.radius
    exact T.value_smooth ξ b hξ hj ⟨w, hw⟩ ▸ T.value_ball (T.core_subset_region hb) _
  · exact (T.stripMap_eq_tube (T.core_subset_region hb) hw).trans
      (congrArg (fun a ↦ T.tube (w, a)) (T.value_smooth ξ b hξ hj ⟨w, hw⟩))

omit [IsManifold I ∞ M] in
theorem hasMFDerivAt_map_variation {b : W} (hb : b ∈ T.region)
    (ξ : Point → E) (v : W) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    (w : Point) (hw : w ∈ closedStrip) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ stripMap (T.map (b + t • v)) w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((T.frame b w).symm (ξ w))) := by
  let x := T.value b ⟨w, hw⟩
  let η : ℝ → E := fun t ↦ x + t • ξ w
  let f : E → M := fun q ↦ T.tube (w, q)
  have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ w)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (ξ w)).const_add x
  have hη₀ : η 0 = x := by simp [η]
  have hxs : x ∈ ball 0 T.radius := T.value_ball hb _
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x := by
    have hs : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 T.radius) :=
      T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ hv ↦ ⟨hw, hv⟩)
    exact ((hs x hxs).contMDiffAt (isOpen_ball.mem_nhds hxs)).mdifferentiableAt (by simp)
  have he : (fun t : ℝ ↦ stripMap (T.map (b + t • v)) w) =ᶠ[𝓝 0] (f ∘ η) := by
    have hc : Continuous (fun t : ℝ ↦ b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hv : ∀ᶠ t : ℝ in 𝓝 0, b + t • v ∈ T.region :=
      hc.continuousAt.preimage_mem_nhds
        (T.region_isOpen.mem_nhds (show b + (0 : ℝ) • v ∈ T.region by simpa using hb))
    filter_upwards [hv] with t ht
    rw [T.stripMap_eq_tube ht hw]
    change T.tube (w, T.value (b + t • v) ⟨w, hw⟩) = T.tube (w, x + t • ξ w)
    rw [map_add, map_smul]
    change T.tube (w, T.value b ⟨w, hw⟩ + t • T.value v ⟨w, hw⟩) = _
    rw [T.value_smooth ξ v hξ hjet]
  have hD := (show MDifferentiableAt 𝓘(ℝ, E) I f (η 0) from hη₀ ▸ hf).hasMFDerivAt.comp
    0 hη.hasMFDerivAt
  have hv := hD.congr_of_eventuallyEq he
  convert hv using 1
  apply ContinuousLinearMap.ext
  intro r
  change r • (T.frame b w).symm (ξ w) =
    mfderiv 𝓘(ℝ, E) I f (η 0) (r • ξ w)
  have hsymm : ((T.frame b w).symm (ξ w) : E) = mfderiv 𝓘(ℝ, E) I f x (ξ w) :=
    (congrArg (fun a : E ≃L[ℝ] E ↦ a.symm (ξ w)) (T.frame_eq_tubeFrame hb hw)).trans
      (T.tube_frame_symm w x hxs (ξ w))
  rw [map_smul]
  exact congrArg (r • ·) (hsymm.trans
    (congrArg (fun q ↦ (mfderiv 𝓘(ℝ, E) I f q (ξ w) : E)) hη₀.symm))


/-- The actual unweighted value reader on the full raw-jet measure space. -/
def fullBoundedValue : W →L[ℝ] (Point →ᵇ E) := T.valueTube.fullBoundedValue

omit [IsManifold I ∞ M] in
theorem fullBoundedValue_apply (b : W) (z : Point) :
    T.fullBoundedValue b z = T.value b (closedStripValuePoint z) := rfl

omit [IsManifold I ∞ M] in
theorem norm_fullBoundedValue (b : W) : ‖T.fullBoundedValue b‖ = ‖T.value b‖ :=
  T.valueTube.norm_fullBoundedValue b

omit [IsManifold I ∞ M] in
theorem region_eq_fullBoundedValue_preimage :
    T.region = T.fullBoundedValue ⁻¹' ball 0 T.radius :=
  T.valueTube.region_eq_fullBoundedValue_preimage

omit [IsManifold I ∞ M] in
theorem fullBoundedValue_smooth (ξ : Point → E) (b : W)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    {z : Point} (hz : z ∈ closedStrip) : T.fullBoundedValue b z = ξ z :=
  T.valueTube.fullBoundedValue_smooth ξ b hξ hjet hz

omit [IsManifold I ∞ M] in
/-- The exact tubular realization at the complex cylinder and restricted
Lebesgue measure used by the V2 section chart. -/
theorem tubularChartRealization :
    TubularChartRealization (I := I) {z : ℂ | (z.re, z.im) ∈ closedStrip}
      complexStripMeasure 4
      (fun ξ z ↦ stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re, z.im))
      (ContinuousLinearMap.id ℝ _) stripComplexJets (fun _ ↦ (0 : Fin 0 → ℝ))
      T.region T.core (fun b z ↦ stripMap (T.map b) (z.re, z.im)) := by
  let tube : (Fin 0 → ℝ) × ℂ × E → M := fun q ↦ T.tube ((q.2.1.re, q.2.1.im), q.2.2)
  refine ⟨T.valueTube.complexValue, tube, T.radius, T.radius_pos, ?_, ?_, ?_, ?_, ?_⟩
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
    have hr := T.value_smooth ξr v hξr ((stripComplexJets_raw_iff v ξ).1 hj) (StripValueTube.complexToRealPoint z)
    change T.value v (StripValueTube.complexToRealPoint z) = ξ z.val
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
  · have hs : ContDiff ℝ ∞
        (fun q : (Fin 0 → ℝ) × ℂ × E ↦ ((q.2.1.re, q.2.1.im), q.2.2)) := by
      exact (((Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).comp
        (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
    exact T.tube_smooth.comp hs.contDiffOn.contMDiffOn (fun q hq ↦
      ⟨hq.2.1, mem_ball_zero_iff.mpr hq.2.2⟩)
  · intro b hb z
    have hball := T.value_ball hb (StripValueTube.complexToRealPoint z)
    refine ⟨mem_ball_zero_iff.mp hball, ?_⟩
    exact T.stripMap_eq_tube hb z.property
  · intro b _ z _
    exact T.tube_injective (z.re, z.im)


end SpatialStripTube

end JainFirst.NativeInterface.V2
