module

public import JainFirst.Pairwise.TrineArcCoefficients
public import JainFirst.Pairwise.TrineArcTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import JainFirst.Pairwise.TrineLocalStripEquation
import all JainFirst.Pairwise.TrineArcTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2 Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "K" => trineArcCoordinates

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4

local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ
local notation "Φ" => trineArcChart other negative
local notation "q" => trineArcBackground negative ε hε
local notation "G" => (fun _ : ℝ × Fibre ↦ trineArcPrincipal)
local notation "F" => trineArcDisplacement ε
local notation "x" => globalArcChord other ε true
local notation "y" => globalArcChord other ε false
local notation "ref" => (fun w : Point ↦
  trineArcReference negative ε hε (stripParameter (Prod.fst w), chordParameter (Prod.snd w)))

/-- The native full-state strip chart, using the global Floer datum. -/
def trineArcSectionChart : StripSectionChart (globalData ε) x y 4 δ :=
  (T).spatialSectionChart q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (globalData ε) x y

/-- The derivative of the completed native strip section in this chart. -/
def trineArcLinearization : W →L[ℝ] StripLp (E := Fibre) 4 :=
  (T).spatialLinearization q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn

theorem trineArcSectionChart_hasFDerivAt_zero :
    HasFDerivAt (trineArcSectionChart other negative ε hε δ hδ).sectionMap
      (trineArcLinearization other negative ε hε δ hδ) 0 :=
  (T).spatialSection_hasFDerivAt_zero q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (trineArcBackground_mem negative ε hε)

@[simp] theorem trineArcSectionChart_sectionMap_zero :
    (trineArcSectionChart other negative ε hε δ hδ).sectionMap 0 = 0 :=
  (T).spatialSection_zero q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn

theorem trineArcLinearization_ae (b : W) :
    trineArcLinearization other negative ε hε δ hδ b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + trineArcPrincipal (b.val w).2.2 +
        (ε * Real.tanh (ε * w.1)) • trineArcTangentPart (b.val w).1 := by
  filter_upwards [(T).spatialLinearization_ae q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (trineArcBackground_mem negative ε hε) b]
    with w hw
  simpa only [trineArcLinearization, trineArcBackground_apply,
    (hasFDerivAt_trineArcDisplacement negative ε w.1).fderiv, smul_apply] using hw

private theorem trineArcReference_partial (w a : Point) :
    fderiv ℝ ref w a = mfderiv IP IS (stripMap (globalArcSource negative ε hε)) w a :=
  (liftCoordinates_derivative (globalArcSource negative ε hε) w a).symm

private theorem trineArcReference_ds (w : Point) :
    fderiv ℝ ref w (1, 0) = trineArcAxis (arcSpeed negative ε w.1) :=
  (trineArcReference_partial negative ε hε w (1, 0)).trans
    ((globalArcSource_derivative negative ε hε w (1, 0)).trans
      (nativeArcSource_partials negative ε hε w).1)

private theorem trineArcReference_dt (w : Point) : fderiv ℝ ref w (0, 1) = 0 :=
  (trineArcReference_partial negative ε hε w (0, 1)).trans
    ((globalArcSource_derivative negative ε hε w (0, 1)).trans
      (nativeArcSource_partials negative ε hε w).2)

theorem trineArcSectionChart_map_zero :
    (trineArcSectionChart other negative ε hε δ hδ).map 0 =
      (globalArcStrip other negative ε hε).map :=
  trineArcSpatialStripTube_map_zero other negative ε hε δ hδ

/-- Inverting the frame is exactly the derivative of the translated native chart. -/
theorem trineArcFrame_symm_coordinates {b : W} (hb : b ∈ (T).region)
    {w : Point} (hw : w ∈ closedStrip) (v : Fibre) :
    ((T).frame b w).symm v =
      mfderiv IS I₃ Φ (ref w + K ((T).value b ⟨w, hw⟩)) (K v) := by
  have hrw := congrArg (fun e : Fibre ≃L[ℝ] Fibre ↦ e.symm v) ((T).frame_eq_tubeFrame hb hw)
  let a := (T).value b ⟨w, hw⟩
  let z := trineArcTranslation negative ε hε (stripParameter w.1, chordParameter w.2) a
  have hz : z ∈ (Φ).source := trineArcTranslation_mem_chart other negative ε hε
    (stripParameter w.1, chordParameter w.2) (ball_subset_closedBall ((T).value_ball hb _))
  change ((T).frame b w).symm v =
    ((trineArcFibreDerivative other negative z hz).symm).symm v at hrw
  rw [hrw, ContinuousLinearEquiv.symm_symm]
  exact DFunLike.congr_fun (trineArcChartDerivative_eq_mfderiv other negative z hz) (K v)

/-- On every smooth point of the native chart, the coordinate formula reads
the residual of the actual sphere-valued strip. -/
theorem trineArcSection_residual_on_core
    (b : W) (hb : b ∈ (T).core) (ξ : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ ξ)
    (w : Point) (hw : w ∈ openStrip) :
    (T).frame b w (stripResidual (globalData ε) ((T).map b) w) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        trineArcPrincipal (fderivWithin ℝ ξ closedStrip w (0, 1)) + F (q w, ξ w) := by
  have hwc : w ∈ closedStrip := ⟨hw.1.le, hw.2.le⟩
  have hn : closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
  let u : Point → Space := fun w' ↦ ref w' + K (ξ w')
  have hval := (T).value_smooth ξ b hξ hjet ⟨w, hwc⟩
  have hball : ξ w ∈ ball 0 (T).radius :=
    hval ▸ (T).value_ball ((T).core_subset_region hb) ⟨w, hwc⟩
  have hu : u w ∈ (Φ).source := trineArcTranslation_mem_chart other negative ε hε
    (stripParameter w.1, chordParameter w.2) (ball_subset_closedBall hball)
  let z := trineArcChartReadback other negative (u w) hu
  have hz := trineArcChart_readback_spec other negative (u w) hu
  have hMap : stripMap ((T).map b) =ᶠ[𝓝 w] (fun w' ↦ Φ (u w')) :=
    mem_of_superset hn (fun w' hw' ↦ trineArcSpatialStripTube_core_formula
      other negative ε hε δ hδ hb ξ hξ hjet hw')
  have hMapAt : stripMap ((T).map b) w = circleMap other z :=
    (mem_of_mem_nhds hMap).trans (trineArcChart_apply_coe other negative z)
  have href : HasFDerivAt ref (fderiv ℝ ref w) w :=
    ((contDiff_trineArcReference_finite negative ε hε).differentiable (by simp) w).hasFDerivAt
  have hξ' := (((hξ w hwc).differentiableWithinAt (by simp)).hasFDerivWithinAt).hasFDerivAt hn
  have hu' : HasFDerivAt u
      (fderiv ℝ ref w + trineArcCoordinates.toContinuousLinearMap.comp
        (fderivWithin ℝ ξ closedStrip w)) w :=
    href.add (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt.comp w hξ')
  have hφ := (Φ).mdifferentiableAt (by simp) hu
  have hDerivative (a : Point) :
      mfderiv IP I₃ (stripMap ((T).map b)) w a =
        mfderiv IS I₃ (circleMap other) z
          (fderiv ℝ ref w a + K (fderivWithin ℝ ξ closedStrip w a)) := by
    have h := DFunLike.congr_fun (hMap.mfderiv_eq (I := IP) (I' := I₃)) a
    change mfderiv IP I₃ (stripMap ((T).map b)) w a =
      mfderiv IP I₃ ((Φ : Space → TrineProduct) ∘ u) w a at h
    rw [h, mfderiv_comp_apply w hφ hu'.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hu'.fderiv]
    exact DFunLike.congr_fun (trineArcChart_mfderiv_coe other negative z) _
  apply ((T).frame b w).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    trineArcFrame_symm_coordinates other negative ε hε δ hδ ((T).core_subset_region hb) hwc,
    hval]
  change _ = mfderiv IS I₃ Φ (u w) _
  rw [show (mfderiv IS I₃ Φ (u w) : Space →L[ℝ] Fibre) = mfderiv IS I₃ (circleMap other) z
    from trineArcChart_mfderiv_coe other negative z]
  unfold stripResidual stripTimeDerivative
  rw [hDerivative, hDerivative, hMapAt,
    globalData_circleMap_residual other ε w.2 z hz.2.1 hz.2.2,
    trineArcReference_ds negative ε hε, trineArcReference_dt negative ε hε, zero_add,
    trineArcBackground_apply, trineArc_displacement_residual]
  exact congrArg (fun a : Space ↦ mfderiv IS I₃ (circleMap other) z
    (trineArcAxis (arcSpeed negative ε w.1) +
      K (fderivWithin ℝ ξ closedStrip w (1, 0)) +
      fullLinearJ (K (fderivWithin ℝ ξ closedStrip w (0, 1)) - balancedVector ε a)))
    (congrArg (fun a : Space ↦ a + K (ξ w)) (trineArcReference_finite negative ε hε w))

/-- The completed section reads the weighted geometric residual throughout its
smooth core, including at the unweighted endpoint. -/
theorem trineArcSectionChart_core_residual (b : W)
    (hb : b ∈ (trineArcSectionChart other negative ε hε δ hδ).core) :
    (trineArcSectionChart other negative ε hε δ hδ).sectionMap b =ᵐ[μ]
      fun w ↦ Real.exp (δ * |w.1|) • (T).frame b w (stripResidual (globalData ε) ((T).map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := (T).core_realized hb
  have hsection := (T).spatialSection_smoothCore q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (trineArcBackground_mem negative ε hε)
    (fun w _ ↦ trineArcDisplacement_zero ε (q w)) ξ b ((T).core_subset_region hb) hξ hjet
  have hopen : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [hsection, ae_restrict_mem hopen.measurableSet] with w he hw
  exact he.trans (congrArg (Real.exp (δ * |w.1|) • ·)
    (trineArcSection_residual_on_core other negative ε hε δ hδ b hb ξ hξ hjet w hw).symm)

/-- The literal translation velocity of the native arc, expressed in the
inverse tangent frame of its full-state chart. -/
theorem trineArcSectionChart_translation (w : Point) (hw : w ∈ closedStrip) :
    (trineArcSectionChart other negative ε hε δ hδ).frame 0 w
      (mfderiv IP I₃ (stripMap ((trineArcSectionChart other negative ε hε δ hδ).map 0)) w (1, 0)) =
      arcSpeed negative ε w.1 • trineArcAxisDirection := by
  have hmap : (T).map 0 = globalArcMap other negative ε hε :=
    trineArcSpatialStripTube_map_zero other negative ε hε δ hδ
  change (T).frame 0 w (mfderiv IP I₃ (stripMap ((T).map 0)) w (1, 0)) = _
  apply ((T).frame 0 w).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    trineArcFrame_symm_coordinates other negative ε hε δ hδ (T).zero_mem_region hw]
  have hzero : (T).value 0 ⟨w, hw⟩ = 0 := by
    rw [map_zero]
    rfl
  have hspeed : K (arcSpeed negative ε w.1 • trineArcAxisDirection) =
      trineArcAxis (arcSpeed negative ε w.1) := by
    simp [trineArcAxis]
  rw [hzero, map_zero, add_zero, hspeed, hmap, globalArcMap_derivative]
  let z := stripMap (globalArcSource negative ε hε) w
  have hs : mfderiv IP IS (stripMap (globalArcSource negative ε hε)) w (1, 0) =
      trineArcAxis (arcSpeed negative ε w.1) :=
    (globalArcSource_derivative negative ε hε w (1, 0)).trans
      (nativeArcSource_partials negative ε hε w).1
  exact (congrArg (fun a : Space ↦ mfderiv IS I₃ (circleMap other) z a) hs).trans
    (DFunLike.congr_fun (trineArcChart_mfderiv_coe other negative z) _).symm

end JainFirst.Pairwise.TrineAmbient
