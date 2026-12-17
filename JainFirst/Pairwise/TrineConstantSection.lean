module

public import JainFirst.Pairwise.TrineConstantTube
public import JainFirst.Pairwise.TrineArcCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import JainFirst.Pairwise.TrineLocalStripEquation
import all JainFirst.Pairwise.TrineConstantTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The derivative of the actual native nonlinear strip section at a critical chord. -/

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

/-- The actual Hessian coefficient at a critical chord is minus the cosine. -/
def trineConstantPotential (ε : ℝ) (input : Bool) : ℝ :=
  -ε * Real.cos (trineConstantAngle input)

@[simp] theorem trineConstantPotential_eq (ε : ℝ) (input : Bool) :
    trineConstantPotential ε input = if input then ε else -ε := by
  cases input <;> simp [trineConstantPotential]

@[simp] theorem abs_trineConstantPotential (ε : ℝ) (input : Bool) :
    |trineConstantPotential ε input| = |ε| := by
  cases input <;> simp

/-- The genuine Fréchet derivative of the nonlinear balanced displacement at
both critical points, including its two identically zero normal blocks. -/
theorem hasFDerivAt_trineConstantDisplacement (ε : ℝ) (input : Bool) :
    HasFDerivAt (fun v ↦ trineArcDisplacement ε (trineConstantAngle input, v))
      (trineConstantPotential ε input • trineArcTangentPart) 0 := by
  let q := trineConstantAngle input
  let a := trineConstantPotential ε input
  have hforce : HasFDerivAt (balancedForce ε)
      (a • ContinuousLinearMap.id ℝ Plane) (q, 0) :=
    hasFDerivAt_balancedForce_real ε q
  have hpot := (hforce.comp (trineArcAxis q)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := trineArcAxis q))).prodMk
      (hasFDerivAt_const (0 : Plane × Plane) (trineArcAxis q))
  change HasFDerivAt (trineArcPotential ε) _ (trineArcAxis q) at hpot
  have hshift :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt (x := (0 : Fibre))).const_add
      (trineArcAxis q)
  have he : trineArcAxis q + K 0 = trineArcAxis q := by rw [map_zero, add_zero]
  rw [← he] at hpot
  have h := trineArcCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Fibre)
    ((hpot.comp (0 : Fibre) hshift).sub_const (trineArcPotential ε (trineArcAxis q)))
  change HasFDerivAt (fun v ↦ trineArcDisplacement ε (trineConstantAngle input, v)) _ 0 at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change a • trineArcCoordinates.symm ((K v).1, 0) =
    trineArcCoordinates.symm (a • (K v).1, 0)
  rw [← map_smul trineArcCoordinates.symm]
  exact congrArg trineArcCoordinates.symm (Prod.ext rfl (smul_zero a))

/-- The reference force vanishes at the actual critical chord. -/
theorem trineConstantPotential_axis_zero (ε : ℝ) (input : Bool) :
    trineArcPotential ε (trineArcAxis (trineConstantAngle input)) = 0 := by
  simp [trineArcPotential, trineArcAxis, balancedForce]

/-- The displacement section is exactly the native Floer residual in the fixed chart. -/
theorem trineConstant_displacement_residual (ε : ℝ) (input : Bool) (v ds dt : Fibre) :
    K (ds + trineArcPrincipal dt + trineArcDisplacement ε (trineConstantAngle input, v)) =
      K ds + fullLinearJ (K dt -
        balancedVector ε (trineArcAxis (trineConstantAngle input) + K v)) := by
  simp only [map_add, trineArcPrincipal_coordinates, trineArcDisplacement,
    trineArcCoordinates.apply_symm_apply]
  rw [trineConstantPotential_axis_zero, sub_zero, trineArcPotential_eq]
  rw [show ∀ x y : Space, fullLinearJ (x - y) = fullLinearJ x - fullLinearJ y from
    fun x y ↦ map_sub fullLinearJ.toLinearMap x y]
  abel

variable (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4
local notation "T" => trineConstantSpatialStripTube other input δ hδ
local notation "Φ" => trineArcChart other false
local notation "q" => BoundedContinuousFunction.const Point (trineConstantAngle input)
local notation "G" => (fun _ : ℝ × Fibre ↦ trineArcPrincipal)
local notation "F" => trineArcDisplacement ε
local notation "x" => globalArcChord other ε input

/-- A full native completed chart at the stationary strip of the prescribed datum. -/
def trineConstantSectionChart : StripSectionChart (globalData ε) x x 4 δ :=
  (T).spatialSectionChart q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (globalData ε) x x

/-- The literal derivative of the nonlinear native strip section. -/
def trineConstantLinearization : W →L[ℝ] StripLp (E := Fibre) 4 :=
  (T).spatialLinearization q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn

/-- This is an actual derivative statement, without regularity assumptions. -/
theorem trineConstantSectionChart_hasFDerivAt_zero :
    HasFDerivAt (trineConstantSectionChart other input ε δ hδ).sectionMap
      (trineConstantLinearization other input ε δ hδ) 0 :=
  (T).spatialSection_hasFDerivAt_zero q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (subset_univ _)

@[simp] theorem trineConstantSectionChart_sectionMap_zero :
    (trineConstantSectionChart other input ε δ hδ).sectionMap 0 = 0 :=
  (T).spatialSection_zero q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn

/-- Its exact raw weighted jet formula has coefficient `±ε` on the tangent block. -/
theorem trineConstantLinearization_ae (b : W) :
    trineConstantLinearization other input ε δ hδ b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + trineArcPrincipal (b.val w).2.2 +
        trineConstantPotential ε input • trineArcTangentPart (b.val w).1 := by
  filter_upwards [(T).spatialLinearization_ae q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (subset_univ _) b] with w hw
  simpa only [trineConstantLinearization, BoundedContinuousFunction.const_apply,
    (hasFDerivAt_trineConstantDisplacement ε input).fderiv, smul_apply] using hw

/-- The chart's zero point is the named stationary strip. -/
theorem trineConstantSectionChart_map_zero :
    (trineConstantSectionChart other input ε δ hδ).map 0 =
      (chordStationaryStrip (globalData ε) (globalArcChord other ε input)).map :=
  trineConstantSpatialStripTube_map_zero other input δ hδ ε

/-- The inverse native frame is the actual derivative of the translated sphere chart. -/
theorem trineConstantFrame_symm_coordinates {b : W} (hb : b ∈ (T).region)
    {w : Point} (hw : w ∈ closedStrip) (v : Fibre) :
    ((T).frame b w).symm v =
      mfderiv IS I₃ Φ (trineConstantTranslation input ((T).value b ⟨w, hw⟩)) (K v) := by
  have hrw := congrArg (fun e : Fibre ≃L[ℝ] Fibre ↦ e.symm v) ((T).frame_eq_tubeFrame hb hw)
  let a := (T).value b ⟨w, hw⟩
  let z := trineConstantTranslation input a
  have hz : z ∈ (Φ).source :=
    trineConstantTranslation_mem_chart other input (ball_subset_closedBall ((T).value_ball hb _))
  change ((T).frame b w).symm v =
    ((trineArcFibreDerivative other false z hz).symm).symm v at hrw
  rw [hrw, ContinuousLinearEquiv.symm_symm]
  exact DFunLike.congr_fun (trineArcChartDerivative_eq_mfderiv other false z hz) (K v)

/-- On every smooth represented point this section reads the sphere-valued residual. -/
theorem trineConstantSection_residual_on_core
    (b : W) (hb : b ∈ (T).core) (ξ : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ ξ)
    (w : Point) (hw : w ∈ openStrip) :
    (T).frame b w (stripResidual (globalData ε) ((T).map b) w) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        trineArcPrincipal (fderivWithin ℝ ξ closedStrip w (0, 1)) + F (q w, ξ w) := by
  have hwc : w ∈ closedStrip := ⟨hw.1.le, hw.2.le⟩
  have hn : closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
  let u : Point → Space := fun w' ↦ trineConstantTranslation input (ξ w')
  have hval := (T).value_smooth ξ b hξ hjet ⟨w, hwc⟩
  have hball : ξ w ∈ ball 0 (T).radius :=
    hval ▸ (T).value_ball ((T).core_subset_region hb) ⟨w, hwc⟩
  have hu : u w ∈ (Φ).source :=
    trineConstantTranslation_mem_chart other input (ball_subset_closedBall hball)
  let z := trineArcChartReadback other false (u w) hu
  have hz := trineArcChart_readback_spec other false (u w) hu
  have hMap : stripMap ((T).map b) =ᶠ[𝓝 w] (fun w' ↦ Φ (u w')) :=
    mem_of_superset hn (fun w' hw' ↦ trineConstantSpatialStripTube_core_formula
      other input δ hδ hb ξ hξ hjet hw')
  have hMapAt : stripMap ((T).map b) w = circleMap other z :=
    (mem_of_mem_nhds hMap).trans (trineArcChart_apply_coe other false z)
  have hξ' := (((hξ w hwc).differentiableWithinAt (by simp)).hasFDerivWithinAt).hasFDerivAt hn
  have hu' : HasFDerivAt u
      (trineArcCoordinates.toContinuousLinearMap.comp (fderivWithin ℝ ξ closedStrip w)) w :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt.comp w hξ').const_add _
  have hφ := (Φ).mdifferentiableAt (by simp) hu
  have hDerivative (a : Point) :
      mfderiv IP I₃ (stripMap ((T).map b)) w a =
        mfderiv IS I₃ (circleMap other) z (K (fderivWithin ℝ ξ closedStrip w a)) := by
    have h := DFunLike.congr_fun (hMap.mfderiv_eq (I := IP) (I' := I₃)) a
    change mfderiv IP I₃ (stripMap ((T).map b)) w a =
      mfderiv IP I₃ ((Φ : Space → TrineProduct) ∘ u) w a at h
    rw [h, mfderiv_comp_apply w hφ hu'.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hu'.fderiv]
    exact DFunLike.congr_fun (trineArcChart_mfderiv_coe other false z) _
  apply ((T).frame b w).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    trineConstantFrame_symm_coordinates other input δ hδ ((T).core_subset_region hb) hwc,
    hval]
  change _ = mfderiv IS I₃ Φ (u w) _
  rw [show (mfderiv IS I₃ Φ (u w) : Space →L[ℝ] Fibre) = mfderiv IS I₃ (circleMap other) z
    from trineArcChart_mfderiv_coe other false z]
  unfold stripResidual stripTimeDerivative
  rw [hDerivative, hDerivative, hMapAt,
    globalData_circleMap_residual other ε w.2 z hz.2.1 hz.2.2,
    BoundedContinuousFunction.const_apply, trineConstant_displacement_residual]
  rfl

/-- The nonlinear completed section equals the weighted geometric residual on its dense core. -/
theorem trineConstantSectionChart_core_residual (b : W)
    (hb : b ∈ (trineConstantSectionChart other input ε δ hδ).core) :
    (trineConstantSectionChart other input ε δ hδ).sectionMap b =ᵐ[μ]
      fun w ↦ Real.exp (δ * |w.1|) • (T).frame b w (stripResidual (globalData ε) ((T).map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := (T).core_realized hb
  have hsection := (T).spatialSection_smoothCore q univ isOpen_univ G F contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (subset_univ _)
    (fun w _ ↦ trineArcDisplacement_zero ε (q w)) ξ b ((T).core_subset_region hb) hξ hjet
  have hopen : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [hsection, ae_restrict_mem hopen.measurableSet] with w he hw
  exact he.trans (congrArg (Real.exp (δ * |w.1|) • ·)
    (trineConstantSection_residual_on_core other input ε δ hδ b hb ξ hξ hjet w hw).symm)

end JainFirst.Pairwise.TrineAmbient
