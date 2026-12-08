module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffGeometry
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffMatched
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-! One explicit admissible complementary linear-splice cutoff pair in the
original oriented physical coordinate. This is a new choice theorem, not an
assertion that a generic existing splice already selected this pair. Its
auxiliary multiplier stays in the unchanged insertion plateau. No inverse,
uniform-in-scale arm bound, or seam identity is asserted. -/

@[expose] public noncomputable section

open Complex Filter Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.PlateauChoice

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "Point" => ℝ × ℝ

/-- Exact logarithmic height of the smooth radial regularization used in a. -/
def longNeckHeight (ε : ℝ) (ζ : ℂ) : ℝ :=
  (1 / 2) * Real.log (ε ^ 2 + ‖ζ‖ ^ 2)

theorem longNeckHeight_eq_log (ε : ℝ) (ζ : ℂ) :
    longNeckHeight ε ζ = Real.log (radialRadius ε ζ) := by
  rw [radialRadius, Real.log_sqrt (by positivity)]
  unfold longNeckHeight
  ring

theorem longNeckHeight_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (longNeckHeight ε) := by
  apply contDiff_const.mul
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).log
    (fun ζ ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg ‖ζ‖)).ne')

theorem norm_longNeckHeight_fderiv_le {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    ‖fderiv ℝ (longNeckHeight ε) ζ‖ ≤ (radialRadius ε ζ)⁻¹ := by
  let q : ℂ → ℝ := fun x ↦ ε ^ 2 + ‖x‖ ^ 2
  let r := radialRadius ε ζ
  have hr : 0 < r := radialRadius_pos hε ζ
  have hrq : r ^ 2 = q ζ := radialRadius_sq ε ζ
  have hq : 0 < q ζ := by rw [← hrq]; positivity
  have hζr : ‖ζ‖ ≤ r := by
    have hs : ‖ζ‖ ^ 2 ≤ r ^ 2 := by rw [hrq]; dsimp [q]; nlinarith [sq_nonneg ε]
    exact (sq_le_sq₀ (norm_nonneg ζ) hr.le).mp hs
  have hq' : HasFDerivAt q ((2 : ℝ) • innerSL ℝ ζ) ζ := by
    simpa only [ofNat_smul_eq_nsmul ℝ] using
      (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_add (ε ^ 2)
  have hD : HasFDerivAt (longNeckHeight ε)
      ((1 / 2 : ℝ) • ((q ζ)⁻¹ • ((2 : ℝ) • innerSL ℝ ζ))) ζ :=
    (hq'.log hq.ne').const_smul (1 / 2 : ℝ)
  rw [hD.fderiv, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.norm_of_nonneg (inv_nonneg.mpr hq.le), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    1 / 2 * ((q ζ)⁻¹ * (2 * ‖ζ‖)) = (q ζ)⁻¹ * ‖ζ‖ := by ring
    _ ≤ (q ζ)⁻¹ * r := mul_le_mul_of_nonneg_left hζr (inv_nonneg.mpr hq.le)
    _ = r⁻¹ := by rw [← hrq]; field_simp [hr.ne']

/-- Physical neck clock for a scale ε and a true positive neck length R.
The customary choice is ε = exp (-3R); positivity and the two exact
radii remain explicit in the estimates. -/
def longNeckClock (upper : Bool) (node ε R : ℝ) (z : Point) : ℝ :=
  (longNeckHeight ε (sideCoordinate upper node z) + 2 * R) / R

private theorem longNeckClock_eq (upper : Bool) (node ε R : ℝ) :
    longNeckClock upper node ε R = fun z : Point ↦
      R⁻¹ * (longNeckHeight ε (sideCoordinate upper node z) + 2 * R) := by
  funext z
  exact div_eq_inv_mul _ _

/-- Equal to 0 on the disc core and 1 on the strip exterior. -/
def longNeckExteriorCutoff (upper : Bool) (node ε R : ℝ) (z : Point) : ℝ :=
  Real.smoothTransition (longNeckClock upper node ε R z)

/-- Complementary cutoff, in the same physical strip coordinates. -/
def longNeckInteriorCutoff (upper : Bool) (node ε R : ℝ) (z : Point) : ℝ :=
  1 - longNeckExteriorCutoff upper node ε R z

theorem longNeckClock_contDiff (upper : Bool) (node : ℝ) {ε R : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (longNeckClock upper node ε R) := by
  rw [longNeckClock_eq]
  simpa only [Function.comp_apply, smul_eq_mul] using
    ((((longNeckHeight_contDiff hε).comp (sideCoordinate_contDiff upper node)).add
      (contDiff_const (c := 2 * R))).const_smul (R⁻¹))

theorem longNeckExteriorCutoff_contDiff (upper : Bool) (node : ℝ) {ε R : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (longNeckExteriorCutoff upper node ε R) :=
  Real.smoothTransition.contDiff.comp (longNeckClock_contDiff upper node hε)

theorem longNeckInteriorCutoff_contDiff (upper : Bool) (node : ℝ) {ε R : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (longNeckInteriorCutoff upper node ε R) :=
  contDiff_const.sub (longNeckExteriorCutoff_contDiff upper node hε)

theorem longNeckExteriorCutoff_bounds (upper : Bool) (node ε R : ℝ) (z : Point) :
    0 ≤ longNeckExteriorCutoff upper node ε R z ∧
      longNeckExteriorCutoff upper node ε R z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem longNeckInteriorCutoff_bounds (upper : Bool) (node ε R : ℝ) (z : Point) :
    0 ≤ longNeckInteriorCutoff upper node ε R z ∧
      longNeckInteriorCutoff upper node ε R z ≤ 1 :=
  ⟨sub_nonneg.mpr (longNeckExteriorCutoff_bounds upper node ε R z).2,
    sub_le_self _ (longNeckExteriorCutoff_bounds upper node ε R z).1⟩

theorem longNeckCutoff_partition (upper : Bool) (node ε R : ℝ) (z : Point) :
    longNeckExteriorCutoff upper node ε R z + longNeckInteriorCutoff upper node ε R z = 1 := by
  unfold longNeckInteriorCutoff
  ring

theorem longNeckExteriorCutoff_zero (upper : Bool) (node : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) {z : Point}
    (hz : radialRadius ε (sideCoordinate upper node z) ≤ Real.exp (-2 * R)) :
    longNeckExteriorCutoff upper node ε R z = 0 := by
  have hr := radialRadius_pos hε (sideCoordinate upper node z)
  have hlog := (Real.log_le_log_iff hr (Real.exp_pos _)).2 hz
  rw [Real.log_exp] at hlog
  apply Real.smoothTransition.zero_of_nonpos
  unfold longNeckClock
  rw [longNeckHeight_eq_log]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le

theorem longNeckExteriorCutoff_one (upper : Bool) (node : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) {z : Point}
    (hz : Real.exp (-R) ≤ radialRadius ε (sideCoordinate upper node z)) :
    longNeckExteriorCutoff upper node ε R z = 1 := by
  have hr := radialRadius_pos hε (sideCoordinate upper node z)
  have hlog := (Real.log_le_log_iff (Real.exp_pos _) hr).2 hz
  rw [Real.log_exp] at hlog
  apply Real.smoothTransition.one_of_one_le
  unfold longNeckClock
  rw [longNeckHeight_eq_log]
  exact (le_div_iff₀ hR).2 (by linarith)

theorem norm_longNeckClock_fderiv_le (upper : Bool) (node : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (z : Point) :
    ‖fderiv ℝ (longNeckClock upper node ε R) z‖ ≤
      (2 / R) * (radialRadius ε (sideCoordinate upper node z))⁻¹ := by
  let ζ := sideCoordinate upper node z
  have hD := ((longNeckHeight_contDiff hε).differentiable (by simp) ζ).hasFDerivAt
  have hcomp := hD.comp z (hasFDerivAt_sideCoordinate upper node z)
  have hclock : fderiv ℝ (longNeckClock upper node ε R) z =
      R⁻¹ • ((fderiv ℝ (longNeckHeight ε) ζ).comp (sideLinear upper)) := by
    rw [longNeckClock_eq]
    simpa only [Function.comp_apply] using
      ((hcomp.add_const (2 * R)).const_mul (R⁻¹)).fderiv
  rw [hclock, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hb : ‖(fderiv ℝ (longNeckHeight ε) ζ).comp (sideLinear upper)‖ ≤
      (radialRadius ε ζ)⁻¹ * 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_longNeckHeight_fderiv_le hε ζ) (norm_sideLinear_le upper)
        (norm_nonneg _) (inv_nonneg.mpr (radialRadius_pos hε ζ).le))
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hR.le)).trans_eq (by
    change R⁻¹ * ((radialRadius ε ζ)⁻¹ * 2) = 2 / R * (radialRadius ε ζ)⁻¹
    rw [div_eq_mul_inv]
    ring)

theorem exists_longNeckCutoff_derivative_bound :
    ∃ B > (0 : ℝ), ∀ (upper : Bool) (node ε R : ℝ), 0 < ε → 0 < R → ∀ z : Point,
      ‖fderiv ℝ (longNeckExteriorCutoff upper node ε R) z‖ ≤
        (2 * B / R) * (radialRadius ε (sideCoordinate upper node z))⁻¹ := by
  obtain ⟨B,hB⟩ := (Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).norm
    |>.bddAbove_range_of_hasCompactSupport Real.smoothTransition.hasCompactSupport_deriv.norm
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,hC,fun upper node ε R hε hR z ↦ ?_⟩
  let f := longNeckClock upper node ε R
  have hT : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hh := (hT.differentiable one_ne_zero (f z)).hasFDerivAt.comp z
    (((longNeckClock_contDiff upper node hε (R := R)).differentiable (by simp) z).hasFDerivAt)
  change ‖fderiv ℝ (Real.smoothTransition ∘ f) z‖ ≤ _
  rw [hh.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [← norm_deriv_eq_norm_fderiv]
  have hB' : ‖deriv Real.smoothTransition (f z)‖ ≤ C :=
    (hB (mem_range_self (f z))).trans (le_max_left _ _)
  exact (mul_le_mul hB' (norm_longNeckClock_fderiv_le upper node hε hR z)
    (norm_nonneg _) hC.le).trans_eq (by ring)

theorem norm_longNeckInteriorCutoff_fderiv (upper : Bool) (node : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (z : Point) :
    ‖fderiv ℝ (longNeckInteriorCutoff upper node ε R) z‖ =
      ‖fderiv ℝ (longNeckExteriorCutoff upper node ε R) z‖ := by
  have hh := ((longNeckExteriorCutoff_contDiff upper node hε (R := R)).differentiable
    (by simp) z).hasFDerivAt
  rw [show fderiv ℝ (longNeckInteriorCutoff upper node ε R) z =
    -fderiv ℝ (longNeckExteriorCutoff upper node ε R) z from (hh.const_sub 1).fderiv, norm_neg]


open ConformalRetainedDiscSection

/-- Only the orientation/translation of the original physical coordinate. -/
private def physicalSideHomeomorph (upper : Bool) (node : ℝ) : Point ≃ₜ ℂ where
  toFun := sideCoordinate upper node
  invFun := rescaledPoint upper node 1
  left_inv p := by
    cases upper <;> ext <;> simp [sideCoordinate, rescaledPoint]
  right_inv z := by
    simpa using sideCoordinate_rescaledPoint upper node 1 z
  continuous_toFun := (sideCoordinate_contDiff upper node).continuous
  continuous_invFun := by
    cases upper with
    | false =>
      change Continuous (fun z : ℂ ↦ (node + 1 * z.re, 1 * z.im))
      fun_prop
    | true =>
      change Continuous (fun z : ℂ ↦ (node - 1 * z.re, 1 - 1 * z.im))
      fun_prop

private theorem physicalSideHomeomorph_apply (upper : Bool) (node : ℝ) (p : Point) :
    physicalSideHomeomorph upper node p = sideCoordinate upper node p := rfl

/-- Fixed auxiliary radii, independent of the neck length and insertion scale. -/
def plateauAuxBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 16, 3 / 32, by norm_num, by norm_num⟩

def plateauAuxCutoff (upper : Bool) (node : ℝ) (p : Point) : ℝ :=
  plateauAuxBump (sideCoordinate upper node p)

private theorem norm_le_radius (ε : ℝ) (ζ : ℂ) :
    ‖ζ‖ ≤ radialRadius ε ζ := by
  have hr : 0 ≤ radialRadius ε ζ := Real.sqrt_nonneg _
  have hs := radialRadius_sq ε ζ
  nlinarith [sq_nonneg ε, norm_nonneg ζ]

private theorem interior_tsupport_radius (upper : Bool) (node : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    tsupport (longNeckInteriorCutoff upper node ε R) ⊆
      {p | radialRadius ε (sideCoordinate upper node p) ≤ Real.exp (-R)} := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    have hFar : Real.exp (-R) ≤ radialRadius ε (sideCoordinate upper node p) :=
      (lt_of_not_ge hn).le
    have hOne := longNeckExteriorCutoff_one upper node hε hR hFar
    exact hp (by simp only [longNeckInteriorCutoff, hOne, sub_self])
  · exact isClosed_le
      ((contDiff_radialRadius hε).continuous.comp
        (sideCoordinate_contDiff upper node).continuous) continuous_const

private theorem interior_hasCompactSupport (upper : Bool) (node : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    HasCompactSupport (longNeckInteriorCutoff upper node ε R) := by
  let K : Set Point := {p | ‖sideCoordinate upper node p‖ ≤ Real.exp (-R)}
  have hK : IsCompact K := by
    convert (physicalSideHomeomorph upper node).isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall (0 : ℂ) (Real.exp (-R))) using 1
    ext p
    simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, physicalSideHomeomorph_apply]
  exact IsCompact.of_isClosed_subset hK isClosed_closure
    (fun p hp ↦ (norm_le_radius ε _).trans (interior_tsupport_radius upper node hε hR hp))

/-- The nonzero support of the auxiliary multiplier is strictly in the
original insertion plateau, on the full physical plane. -/
theorem plateauAuxCutoff_support (upper : Bool) (node : ℝ) :
    Function.support (plateauAuxCutoff upper node) ⊆
      {p | ‖sideCoordinate upper node p‖ < 1 / 8} := by
  intro p hp
  change plateauAuxBump (sideCoordinate upper node p) ≠ 0 at hp
  have h : sideCoordinate upper node p ∈ Function.support plateauAuxBump := hp
  rw [ContDiffBump.support_eq] at h
  have hh : ‖sideCoordinate upper node p‖ < 3 / 32 := by
    simpa only [Metric.mem_ball, dist_zero_right, plateauAuxBump] using h
  exact hh.trans (by norm_num)

/-- A genuine admissible scalar-cut pair can be chosen with its complete
disc-cut support and derivative support inside the unchanged insertion
plateau. The threshold is R ≥ log 32 and ε is literally exp(-3R).

The auxiliary κ equals one on a whole neighborhood of the closed support
of cD. It does not replace cD or the original insertion bump. The displayed
multiplication and derivative identities are global scalar identities;
they do not supply arm readbacks or an inverse. -/
theorem exists_longNeckScalarCuts_plateau_support
    (upper : Bool) (node R : ℝ) (hR32 : Real.log 32 ≤ R) :
    let ε := Real.exp (-3 * R)
    ∃ (cO cD : DiscSpliceScalarCut) (κ : Point → ℝ),
      cO.cutoff = longNeckExteriorCutoff upper node ε R ∧
      cD.cutoff = longNeckInteriorCutoff upper node ε R ∧
      (∀ p, cO.cutoff p + cD.cutoff p = 1) ∧
      HasCompactSupport cD.cutoff ∧
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      Function.support κ ⊆ {p | ‖sideCoordinate upper node p‖ < 1 / 8} ∧
      (∀ p ∈ tsupport cD.cutoff,
        ‖sideCoordinate upper node p‖ ≤ Real.exp (-R)) ∧
      (∀ p ∈ tsupport cD.cutoff, ∀ᶠ z in 𝓝 p, κ z = 1) ∧
      (∀ p ∈ tsupport (fderiv ℝ cD.cutoff),
        ‖sideCoordinate upper node p‖ ≤ Real.exp (-R)) ∧
      (fun p ↦ cD.cutoff p * κ p) = cD.cutoff ∧
      (∀ p, fderiv ℝ (fun z ↦ cD.cutoff z * κ z) p =
        fderiv ℝ cD.cutoff p) := by
  let ε := Real.exp (-3 * R)
  have hε : 0 < ε := Real.exp_pos _
  have hR : 0 < R :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 32)) hR32
  have hOuter : Real.exp (-R) ≤ 1 / 32 := by
    calc
      Real.exp (-R) ≤ Real.exp (-Real.log 32) :=
        Real.exp_le_exp.mpr (neg_le_neg hR32)
      _ = 1 / 32 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 32), one_div]
  obtain ⟨B,hB,hDer⟩ := exists_longNeckCutoff_derivative_bound
  let C := 1 + 2 * B / (R * ε)
  have hJ (p : Point) :
      ‖fderiv ℝ (longNeckExteriorCutoff upper node ε R) p‖ ≤
        2 * B / (R * ε) := by
    have hInv : (radialRadius ε (sideCoordinate upper node p))⁻¹ ≤ ε⁻¹ :=
      inv_anti₀ hε (le_radialRadius ε _)
    calc
      _ ≤ (2 * B / R) * (radialRadius ε (sideCoordinate upper node p))⁻¹ :=
        hDer upper node ε R hε hR p
      _ ≤ (2 * B / R) * ε⁻¹ :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = 2 * B / (R * ε) := by field_simp
  have hValO (p : Point) : ‖longNeckExteriorCutoff upper node ε R p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (longNeckExteriorCutoff_bounds upper node ε R p).1]
    exact (longNeckExteriorCutoff_bounds upper node ε R p).2
  have hValD (p : Point) : ‖longNeckInteriorCutoff upper node ε R p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (longNeckInteriorCutoff_bounds upper node ε R p).1]
    exact (longNeckInteriorCutoff_bounds upper node ε R p).2
  let cO : DiscSpliceScalarCut :=
    ⟨longNeckExteriorCutoff upper node ε R,
      longNeckExteriorCutoff_contDiff upper node hε, C,
      fun p _ ↦ add_le_add (hValO p) (hJ p)⟩
  let cD : DiscSpliceScalarCut :=
    ⟨longNeckInteriorCutoff upper node ε R,
      longNeckInteriorCutoff_contDiff upper node hε, C,
      fun p _ ↦ by
        rw [norm_longNeckInteriorCutoff_fderiv upper node hε p]
        exact add_le_add (hValD p) (hJ p)⟩
  let κ := plateauAuxCutoff upper node
  have hκSm : ContDiff ℝ ∞ κ :=
    plateauAuxBump.contDiff.comp (sideCoordinate_contDiff upper node)
  have hκComp : HasCompactSupport κ := by
    exact plateauAuxBump.hasCompactSupport.comp_homeomorph (physicalSideHomeomorph upper node)
  have hSupp (p : Point) (hp : p ∈ tsupport cD.cutoff) :
      ‖sideCoordinate upper node p‖ ≤ Real.exp (-R) :=
    (norm_le_radius ε _).trans (interior_tsupport_radius upper node hε hR hp)
  have hGerm (p : Point) (hp : p ∈ tsupport cD.cutoff) :
      ∀ᶠ z in 𝓝 p, κ z = 1 := by
    have hpSmall : ‖sideCoordinate upper node p‖ < 1 / 16 :=
      (hSupp p hp).trans_lt (hOuter.trans_lt (by norm_num))
    have hOpen : IsOpen {z | ‖sideCoordinate upper node z‖ < 1 / 16} :=
      isOpen_lt ((sideCoordinate_contDiff upper node).continuous.norm) continuous_const
    filter_upwards [hOpen.mem_nhds hpSmall] with z hz
    exact plateauAuxBump.one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall, dist_zero_right, plateauAuxBump] using hz.le)
  have hMul : (fun p ↦ cD.cutoff p * κ p) = cD.cutoff := by
    funext p
    by_cases hp : cD.cutoff p = 0
    · simp only [hp, zero_mul]
    · have hOne := (hGerm p (subset_closure hp)).self_of_nhds
      rw [hOne, mul_one]
  refine ⟨cO,cD,κ,rfl,rfl,?_,
    interior_hasCompactSupport upper node hε hR,hκSm,hκComp,
    plateauAuxCutoff_support upper node,hSupp,hGerm,?_,hMul,?_⟩
  · exact longNeckCutoff_partition upper node ε R
  · intro p hp
    exact hSupp p (tsupport_fderiv_subset ℝ hp)
  · intro p
    rw [hMul]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.PlateauChoice

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.PlateauChoice.exists_longNeckScalarCuts_plateau_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.PlateauChoice.exists_longNeckScalarCuts_plateau_support
