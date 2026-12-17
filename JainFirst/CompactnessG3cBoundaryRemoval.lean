/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
module

public import JainFirst.CompactnessG3cHalfAnnulus
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryPuncture
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Calculus.Deriv.Endpoint
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Geometry.Symplectic.Duality
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuous removal of boundary punctures in coordinates

Half-annulus Stokes and the action bound for arcs with isotropic endpoints
give power decay of the energy. The pinned puncture mean-value estimate
converts this into an integrable bound on radial speed. Shrinking semicircles
then give a limit on the Lagrangian plane, uniformly in the direction of approach.

The argument adapts the flat boundary proof from newer Tau Ceti to the project pin.
-/

public noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace Topology

namespace JainFirst

private theorem isClosed_upper : IsClosed {z : ℂ | 0 ≤ z.im} :=
  isClosed_le continuous_const continuous_im

private theorem halfAnnulus_subset_puncturedBall {x₀ : ℂ} {a b R : ℝ}
    (ha : 0 < a) (hb : b < R) {z : ℂ} (hz : a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b) :
    z ∈ ball x₀ R \ {x₀} := by
  refine ⟨mem_ball_iff_norm.2 (hz.2.trans_lt hb), ?_⟩
  rintro rfl
  exact ha.not_ge (by simpa using hz.1)

private theorem boundary_fderivWithin_continuousOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℂ → V} {O : Set ℂ} {n : WithTop ℕ∞}
    (hO : IsOpen O) (hn : 1 ≤ n) (hu : ContDiffOn ℝ n u ({z : ℂ | 0 ≤ z.im} ∩ O)) :
    ContinuousOn (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im}) ({z : ℂ | 0 ≤ z.im} ∩ O) := by
  refine (hu.continuousOn_fderivWithin ((uniqueDiffOn_setOfPred_le_im 0).inter hO) hn).congr ?_
  intro z hz
  exact (fderivWithin_inter (hO.mem_nhds hz.2)).symm

/-- A nonnegative function differentiable on `(0, a)` has `t f'(t)` below any `ε > 0` at some
`t ∈ (0, a)`. Otherwise `f(t) - ε log t` would be nondecreasing on `(0, a)`, and `f` would become
negative near `0`. This produces radii at which a finite energy has small boundary density. -/
theorem exists_mem_Ioo_mul_lt_of_hasDerivAt {f f' : ℝ → ℝ} {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε)
    (hf : ∀ t ∈ Ioo 0 a, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Ioo 0 a, 0 ≤ f t) :
    ∃ t ∈ Ioo 0 a, t * f' t < ε := by
  by_contra! h
  -- `f t - ε log t` has derivative `f' t - ε / t ≥ 0` on `(0, a)`.
  have hd (t : ℝ) (ht : t ∈ Ioo 0 a) :
      HasDerivAt (fun t ↦ f t - ε * Real.log t) (f' t - ε * t⁻¹) t :=
    (hf t ht).sub ((Real.hasDerivAt_log ht.1.ne').const_mul ε)
  have hmono : MonotoneOn (fun t ↦ f t - ε * Real.log t) (Ioo 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 a)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ ht.1, mul_comm]
    exact h t ht
  -- Comparing `t = b e^{-(f b + 1) / ε}` with `b = a / 2` gives `f t ≤ -1`.
  set b := a / 2
  have hb : b ∈ Ioo 0 a := ⟨half_pos ha, half_lt_self ha⟩
  set t := b * Real.exp (-(f b + 1) / ε)
  have htb : t ≤ b := mul_le_of_le_one_right hb.1.le (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith [hnonneg b hb]) hε.le))
  have ht : t ∈ Ioo 0 a := ⟨mul_pos hb.1 (Real.exp_pos _), htb.trans_lt hb.2⟩
  have hle := hmono ht hb htb
  simp only at hle
  rw [Real.log_mul hb.1.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    mul_div_cancel₀ _ hε.ne'] at hle
  linarith [hnonneg t ht]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u : ℂ → V} {J : V → V →L[ℝ] V} {L : Submodule ℝ V} {x₀ : ℂ} {R c M : ℝ}

/-- The angular energy of the arc `θ ↦ z₀ + r e^{iθ}`, `α ≤ θ ≤ β`, measured by a family `D` of
derivatives along it, is at most `(1 + M)² r²` times the arc integral of `‖D 1‖²`, when
`D I = J(u) (D 1)` along it with `‖J(u)‖ ≤ M`. For `D` the derivative of `u`, or its derivative
within a closed half-plane, this bounds boundary energies by the boundary densities of radial
energy integrals. -/
private theorem integral_norm_apply_circleMap_sq_le {D : ℂ → ℂ →L[ℝ] V} {r α β : ℝ} (hr : 0 ≤ r)
    (hαβ : α ≤ β) (hD : ContinuousOn (fun θ ↦ D (circleMap z₀ r θ)) (Icc α β))
    (hCR : ∀ θ ∈ Icc α β,
      D (circleMap z₀ r θ) I = J (u (circleMap z₀ r θ)) (D (circleMap z₀ r θ) 1))
    (hJ : ∀ θ ∈ Icc α β, ‖J (u (circleMap z₀ r θ))‖ ≤ M) :
    (∫ θ in α..β, ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) ≤
      (1 + M) ^ 2 * r ^ 2 * ∫ θ in α..β, ‖D (circleMap z₀ r θ) 1‖ ^ 2 := by
  have hcont : ContinuousOn (fun θ ↦ ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) (Icc α β) :=
    (hD.clm_apply ((continuous_circleMap 0 r).mul continuous_const).continuousOn).norm.pow 2
  have hbcont : ContinuousOn (fun θ ↦ ‖D (circleMap z₀ r θ) 1‖ ^ 2) (Icc α β) :=
    (hD.clm_apply continuousOn_const).norm.pow 2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hαβ (hcont.intervalIntegrable_of_Icc hαβ)
    ((hbcont.const_mul _).intervalIntegrable_of_Icc hαβ)
  intro θ hθ
  have hs : ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ≤
      (1 + M) * r * ‖D (circleMap z₀ r θ) 1‖ := by
    calc _ ≤ ‖D (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ := (D (circleMap z₀ r θ)).le_opNorm _
      _ ≤ ((1 + M) * ‖D (circleMap z₀ r θ) 1‖) * r := by
          rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr]
          gcongr
          exact (D (circleMap z₀ r θ)).norm_le_of_apply_I_eq (hCR θ hθ) (hJ θ hθ) le_rfl
      _ = _ := by ring
  calc
    _ ≤ ((1 + M) * r * ‖D (circleMap z₀ r θ) 1‖) ^ 2 := by
      gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V}

/-- The coefficient in the upper half-disc energy differential inequality. -/
@[expose]
def boundaryPunctureEnergyConstant (Ω : SymplecticForm V) (B : ℝ) : ℝ :=
  (1 + ‖Ω.toBilinForm.toContinuousBilinearMap‖ * π) * (1 + B) ^ 2

private theorem boundaryPunctureEnergyConstant_nonneg :
    0 ≤ boundaryPunctureEnergyConstant ω M := by
  unfold boundaryPunctureEnergyConstant
  positivity

private theorem boundaryPunctureEnergyConstant_pos (hM : 0 ≤ M) :
    0 < boundaryPunctureEnergyConstant ω M := by
  unfold boundaryPunctureEnergyConstant
  positivity

private theorem two_mul_mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le
    {O : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀.im = 0)
    (hO : IsOpen O) (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
        ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (boundaryPunctureEnergyConstant ω M) * (b * (b * ∫ θ in 0..π,
          ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ b θ) 1‖ ^ 2) +
        a * (a * ∫ θ in 0..π, ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2)) := by
  set S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
  let D := fderivWithin ℝ u {z : ℂ | 0 ≤ z.im}
  have hSc : IsCompact S := by
    have hnorm : Continuous fun z : ℂ ↦ ‖z - x₀‖ := by fun_prop
    exact (isCompact_closedBall x₀ b).of_isClosed_subset
      (isClosed_upper.inter ((isClosed_le continuous_const hnorm).inter
        (isClosed_le hnorm continuous_const))) fun z hz ↦ mem_closedBall_iff_norm.2 hz.2.2
  have hDu : ContinuousOn D S :=
    (boundary_fderivWithin_continuousOn hO (by norm_num) hu).mono
      fun z hz ↦ ⟨hz.1, hSO hz⟩
  have hE : IntegrableOn (fun z ↦ c * ‖D z 1‖ ^ 2) S :=
    (continuousOn_const.mul ((hDu.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact
      hSc
  have harea : IntegrableOn (fun z ↦ ω (D z 1) (D z I)) S :=
    (ω.continuousOn_apply_comp (hDu.clm_apply continuousOn_const)
      (hDu.clm_apply continuousOn_const)).integrableOn_compact hSc
  have hmono := setIntegral_mono_on hE harea hSc.measurableSet fun z hz ↦ by
    change c * ‖D z 1‖ ^ 2 ≤ ω (D z 1) (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I)
    rw [hCR z hz]
    exact htame z hz (D z 1)
  rw [integral_const_mul] at hmono
  let action (r : ℝ) := ∫ θ in 0..π, ω (u (circleMap x₀ r θ))
    (D (circleMap x₀ r θ) (circleMap 0 r θ * I))
  have hStokes : (∫ z in S, ω (D z 1) (D z I)) = (1 / 2 : ℝ) * (action b - action a) := by
    simpa only [hx₀] using symplecticArea_upperHalfAnnulus_eq ω x₀ hO ha hab
      (by simpa only [hx₀] using hSO) (by simpa only [hx₀] using hu) hLω
      (by simpa only [hx₀] using huL)
  let density (r : ℝ) := r * (r * ∫ θ in 0..π, ‖D (circleMap x₀ r θ) 1‖ ^ 2)
  have hdens (r : ℝ) (hr : r ∈ Icc a b) :
      |action r| ≤ boundaryPunctureEnergyConstant ω M * density r := by
    have hr₀ : 0 ≤ r := ha.trans hr.1
    have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ S := by
      refine ⟨?_, circleMap_mem_setOf_le_norm_sub_le ha hr θ⟩
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      simpa [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, hx₀] using
        mul_nonneg hr₀ hs
    have hO' (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ O := hSO (hmem θ hθ)
    have hArc : |action r| ≤ (‖ω.toBilinForm.toContinuousBilinearMap‖ * π) *
        (∫ θ in 0..π, ‖D (circleMap x₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) := by
      simpa only [action, D, hx₀] using
        abs_symplecticAction_upperHalfCircle_le ω hO hr₀ hO'
          (by simpa only [hx₀] using hu) hLω (by simpa only [hx₀] using huL)
    have hAngle := integral_norm_apply_circleMap_sq_le hr₀ Real.pi_pos.le
      (hDu.comp (continuous_circleMap x₀ r).continuousOn hmem)
      (fun θ hθ ↦ hCR _ (hmem θ hθ)) (fun θ hθ ↦ hJ _ (hmem θ hθ))
    have hnonneg : 0 ≤ density r :=
      mul_nonneg hr₀ (mul_nonneg hr₀ (intervalIntegral.integral_nonneg
        Real.pi_pos.le fun _ _ ↦ sq_nonneg _))
    refine (hArc.trans (mul_le_mul_of_nonneg_left hAngle (by positivity))).trans ?_
    simp only [density, boundaryPunctureEnergyConstant] at hnonneg ⊢
    nlinarith [mul_nonneg (sq_nonneg (1 + M)) hnonneg]
  have habs : action b - action a ≤ |action b| + |action a| :=
    (le_abs_self _).trans (abs_sub _ _)
  have hbound := habs.trans (add_le_add (hdens b ⟨hab, le_rfl⟩) (hdens a ⟨le_rfl, hab⟩))
  rw [← mul_add] at hbound
  exact (by linarith [hmono, hStokes] :
    2 * c * (∫ z in S, ‖D z 1‖ ^ 2) ≤ action b - action a).trans hbound

omit [FiniteDimensional ℝ V] in
private theorem hasDerivAt_boundaryEnergy (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 1 u ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
      ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      (r * ∫ θ in 0..π, ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2) r := by
  have hcont := boundary_fderivWithin_continuousOn (isOpen_ball.sdiff isClosed_singleton)
    le_rfl hu
  have hcont' : ContinuousOn (fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) :=
    (hcont.clm_apply (continuousOn_const (c := (1 : ℂ)))).norm.pow 2
  have h := hasDerivAt_upperHalfDiscIntegral
    (f := fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
    (z₀ := x₀) (by simpa only [hx₀] using henergy) (by simpa only [hx₀] using hcont') hr
  simpa only [hx₀, smul_eq_mul] using h

omit [FiniteDimensional ℝ V] in
/-- At some radius `a ∈ (0, r)` the half-disc energy and its boundary density
`a (a ∫₀^π ‖∂ₛu(x₀ + a e^{iθ})‖² dθ)` are both below any `δ > 0`: the energies of small half-discs
tend to zero, and the energy has finite radial derivative. -/
private theorem exists_mem_Ioo_integral_lt_and_mul_lt (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r δ : ℝ} (hr : r ∈ Ioo 0 R) (hδ : 0 < δ) :
    ∃ a ∈ Ioo 0 r,
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ a, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) < δ ∧
      a * (a * ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2) < δ := by
  have hH : MeasurableSet {z : ℂ | 0 ≤ z.im} := isClosed_upper.measurableSet
  -- The energies of small half-discs tend to zero.
  obtain ⟨a₁, ha₁, hsmall⟩ := Metric.tendsto_nhds_nhds.1
    (henergy.tendsto_setIntegral_ball_nhds_zero x₀) δ hδ
  -- Below `a₁` some radius has small boundary density, since the energy is nonnegative.
  obtain ⟨a, ha, hah⟩ := exists_mem_Ioo_mul_lt_of_hasDerivAt (lt_min ha₁ hr.1) hδ
    (fun t ht ↦ hasDerivAt_boundaryEnergy hx₀ hu henergy
      ⟨ht.1, ht.2.trans (min_lt_of_right_lt hr.2)⟩)
    fun t _ ↦ setIntegral_nonneg (hH.inter measurableSet_ball) fun _ _ ↦ sq_nonneg _
  refine ⟨a, ⟨ha.1, ha.2.trans_le (min_le_right _ _)⟩, ?_, hah⟩
  have h := hsmall (x := a) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]; exact ha.2.trans_le (min_le_left _ _))
  -- The half-disc of radius `a < R` is the ball of radius `a` within the half-disc of radius `R`.
  have hset : ball x₀ a ∩ ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) = {z : ℂ | 0 ≤ z.im} ∩ ball x₀ a := by
    rw [inter_left_comm,
      inter_eq_left.2 (ball_subset_ball (ha.2.trans (min_lt_of_right_lt hr.2)).le)]
  rw [Real.dist_eq, sub_zero, Measure.restrict_restrict measurableSet_ball, hset] at h
  exact (le_abs_self _).trans_lt h

omit [FiniteDimensional ℝ V] in
/-- The energy of the half-disc of radius `r` is at most that of the half-disc of radius
`a ∈ (0, r)` plus that of the closed half-annulus between them. -/
private theorem integral_inter_ball_le_add_integral_upperHalfAnnulus
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {a r : ℝ} (har : a ≤ r) (hr : r < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ a, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) +
        ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r},
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 := by
  have hH : MeasurableSet {z : ℂ | 0 ≤ z.im} := isClosed_upper.measurableSet
  have hdiff := setIntegral_sdiff (hH.inter measurableSet_ball)
    (henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hr.le)))
    (inter_subset_inter_right _ (ball_subset_ball har))
  -- The points of the larger half-disc outside the smaller one lie in the half-annulus.
  have hmono := setIntegral_mono_set (μ := volume)
    (s := ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) \ ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ a))
    (t := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r})
    (henergy.mono_set fun z hz ↦ ⟨hz.1, mem_ball_iff_norm.2 (hz.2.2.trans_lt hr)⟩)
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun z hz ↦ ⟨hz.1.1,
      not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, mem_ball_iff_norm.2 h⟩,
      (mem_ball_iff_norm.1 hz.1.2).le⟩)
  linarith

/-- **Boundary control of the energy of a punctured half-disc.** Let `u` solve
`∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a point
`x₀` of the real axis, with derivatives taken within the closed upper half-plane, and map the real
axis into a subspace `L` on which `ω` vanishes. If `u` is uniformly tamed by `ω` with constant `c`,
satisfies `‖J(u)‖ ≤ M` and has finite energy, then for `0 < r < R` twice the taming constant times
the energy of the half-disc of radius `r` is bounded by a multiple of the boundary density
`r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)` of its half-circle. -/
private theorem two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le
    (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (boundaryPunctureEnergyConstant ω M) * (r * (r * ∫ θ in 0..π,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2)) := by
  rcases le_or_gt c 0 with hc | hc
  · -- For `c ≤ 0` the left side is nonpositive and the right side nonnegative.
    have hE : 0 ≤ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hb : 0 ≤ ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
    have hrhs := mul_nonneg (boundaryPunctureEnergyConstant_nonneg (ω := ω) (M := M))
      (mul_nonneg hr.1.le (mul_nonneg hr.1.le hb))
    nlinarith
  have hden : 0 < 2 * c + boundaryPunctureEnergyConstant ω M :=
    add_pos_of_pos_of_nonneg (by positivity) boundaryPunctureEnergyConstant_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Choose a small radius `a` where both the energy and the boundary density are small.
  obtain ⟨a, ha, hEa, hah⟩ := exists_mem_Ioo_integral_lt_and_mul_lt hx₀ (hu.of_le one_le_two)
    henergy hr (div_pos hε hden)
  -- Bound the energy of the half-annulus between `a` and `r` by its two boundary densities.
  have hSsub : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r} ⊆
      {z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) := fun _ hz ↦
    ⟨hz.1, halfAnnulus_subset_puncturedBall ha.1 hr.2 hz.2⟩
  have hannulus := two_mul_mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le (ω := ω)
    ha.1.le ha.2.le hx₀ (isOpen_ball.sdiff isClosed_singleton) (fun z hz ↦ (hSsub hz).2) hu
    (fun z hz ↦ hCR z (hSsub hz)) (fun z hz ↦ htame z (hSsub hz)) (fun z hz ↦ hJ z (hSsub hz))
    hLω huL
  have hsplit := integral_inter_ball_le_add_integral_upperHalfAnnulus henergy ha.2.le hr.2
  have hδε : (2 * c + boundaryPunctureEnergyConstant ω M) *
      (ε / (2 * c + boundaryPunctureEnergyConstant ω M)) = ε :=
    mul_div_cancel₀ _ hden.ne'
  have hsplit' := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ 2 * c by positivity)
  have hEa' := mul_le_mul_of_nonneg_left hEa.le (show 0 ≤ 2 * c by positivity)
  have hah' := mul_le_mul_of_nonneg_left hah.le
    (boundaryPunctureEnergyConstant_nonneg (ω := ω) (M := M))
  nlinarith only [hsplit', hannulus, hEa', hah', hδε]

/-- The half-disc energy satisfies a differential inequality of the form
`2 c E(r) ≤ C r E'(r)` for `0 < r < R`. -/
private theorem mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv
    (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      boundaryPunctureEnergyConstant ω M * r * deriv (fun t ↦
        ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) r := by
  rw [(hasDerivAt_boundaryEnergy hx₀ (hu.of_le one_le_two)
    henergy hr).deriv]
  simpa only [mul_assoc] using
    two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le (ω := ω) hx₀ hu hCR htame hJ
      hLω huL henergy hr

/-- The real-direction energy of a punctured half-disc with an isotropic linear boundary
condition decays at least as a power of its radius. For a positive taming constant, the
exponent is positive. -/
theorem integral_boundaryHalfDisc_energy_le_rpow
    (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) *
        (r / b) ^ (2 * c / (boundaryPunctureEnergyConstant ω M)) := by
  set E : ℝ → ℝ := fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
    ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2
  have hbpos := hr.trans_le hrb
  -- The point `x₀ + b` lies on the real edge of the punctured half-disc, so `M ≥ 0`.
  have hbmem : x₀ + b ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    ⟨by simp [hx₀], by simpa [dist_eq_norm, abs_of_pos hbpos] using hb,
      by simpa using hbpos.ne'⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJ _ hbmem)
  have hden := boundaryPunctureEnergyConstant_pos (ω := ω) hM
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    hasDerivAt_boundaryEnergy hx₀ (hu.of_le one_le_two) henergy ht
  have hmono := monotoneOn_div_rpow_of_mul_le_mul_deriv (f := E)
    (α := 2 * c / boundaryPunctureEnergyConstant ω M)
    (convex_Ioo 0 R) (fun t ht ↦ ht.1) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (interior_subset ht)) fun t ht ↦ by
      have h := mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv (ω := ω) hx₀ hu hCR
        htame hJ hLω huL henergy (interior_subset ht)
      rw [(hd t (interior_subset ht)).deriv] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
  have h := hmono ⟨hr, hrb.trans_lt hb⟩ ⟨hbpos, hb⟩ hrb
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hbpos _)] at h
  simpa only [Real.div_rpow hr.le hbpos.le, ← mul_div_assoc] using
    (le_div_iff₀ (Real.rpow_pos_of_pos hbpos _)).mpr h

/-- **Power decay of a quantity from power decay of an energy.** Suppose `E r ≤ A * r ^ (2 * β)`
for `0 < r < R / 2`, with `β > 0`. Then for every threshold `δ > 0` there are `0 < ε < R / 2`
and `B` such that for `0 < d < ε` the energy `E (2 * d)` is below `δ`, and every `x` with
`d ^ 2 * x ^ 2 ≤ K * E (2 * d)` satisfies `x ≤ √B * d ^ (β - 1)`. This turns energy decay and a
small-energy mean-value inequality on the disc of radius `2 * d` into a pointwise power bound. -/
private theorem exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow {E : ℝ → ℝ} {R A K δ β : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hβ : 0 < β) (hδ : 0 < δ)
    (hpower : ∀ r ∈ Set.Ioo 0 (R / 2), E r ≤ A * r ^ (2 * β)) :
    ∃ ε > 0, ε < R / 2 ∧ ∃ B, ∀ d ∈ Set.Ioo 0 ε, E (2 * d) < δ ∧
      ∀ x, d ^ 2 * x ^ 2 ≤ K * E (2 * d) → x ≤ √B * d ^ (β - 1) := by
  -- Choose a radius on which the energy bound at the doubled radius is below `δ`.
  have ht : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
  have hlim : Tendsto (fun r : ℝ ↦ A * (2 * r) ^ (2 * β)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : 2 * β ≠ 0)] using
      (ht.rpow_const_nhds_zero (by positivity : 0 < 2 * β)).const_mul A
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨min η (R / 4), lt_min hη (by positivity), (min_le_right _ _).trans_lt (by linarith),
    K * A * 2 ^ (2 * β), fun d hd ↦ ?_⟩
  have hpow := hpower (2 * d) ⟨by linarith [hd.1], by linarith [hd.2.trans_le (min_le_right _ _)]⟩
  have hsmall : A * (2 * d) ^ (2 * β) < δ := hηbound (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd.1]
    exact hd.2.trans_le (min_le_left _ _))
  refine ⟨hpow.trans_lt hsmall, fun x hx ↦ Real.le_sqrt_mul_rpow_sub_one_of_sq_le hd.1 ?_⟩
  have h := hx.trans (mul_le_mul_of_nonneg_left hpow hK)
  rw [Real.mul_rpow (by norm_num) hd.1.le] at h
  linarith

variable {W K : Set V}

/-- Bound the energy of all small half-discs about a boundary puncture by a fixed power, using one
reference radius. -/
private theorem exists_energy_power_bound_inter_ball
    (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ A ≥ 0, ∀ r ∈ Ioo 0 (R / 2),
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
        A * r ^ (2 * c / (boundaryPunctureEnergyConstant ω M)) := by
  let b := R / 2
  let α := 2 * c / (boundaryPunctureEnergyConstant ω M)
  let E := ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2
  refine ⟨E / b ^ α, by dsimp [E, b]; positivity, fun r hr ↦ ?_⟩
  have h := integral_boundaryHalfDisc_energy_le_rpow (ω := ω) hx₀ hu hCR htame hJ hLω
    huL henergy (b := b) hr.1 hr.2.le (by dsimp [b]; linarith)
  rw [Real.div_rpow hr.1.le (half_pos hR).le] at h
  simpa only [b, α, E, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

omit [FiniteDimensional ℝ V] in
/-- The point `x₀ + R / 2` lies on the real edge of the punctured half-disc, so a bound `M` on the
norm of the target structure there is nonnegative. -/
private theorem nonneg_of_forall_norm_le (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hbound : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg _).trans (hbound (x₀ + ((R / 2 : ℝ) : ℂ))
    ⟨by simp [hx₀], by simpa [dist_eq_norm, abs_of_pos hR] using half_lt_self hR,
      by simpa using (half_pos hR).ne'⟩)

/-- The power bound for the derivative in the real direction `∂ₛu`, from the power decay of the
energy and the small-energy mean-value inequality. -/
private theorem exists_pos_norm_fderivWithin_one_le_rpow
    (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hbound : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ ε > 0, ε < R ∧ ∃ B, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ ε \ {x₀}),
      ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ≤
        √B * ‖z - x₀‖ ^ (c / boundaryPunctureEnergyConstant ω M - 1) := by
  have hM : 0 ≤ M := nonneg_of_forall_norm_le hx₀ hR hbound
  -- Normalize the energy power bound, then choose a radius below the mean-value threshold.
  let β := c / (boundaryPunctureEnergyConstant ω M)
  have hβ : 0 < β := div_pos hc (boundaryPunctureEnergyConstant_pos hM)
  have hα : 2 * c / (boundaryPunctureEnergyConstant ω M) = 2 * β := by dsimp [β]; ring
  obtain ⟨A, _, hpower⟩ := exists_energy_power_bound_inter_ball hx₀ hR
    (hu.of_le (by norm_num)) hCR htame hbound hLω huL henergy
  obtain ⟨δ, hδ, hmean⟩ := exists_pos_sq_norm_fderivWithin_one_le_energy hW hJ hK hKW hJsq
    L.isClosed_of_finiteDimensional hJL hx₀ hu hCR huL huK henergy
  obtain ⟨ε, hε, hεR, B, hB⟩ := exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow
    (E := fun r ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
    (K := 512 / π) hR (by positivity) hβ hδ (by simpa only [hα] using hpower)
  refine ⟨ε, hε, by linarith, B, fun z hz ↦ ?_⟩
  have hd : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2)
  have hdε : ‖z - x₀‖ < ε := by simpa only [mem_ball, dist_eq_norm] using hz.2.1
  -- The mean-value estimate on a half-disc avoiding the puncture converts energy decay into
  -- derivative decay.
  obtain ⟨hsmallE, hreal⟩ := hB _ ⟨hd, hdε⟩
  exact hreal _ (hmean z
    ⟨hz.1, by simpa only [mem_ball, dist_eq_norm] using hdε.trans hεR, hz.2.2⟩ hsmallE)

/-- **Pointwise decay of the derivative at a boundary puncture.** The derivative within the closed
upper half-plane of a finite-energy pseudoholomorphic half-disc with Lagrangian boundary values,
as in the module docstring, has a power bound `‖du(z)‖ ≤ C |z - x₀| ^ (c / C - 1)` near
the puncture, with exponent strictly greater than `-1`. Both the radius and the bound are uniform
in the direction of approach. The value of the curve at the puncture is unrestricted. -/
theorem exists_boundary_fderivWithin_power_bound
    (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hbound : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ ε > 0, ε < R ∧ ∃ C > 0, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ ε \ {x₀}),
      ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖ ≤
        C * ‖z - x₀‖ ^ (c / boundaryPunctureEnergyConstant ω M - 1) := by
  have hM : 0 ≤ M := nonneg_of_forall_norm_le hx₀ hR hbound
  obtain ⟨ε, hε, hεR, B, hB⟩ := exists_pos_norm_fderivWithin_one_le_rpow hc hR hW hJ hK hKW
    hJsq hJL hLω hx₀ hu hCR huL huK htame hbound henergy
  refine ⟨ε, hε, hεR, (1 + M) * (√B + 1), by positivity, fun z hz ↦ ?_⟩
  have hzR : z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    ⟨hz.1, ball_subset_ball hεR.le hz.2.1, hz.2.2⟩
  have hd : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2)
  -- The Cauchy--Riemann equation controls the full differential by its real-direction part.
  calc
    _ ≤ (1 + M) * (√B * ‖z - x₀‖ ^ (c / (boundaryPunctureEnergyConstant ω M) - 1)) :=
      (fderivWithin ℝ u {z | 0 ≤ z.im} z).norm_le_of_apply_I_eq (hCR z hzR) (hbound z hzR) (hB z hz)
    _ ≤ (1 + M) * (√B + 1) * ‖z - x₀‖ ^ (c / (boundaryPunctureEnergyConstant ω M) - 1) := by
      nlinarith [Real.rpow_pos_of_pos hd (c / (boundaryPunctureEnergyConstant ω M) - 1)]

section Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Finite radial length from a power bound on the derivative.** Let the open radius
`t ↦ a + t • v`, `0 < t < ε`, in a unit direction `v` lie in `s`, and let `u` be differentiable
within `s` at the points of `s` in the punctured ball `B_ε(a) \ {a}`. If the derivative within `s`
there satisfies `‖du(z)‖ ≤ C ‖z - a‖ ^ (β - 1)` with `β > 0`, then the speed of `u` along the
radius is integrable on `(0, ε)`. For `s = univ` this is the interior case. -/
private theorem integrableOn_deriv_radial_of_norm_fderivWithin_le_rpow
    {s : Set E} {u : E → F} {a v : E} {ε C β : ℝ} (hβ : 0 < β) (hv : ‖v‖ = 1)
    (hs : MapsTo (fun t : ℝ ↦ a + t • v) (Ioo 0 ε) s)
    (hu : ∀ z ∈ s ∩ (ball a ε \ {a}), DifferentiableWithinAt ℝ u s z)
    (hC : ∀ z ∈ s ∩ (ball a ε \ {a}), ‖fderivWithin ℝ u s z‖ ≤ C * ‖z - a‖ ^ (β - 1)) :
    IntegrableOn (deriv fun t : ℝ ↦ u (a + t • v)) (Ioo 0 ε) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp [Ioo_eq_empty_of_le hε]
  have hnorm (t : ℝ) (ht : 0 < t) : ‖a + t • v - a‖ = t := by
    simp [norm_smul, hv, Real.norm_of_nonneg ht.le]
  have hmem (t : ℝ) (ht : t ∈ Ioo 0 ε) : a + t • v ∈ s ∩ (ball a ε \ {a}) := by
    refine ⟨hs ht, ?_, ?_⟩
    · simpa only [mem_ball, dist_eq_norm, hnorm t ht.1] using ht.2
    · exact sub_ne_zero.mp (norm_pos_iff.mp (by rw [hnorm t ht.1]; exact ht.1))
  -- Along the radius, the derivative is that of `u` within `s`, in the direction `v`.
  have heq (t : ℝ) (ht : t ∈ Ioo 0 ε) :
      deriv (fun t : ℝ ↦ u (a + t • v)) t = fderivWithin ℝ u s (a + t • v) v := by
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add a
    exact (((hu _ (hmem t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hline.hasDerivWithinAt
      hs).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)).deriv
  have hpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (β - 1)) (Ioo 0 ε) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mpr (by linarith)).const_mul C
  refine hpow.mono' (aestronglyMeasurable_deriv _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [heq t ht]
  calc
    ‖fderivWithin ℝ u s (a + t • v) v‖ ≤ ‖fderivWithin ℝ u s (a + t • v)‖ := by
      simpa only [hv, mul_one] using (fderivWithin ℝ u s (a + t • v)).le_opNorm v
    _ ≤ C * t ^ (β - 1) := by simpa only [hnorm t ht.1] using hC _ (hmem t ht)

end Radial

/-- Near the puncture the velocity is integrable along every radius in the closed upper
half-plane. A common radius works for all directions. -/
private theorem exists_pos_integrableOn_deriv_radial_inter
    (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hbound : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ ε > 0, ε < R ∧ ∀ v : ℂ, 0 ≤ v.im → ‖v‖ = 1 →
      IntegrableOn (deriv (fun t : ℝ ↦ u (x₀ + t • v))) (Ioo 0 ε) := by
  obtain ⟨ε, hε, hεR, C, _, hC⟩ := exists_boundary_fderivWithin_power_bound (ω := ω)
    hc hR hW hJ hK hKW hJsq hJL hLω hx₀ hu hCR huL huK htame hbound henergy
  have hM : 0 ≤ M := nonneg_of_forall_norm_le hx₀ hR hbound
  refine ⟨ε, hε, hεR, fun v hvim hv ↦ integrableOn_deriv_radial_of_norm_fderivWithin_le_rpow
    (C := C) (β := c / boundaryPunctureEnergyConstant ω M)
    (div_pos hc (boundaryPunctureEnergyConstant_pos hM)) hv (fun t ht ↦ ?_) (fun z hz ↦ ?_) hC⟩
  · -- The open radius `t ↦ x₀ + t • v`, `t > 0`, stays in the closed upper half-plane.
    simpa [hx₀] using mul_nonneg ht.1.le hvim
  · have hzR : z ∈ ball x₀ R \ {x₀} := ⟨ball_subset_ball hεR.le hz.2.1, hz.2.2⟩
    exact (differentiableWithinAt_inter ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hzR)).1
      ((hu.differentiableOn (by norm_num)) z ⟨hz.1, hzR⟩)

section MetricLimit

variable {E F : Type*} [PseudoMetricSpace F]

/-- Convergence along any path in `s` meeting every small sphere about a point, and vanishing
diameters of the bounded images of the parts of those spheres inside `s`, imply convergence at the
point within `s`. No continuity of the map, the path, or value at the point is required. -/
private theorem tendsto_nhdsWithin_diff_of_tendsto_comp_of_tendsto_diam_image_inter_sphere
    [MetricSpace E] {u : E → F} {s : Set E} {a : E} {c : ℝ → E} {q : F}
    (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ s ∩ sphere a t)
    (hr : Tendsto (fun t ↦ u (c t)) (𝓝[>] 0) (𝓝 q))
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsBounded (u '' (s ∩ sphere a t)))
    (hd : Tendsto (fun t ↦ diam (u '' (s ∩ sphere a t))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (𝓝[s \ {a}] a) (𝓝 q) := by
  have hρ : Tendsto (dist · a) (𝓝[s \ {a}] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.dist continuous_const).tendsto' a 0 (dist_self a)),
      eventually_mem_nhdsWithin.mono fun _ hx ↦ dist_pos.mpr hx.2⟩
  refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    (by simpa using (hd.comp hρ).add ((tendsto_iff_dist_tendsto_zero.mp hr).comp hρ))
  filter_upwards [self_mem_nhdsWithin, hρ.eventually hb, hρ.eventually hc] with x hxs hx hcx
  exact (dist_triangle _ _ _).trans <| add_le_add_left (dist_le_diam_of_mem hx
    (mem_image_of_mem u ⟨hxs.1, mem_sphere.mpr rfl⟩) (mem_image_of_mem u hcx)) _

end MetricLimit

open Classical in
/-- A finite-energy pseudoholomorphic half-disc in the flat boundary model has a limit in
`K ∩ L` at its boundary puncture. Filling the puncture with that value gives a continuous map
on the full half-disc with image in `K`. The symplectic form is constant and tames the
variable structure along the curve. -/
theorem exists_continuousOn_update_boundaryHalfDisc_of_finite_energy
    (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫ = 0)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ K ∩ (L : Set V), Tendsto u (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      MapsTo (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) K := by
  have hL : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  obtain ⟨ε, hε, hεR, hrad⟩ := exists_pos_integrableOn_deriv_radial_inter (ω := ω) hc hR
    hW hJ hK hKW hJsq hJL hLω hx₀ hu hCR huL huK htame (fun z hz ↦ hM _ (huK hz)) henergy
  let ray (t : ℝ) := x₀ + (t : ℂ)
  have hrayH : MapsTo ray univ {z : ℂ | 0 ≤ z.im} := fun t _ ↦ by simp [ray, hx₀]
  have hray (t : ℝ) (ht : t ∈ Ioo 0 R) : ray t ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    ⟨hrayH (mem_univ t), by simpa [ray, mem_ball, dist_eq_norm, abs_of_pos ht.1] using ht.2,
      by simpa [ray] using ht.1.ne'⟩
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 ε) : DifferentiableAt ℝ (u ∘ ray) t := by
    have hp := hray t ⟨ht.1, ht.2.trans hεR⟩
    have hu' := (differentiableWithinAt_inter
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hp.2)).1
      (hu.differentiableOn (by norm_num) _ hp)
    have hd : Differentiable ℝ ray := Complex.ofRealCLM.differentiable.const_add x₀
    exact (hu'.comp t (hd t).differentiableWithinAt hrayH).differentiableAt univ_mem
  have hrad' : IntegrableOn (deriv (u ∘ ray)) (Ioo 0 ε) := by
    simpa only [Function.comp_def, ray, Complex.real_smul, mul_one] using
      hrad (1 : ℂ) (by simp) (by simp)
  obtain ⟨q, hq⟩ := exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo hε
    (fun t ht ↦ (hdiff t ht).hasDerivAt) hrad'
  have hdiam := tendsto_diam_image_inter_sphere_nhdsGT_zero hW hJ hK hKW hJsq hL hJL hx₀
    hR hu hCR huL huK henergy
  have hbounded : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsBounded (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere x₀ t)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    refine hK.isBounded.subset (image_subset_iff.mpr fun z hz ↦ huK ⟨hz.1,
      sphere_subset_ball ht.2 hz.2, ?_⟩)
    rintro rfl
    exact ht.1.ne (by simpa using hz.2)
  have hlim : Tendsto u (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) :=
    tendsto_nhdsWithin_diff_of_tendsto_comp_of_tendsto_diam_image_inter_sphere
      (c := ray) (eventually_mem_nhdsWithin.mono fun t ht ↦
        ⟨hrayH (mem_univ t), by
          simp [ray, abs_of_pos (mem_Ioi.1 ht)]⟩)
      hq hbounded hdiam
  have hqK : q ∈ K := hK.isClosed.mem_of_tendsto hq
    (eventually_of_mem (Ioo_mem_nhdsGT hR) fun t ht ↦ huK (hray t ht))
  have hqL : q ∈ (L : Set V) := hL.mem_of_tendsto hq
    (eventually_of_mem (Ioo_mem_nhdsGT hR) fun t ht ↦ huL _ (hray t ht).2
      (by simp [ray, hx₀]))
  refine ⟨q, ⟨hqK, hqL⟩, hlim, continuousOn_update_iff.2 ⟨?_, fun _ ↦ ?_⟩, ?_⟩
  · rw [inter_sdiff_assoc]
    exact hu.continuousOn
  · exact hlim.mono_left (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
  · intro z hz
    rcases eq_or_ne z x₀ with rfl | hne
    · simpa using hqK
    · simpa [Function.update_of_ne hne] using huK ⟨hz.1, hz.2, hne⟩

/-- An energy Euler inequality and a small-energy gradient bound imply a limit at the
boundary puncture. The statement uses an arbitrary real energy function on the source radii,
so it also applies to symplectic area after embedding a curved target. -/
theorem exists_tendsto_boundaryPuncture_of_energy_euler
    {f : ℂ → V} {E : ℝ → ℝ} {α B δ : ℝ}
    (hx₀ : x₀.im = 0) (hR : 0 < R) (hα : 0 < α) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 1 f ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hE : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ E r ∧ α * E r ≤ r * deriv E r)
    (hgrad : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ (R / 2) \ {x₀}),
      E (2 * ‖z - x₀‖) < δ →
        ‖z - x₀‖ ^ 2 * ‖fderivWithin ℝ f {z | 0 ≤ z.im} z‖ ^ 2 ≤ B * E (2 * ‖z - x₀‖)) :
    ∃ q, Tendsto f (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) := by
  let H : Set ℂ := {z | 0 ≤ z.im}
  let D := fderivWithin ℝ f H
  let β := α / 2
  have hβ : 0 < β := half_pos hα
  have hαβ : 2 * β = α := by dsimp [β]; ring
  have hmono :=
    monotoneOn_div_rpow_of_mul_le_mul_deriv (f := E) (α := α) (convex_Ioo 0 R)
      (fun t ht ↦ ht.1) (fun t ht ↦ (hE t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE t (interior_subset ht)).1.hasDerivAt)
      (fun t ht ↦ (hE t (interior_subset ht)).2)
  have hpower (r : ℝ) (hr : r ∈ Ioo 0 (R / 2)) :
      E r ≤ (E (R / 2) / (R / 2) ^ α) * r ^ (2 * β) := by
    have h := hmono ⟨hr.1, hr.2.trans (half_lt_self hR)⟩
      ⟨half_pos hR, half_lt_self hR⟩ hr.2.le
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hr.1 _)] at h
    simpa only [hαβ] using h
  obtain ⟨r, hr, hrR, A, hA⟩ :=
    exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow hR hB hβ hδ hpower
  have hD (z : ℂ) (hz : z ∈ H ∩ (ball x₀ r \ {x₀})) :
      ‖D z‖ ≤ √A * ‖z - x₀‖ ^ (β - 1) := by
    have hd : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2)
    obtain ⟨hs, hg⟩ := hA _ ⟨hd, mem_ball_iff_norm.mp hz.2.1⟩
    exact hg _ (hgrad z ⟨hz.1, ball_subset_ball hrR.le hz.2.1, hz.2.2⟩ hs)
  have hdiff (z : ℂ) (hz : z ∈ H ∩ (ball x₀ R \ {x₀})) : DifferentiableWithinAt ℝ f H z :=
    (differentiableWithinAt_inter ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz.2)).1
      (hf.differentiableOn_one z hz)
  let ray (t : ℝ) := x₀ + (t : ℂ)
  have hrayH : MapsTo ray univ H := fun t _ ↦ by simp [ray, H, hx₀]
  have hray (t : ℝ) (ht : t ∈ Ioo 0 R) : ray t ∈ H ∩ (ball x₀ R \ {x₀}) :=
    ⟨hrayH (mem_univ t), by simpa [ray, mem_ball, dist_eq_norm, abs_of_pos ht.1] using ht.2,
      by simpa [ray] using ht.1.ne'⟩
  have hi : IntegrableOn (deriv (f ∘ ray)) (Ioo 0 r) := by
    simpa only [ray, Function.comp_def, Complex.real_smul, mul_one] using
      integrableOn_deriv_radial_of_norm_fderivWithin_le_rpow (v := (1 : ℂ)) hβ norm_one
        (by simpa only [ray, Complex.real_smul, mul_one] using hrayH.mono_left (subset_univ _))
        (fun z hz ↦ hdiff z ⟨hz.1, ball_subset_ball
          (hrR.trans (half_lt_self hR)).le hz.2.1, hz.2.2⟩) hD
  obtain ⟨q, hq⟩ := exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo hr
    (fun t ht ↦ by
      have hline : Differentiable ℝ ray := Complex.ofRealCLM.differentiable.const_add x₀
      exact (((hdiff _ (hray t ⟨ht.1, ht.2.trans (hrR.trans (half_lt_self hR))⟩)).comp t
        (hline t).differentiableWithinAt hrayH).differentiableAt univ_mem).hasDerivAt) hi
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z - x₀‖) (𝓝[H \ {x₀}] x₀) (𝓝 0) :=
    (((continuous_id.sub continuous_const).norm).tendsto' _ _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun z ↦ ‖z - x₀‖ * ‖D z‖) (𝓝[H \ {x₀}] x₀) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
      (by simpa using (hnorm.rpow_const_nhds_zero hβ).const_mul (√A))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x₀ hr)] with z hz hzR
    have hd : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    calc
      _ ≤ ‖z - x₀‖ * (√A * ‖z - x₀‖ ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left (hD z ⟨hz.1, hzR, hz.2⟩) (norm_nonneg _)
      _ = √A * ‖z - x₀‖ ^ β := by
        rw [Real.rpow_sub_one hd.ne']
        field_simp
  have hdiam := tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto hx₀
    (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x₀ hR)]
        with z hz hzR
      exact hdiff z ⟨hz.1, hzR, hz.2⟩) hlim
  have hbounded : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsBounded (f '' (H ∩ sphere x₀ t)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    have hsub : H ∩ sphere x₀ t ⊆ H ∩ (ball x₀ R \ {x₀}) := by
      intro z hz
      refine ⟨hz.1, sphere_subset_ball ht.2 hz.2, ?_⟩
      rintro rfl
      exact ht.1.ne (by simpa using hz.2)
    have hclosed : IsClosed H := isClosed_le continuous_const Complex.continuous_im
    exact (((isCompact_sphere x₀ t).inter_left hclosed).image_of_continuousOn
      (hf.continuousOn.mono hsub)).isBounded
  exact ⟨q, tendsto_nhdsWithin_diff_of_tendsto_comp_of_tendsto_diam_image_inter_sphere
    (c := ray) (eventually_mem_nhdsWithin.mono fun t ht ↦
      ⟨hrayH (mem_univ t), by simp [ray, abs_of_pos (mem_Ioi.1 ht)]⟩) hq hbounded hdiam⟩

end JainFirst
