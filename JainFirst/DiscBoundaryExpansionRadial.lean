module

public import JainFirst.DiscBoundaryExpansionCircle
import all JainFirst.DiscBoundaryExpansion
import all JainFirst.DiscBoundaryExpansionCircle
import Mathlib.Tactic

/-! The explicit expansion map preserves radii and is continuous away from its punctures. -/

public noncomputable section

open Complex Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The expansion associated to boundary angles and a constant final rotation. -/
def radialMap {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (((β - (∑ i, (1 - z /
    Complex.exp ((a i : ℂ) * Complex.I)).arg) / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_radialMap {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) (z : ℂ) :
    ‖radialMap a β z‖ = ‖z‖ := by
  rw [radialMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] theorem radialMap_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) :
    radialMap a β 0 = 0 := by
  simp [radialMap]

/-- Vectors toward a removed unit-circle point stay in the right open half-plane. -/
theorem one_sub_div_mem_slitPlane {z p : ℂ} (hp : ‖p‖ = 1)
    (hz : ‖z‖ ≤ 1) (hne : z ≠ p) : 1 - z / p ∈ Complex.slitPlane := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hq : ‖z / p‖ ≤ 1 := by simpa [norm_div, hp] using hz
  have hqr : (z / p).re < 1 := by
    by_contra! h
    have hre : (z / p).re = 1 := le_antisymm ((Complex.re_le_norm _).trans hq) h
    have him : (z / p).im = 0 := by
      have hs := Complex.sq_norm_sub_sq_re (z / p)
      rw [hre] at hs
      nlinarith [norm_nonneg (z / p), sq_nonneg (z / p).im]
    have he : z / p = 1 := Complex.ext (by simpa using hre) (by simpa using him)
    exact hne ((div_eq_one_iff_eq hp0).mp he)
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Joint continuity holds at every point of the closed disc other than a puncture. -/
theorem continuousAt_radialMap {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : ∀ i, z ≠ Complex.exp ((a i : ℂ) * Complex.I)) :
    ContinuousAt (radialMap a β) z := by
  have hi (i : Fin (n + 1)) : ContinuousAt
      (fun w : ℂ ↦ (1 - w / Complex.exp ((a i : ℂ) * Complex.I)).arg) z := by
    have hinner : ContinuousAt (fun w : ℂ ↦ 1 - w /
        Complex.exp ((a i : ℂ) * Complex.I)) z := by fun_prop
    exact ContinuousAt.comp (f := fun w : ℂ ↦ 1 - w /
      Complex.exp ((a i : ℂ) * Complex.I)) (x := z)
      (Complex.continuousAt_arg (one_sub_div_mem_slitPlane (by simp) hz (hne i))) hinner
  have hs : ContinuousAt (fun w : ℂ ↦ ∑ i, (1 - w /
      Complex.exp ((a i : ℂ) * Complex.I)).arg) z :=
    by fun_prop
  exact continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub (hs.div_const _))).mul_const _))

theorem radialMap_point {n : ℕ} (a : Fin (n + 1) → ℝ) (β r t : ℝ) :
    radialMap a β (point r t) = point r (β + angleMap a r t) := by
  have hi (i : Fin (n + 1)) : point r t / Complex.exp ((a i : ℂ) * Complex.I) =
      point r (t - a i) := by
    simp only [point, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    ring
  simp only [radialMap, hi]
  change point r t * Complex.exp (((β - (∑ i, punctureArg r (t - a i)) /
    (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I) = _
  unfold point angleMap
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- On each interior circle the map is the already constructed circle homeomorphism,
followed by the fixed rotation. -/
theorem radialMap_circle_coordinate {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (x : AddCircle (2 * Real.pi)) :
    radialMap a β ((r : ℂ) * (AddCircle.homeomorphCircle' x : ℂ)) =
      ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) *
        (AddCircle.homeomorphCircle' (circleHomeomorph a hr hr₁ x) : ℂ) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [AddCircle.homeomorphCircle'_apply_mk]
  change radialMap a β (point r t) = _
  rw [radialMap_point, circleHomeomorph_apply, circleAngleMap_coe,
    AddCircle.homeomorphCircle'_apply_mk]
  simp only [point, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem radialMap_injOn_openDisc {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) :
    InjOn (radialMap a β) {z : ℂ | ‖z‖ < 1} := by
  intro z hz w hw he
  have hn : ‖z‖ = ‖w‖ := by
    simpa only [norm_radialMap] using congrArg norm he
  by_cases hz0 : z = 0
  · subst z
    have hw0 : w = 0 := norm_eq_zero.mp (by simpa using hn.symm)
    exact hw0.symm
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hr₁ : ‖z‖ < 1 := hz
  let u : AddCircle (2 * Real.pi) := (z.arg : AddCircle (2 * Real.pi))
  let v : AddCircle (2 * Real.pi) := (w.arg : AddCircle (2 * Real.pi))
  have hu : (‖z‖ : ℂ) * (AddCircle.homeomorphCircle' u : ℂ) = z := by
    simpa only [u, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp] using
      Complex.norm_mul_exp_arg_mul_I z
  have hv : (‖z‖ : ℂ) * (AddCircle.homeomorphCircle' v : ℂ) = w := by
    rw [hn]
    simpa only [v, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp] using
      Complex.norm_mul_exp_arg_mul_I w
  rw [← hu, ← hv, radialMap_circle_coordinate a β hr hr₁,
    radialMap_circle_coordinate a β hr hr₁] at he
  have hc : (‖z‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz0) (Complex.exp_ne_zero _)
  have he' := mul_left_cancel₀ hc he
  have huv : u = v := (circleHomeomorph a hr hr₁).injective
    (AddCircle.homeomorphCircle'.injective (Subtype.ext he'))
  rw [← hu, ← hv, huv]

theorem radialMap_surjOn_openDisc {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) :
    SurjOn (radialMap a β) {z : ℂ | ‖z‖ < 1} {z : ℂ | ‖z‖ < 1} := by
  intro z hz
  let h := circleHomeomorph a (norm_nonneg z) hz
  let v : AddCircle (2 * Real.pi) := ((z.arg - β : ℝ) : AddCircle (2 * Real.pi))
  let x := h.symm v
  refine ⟨(‖z‖ : ℂ) * (AddCircle.homeomorphCircle' x : ℂ), ?_, ?_⟩
  · simpa only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), Circle.norm_coe, mul_one] using hz
  · rw [radialMap_circle_coordinate a β (norm_nonneg z) hz]
    change ((‖z‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) *
      (AddCircle.homeomorphCircle' (h (h.symm v)) : ℂ) = z
    rw [h.apply_symm_apply]
    simp only [v, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show (β : ℂ) * Complex.I + ((z.arg - β : ℝ) : ℂ) * Complex.I =
      (z.arg : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The explicit map is a bijection of the open unit disc. -/
theorem radialMap_bijOn_openDisc {n : ℕ} (a : Fin (n + 1) → ℝ) (β : ℝ) :
    BijOn (radialMap a β) {z : ℂ | ‖z‖ < 1} {z : ℂ | ‖z‖ < 1} :=
  ⟨fun z hz ↦ by simpa only [mem_ofPred_eq, norm_radialMap] using hz,
    radialMap_injOn_openDisc a β, radialMap_surjOn_openDisc a β⟩

end JainFirst.DiscBoundaryExpansion
