module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Actual smooth angle functions for the trine chart

The two angle corrections are single arctangents. Their mixed derivatives
coincide explicitly, which proves closedness of the normal graph without
appealing to an independently constructed tangent bundle of the trine.
-/

namespace JainFirst.Pairwise.TrineAngles

noncomputable section

open scoped ContDiff

def A (r s : ℝ) : ℝ := -(1 / 2) + r * (r + s)
def C (r s : ℝ) : ℝ := -(1 / 2) + s * (r + s)
def discriminant (r s : ℝ) : ℝ := 3 / 4 - r ^ 2 - r * s - s ^ 2
def B (r s : ℝ) : ℝ := Real.sqrt (discriminant r s)
def X (r s : ℝ) : ℝ := -Real.pi / 6 - Real.arctan (A r s / B r s)
def Y (r s : ℝ) : ℝ := Real.pi / 6 + Real.arctan (C r s / B r s)
def domain : Set (ℝ × ℝ) := {z | 0 < discriminant z.1 z.2}

theorem domain_bounds {r s : ℝ} (h : 0 < discriminant r s) :
    r ^ 2 < 1 ∧ s ^ 2 < 1 ∧ (r + s) ^ 2 < 1 := by
  dsimp [discriminant] at h
  constructor
  · nlinarith [sq_nonneg (r + 2 * s)]
  constructor
  · nlinarith [sq_nonneg (2 * r + s)]
  · nlinarith [sq_nonneg (r - s)]

theorem B_pos {r s : ℝ} (h : 0 < discriminant r s) : 0 < B r s :=
  Real.sqrt_pos.mpr h

theorem B_sq {r s : ℝ} (h : 0 < discriminant r s) :
    B r s ^ 2 = discriminant r s := Real.sq_sqrt h.le

theorem norm_identities (r s : ℝ) :
    A r s ^ 2 + discriminant r s = (1 - r ^ 2) * (1 - (r + s) ^ 2) ∧
    C r s ^ 2 + discriminant r s = (1 - s ^ 2) * (1 - (r + s) ^ 2) := by
  dsimp [A, C, discriminant]
  constructor <;> ring

theorem cross_numerators (r s : ℝ) :
    2 * r * discriminant r s + A r s * (r + 2 * s) = (1 - r ^ 2) * (r - s) ∧
    2 * s * discriminant r s + C r s * (2 * r + s) = (1 - s ^ 2) * (s - r) := by
  dsimp [A, C, discriminant]
  constructor <;> ring

theorem X_even (r s : ℝ) : X (-r) (-s) = X r s := by
  have ha : A (-r) (-s) = A r s := by dsimp [A]; ring
  have hd : discriminant (-r) (-s) = discriminant r s := by
    dsimp [discriminant]; ring
  simp [X, B, ha, hd]

theorem Y_even (r s : ℝ) : Y (-r) (-s) = Y r s := by
  have hc : C (-r) (-s) = C r s := by dsimp [C]; ring
  have hd : discriminant (-r) (-s) = discriminant r s := by
    dsimp [discriminant]; ring
  simp [Y, B, hc, hd]

theorem contDiffAt_X {z : ℝ × ℝ} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ X w.1 w.2) z := by
  have hd : discriminant z.1 z.2 ≠ 0 := ne_of_gt hz
  have hb : B z.1 z.2 ≠ 0 := ne_of_gt (B_pos hz)
  have hA : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ A w.1 w.2) z := by
    dsimp [A]; fun_prop
  have hB : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ B w.1 w.2) z := by
    have hD : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ discriminant w.1 w.2) z := by
      dsimp [discriminant]; fun_prop
    exact hD.sqrt hd
  exact contDiffAt_const.sub ((hA.div hB hb).arctan)

theorem contDiffAt_Y {z : ℝ × ℝ} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Y w.1 w.2) z := by
  have hd : discriminant z.1 z.2 ≠ 0 := ne_of_gt hz
  have hb : B z.1 z.2 ≠ 0 := ne_of_gt (B_pos hz)
  have hC : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ C w.1 w.2) z := by
    dsimp [C]; fun_prop
  have hB : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ B w.1 w.2) z := by
    have hD : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ discriminant w.1 w.2) z := by
      dsimp [discriminant]; fun_prop
    exact hD.sqrt hd
  exact contDiffAt_const.add ((hC.div hB hb).arctan)

theorem contDiffOn_X : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X z.1 z.2) domain :=
  fun _ hz ↦ (contDiffAt_X hz).contDiffWithinAt

theorem contDiffOn_Y : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ Y z.1 z.2) domain :=
  fun _ hz ↦ (contDiffAt_Y hz).contDiffWithinAt

theorem hasDerivAt_arctan_quotient {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) (hga : g a ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan (f t / g t))
      ((f' * g a - f a * g') / (f a ^ 2 + g a ^ 2)) a := by
  have hn : f a ^ 2 + g a ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hga, sq_nonneg (f a)]
  have hr : 1 + (f a / g a) ^ 2 ≠ 0 := by positivity
  convert (hf.div hg hga).arctan using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem hasDerivAt_A_s (r s : ℝ) : HasDerivAt (A r) r s := by
  convert (hasDerivAt_const s (-(1 / 2 : ℝ))).add
    ((hasDerivAt_const s r).mul ((hasDerivAt_const s r).add (hasDerivAt_id s))) using 1
  · funext t; rfl
  · simp

theorem hasDerivAt_C_r (r s : ℝ) : HasDerivAt (fun t ↦ C t s) s r := by
  convert (hasDerivAt_const r (-(1 / 2 : ℝ))).add
    ((hasDerivAt_const r s).mul ((hasDerivAt_id r).add (hasDerivAt_const r s))) using 1
  · funext t; rfl
  · simp

theorem hasDerivAt_discriminant_s (r s : ℝ) :
    HasDerivAt (discriminant r) (-r - 2 * s) s := by
  convert ((hasDerivAt_const s (3 / 4 - r ^ 2)).sub
    ((hasDerivAt_const s r).mul (hasDerivAt_id s))).sub ((hasDerivAt_id s).pow 2) using 1
  · funext t; rfl
  · dsimp; ring

theorem hasDerivAt_discriminant_r (r s : ℝ) :
    HasDerivAt (fun t ↦ discriminant t s) (-2 * r - s) r := by
  convert (((hasDerivAt_const r (3 / 4 : ℝ)).sub ((hasDerivAt_id r).pow 2)).sub
    ((hasDerivAt_id r).mul (hasDerivAt_const r s))).sub (hasDerivAt_const r (s ^ 2)) using 1
  · funext t; rfl
  · dsimp; ring

theorem hasDerivAt_X_s {r s : ℝ} (h : 0 < discriminant r s) :
    HasDerivAt (X r) ((s - r) / (2 * B r s * (1 - (r + s) ^ 2))) s := by
  have hb : B r s ≠ 0 := ne_of_gt (B_pos h)
  have hnorm := (norm_identities r s).1
  have hsq := B_sq h
  have hr : 1 - r ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds h).1)
  have hR : 1 - (r + s) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds h).2.2)
  have hdB : HasDerivAt (B r) ((-r - 2 * s) / (2 * B r s)) s :=
    (hasDerivAt_discriminant_s r s).sqrt (ne_of_gt h)
  have hd := (hasDerivAt_const s (-Real.pi / 6)).sub
    (hasDerivAt_arctan_quotient (hasDerivAt_A_s r s) hdB hb)
  convert hd using 1
  · funext t; rfl
  · rw [hsq, hnorm]
    have hnum := (cross_numerators r s).1
    field_simp
    rw [hsq]
    nlinarith [hnum]

theorem hasDerivAt_Y_r {r s : ℝ} (h : 0 < discriminant r s) :
    HasDerivAt (fun t ↦ Y t s) ((s - r) / (2 * B r s * (1 - (r + s) ^ 2))) r := by
  have hb : B r s ≠ 0 := ne_of_gt (B_pos h)
  have hnorm := (norm_identities r s).2
  have hsq := B_sq h
  have hs : 1 - s ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds h).2.1)
  have hR : 1 - (r + s) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds h).2.2)
  have hdB : HasDerivAt (fun t ↦ B t s) ((-2 * r - s) / (2 * B r s)) r :=
    (hasDerivAt_discriminant_r r s).sqrt (ne_of_gt h)
  have hd := (hasDerivAt_const r (Real.pi / 6)).add
    (hasDerivAt_arctan_quotient (hasDerivAt_C_r r s) hdB hb)
  convert hd using 1
  · funext t; rfl
  · rw [hsq, hnorm]
    have hnum := (cross_numerators r s).2
    field_simp
    rw [hsq]
    nlinarith [hnum]

theorem mixed_derivatives_eq {r s : ℝ} (h : 0 < discriminant r s) :
    deriv (X r) s = deriv (fun t ↦ Y t s) r := by
  rw [(hasDerivAt_X_s h).deriv, (hasDerivAt_Y_r h).deriv]

theorem angles_at_origin : X 0 0 = 0 ∧ Y 0 0 = 0 := by
  have hb : B 0 0 = Real.sqrt 3 / 2 := by
    norm_num [B, discriminant, Real.sqrt_div]
  have ha : A 0 0 / B 0 0 = -(Real.sqrt 3)⁻¹ := by
    rw [hb]
    norm_num [A]
    ring
  have hc : C 0 0 / B 0 0 = -(Real.sqrt 3)⁻¹ := ha
  simp [X, Y, ha, hc, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  ring

/-- Actual sine/cosine values, fixing the branch of the angle. -/
theorem upper_phase (a b : ℝ) (hb : 0 < b) :
    Real.cos (Real.pi / 2 - Real.arctan (a / b)) = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sin (Real.pi / 2 - Real.arctan (a / b)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hs : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [show 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  have hn : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    nlinarith [sq_pos_of_pos hb, sq_nonneg a]
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_arctan, Real.cos_arctan, hs]
  constructor <;> field_simp <;> ring

theorem lower_phase (a b : ℝ) (hb : 0 < b) :
    Real.cos (-Real.pi / 2 + Real.arctan (a / b)) = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sin (-Real.pi / 2 + Real.arctan (a / b)) = -b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have he : -Real.pi / 2 + Real.arctan (a / b) = -(Real.pi / 2 - Real.arctan (a / b)) := by ring
  rw [he, Real.cos_neg, Real.sin_neg, (upper_phase a b hb).1, (upper_phase a b hb).2]
  exact ⟨rfl, by ring⟩

/-- The first angle correction describes the actual positive-imaginary branch. -/
theorem X_phase {r s : ℝ} (h : 0 < discriminant r s) :
    Real.cos (2 * Real.pi / 3 + X r s) = A r s / Real.sqrt (A r s ^ 2 + B r s ^ 2) ∧
    Real.sin (2 * Real.pi / 3 + X r s) = B r s / Real.sqrt (A r s ^ 2 + B r s ^ 2) := by
  have he : 2 * Real.pi / 3 + X r s = Real.pi / 2 - Real.arctan (A r s / B r s) := by
    dsimp [X]; ring
  rw [he]
  exact upper_phase _ _ (B_pos h)

/-- The second branch uses the representative -2*pi/3 of the third equatorial angle. -/
theorem Y_phase {r s : ℝ} (h : 0 < discriminant r s) :
    Real.cos (-2 * Real.pi / 3 + Y r s) = C r s / Real.sqrt (C r s ^ 2 + B r s ^ 2) ∧
    Real.sin (-2 * Real.pi / 3 + Y r s) = -B r s / Real.sqrt (C r s ^ 2 + B r s ^ 2) := by
  have he : -2 * Real.pi / 3 + Y r s = -Real.pi / 2 + Real.arctan (C r s / B r s) := by
    dsimp [Y]; ring
  rw [he]
  exact lower_phase _ _ (B_pos h)

/-- The phase formula is the actual horizontal component of the radical trine chart. -/
theorem X_horizontal {r s : ℝ} (h : 0 < discriminant r s) :
    Real.sqrt (1 - r ^ 2) * Real.cos (2 * Real.pi / 3 + X r s) =
      A r s / Real.sqrt (1 - (r + s) ^ 2) ∧
    Real.sqrt (1 - r ^ 2) * Real.sin (2 * Real.pi / 3 + X r s) =
      B r s / Real.sqrt (1 - (r + s) ^ 2) := by
  have hr : 0 < 1 - r ^ 2 := sub_pos.mpr (domain_bounds h).1
  have hR : 0 < 1 - (r + s) ^ 2 := sub_pos.mpr (domain_bounds h).2.2
  have hfactor : Real.sqrt (A r s ^ 2 + B r s ^ 2) =
      Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - (r + s) ^ 2) := by
    rw [B_sq h, (norm_identities r s).1, Real.sqrt_mul hr.le]
  have hr0 : Real.sqrt (1 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hR0 : Real.sqrt (1 - (r + s) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  rw [(X_phase h).1, (X_phase h).2, hfactor]
  constructor <;> field_simp

theorem Y_horizontal {r s : ℝ} (h : 0 < discriminant r s) :
    Real.sqrt (1 - s ^ 2) * Real.cos (-2 * Real.pi / 3 + Y r s) =
      C r s / Real.sqrt (1 - (r + s) ^ 2) ∧
    Real.sqrt (1 - s ^ 2) * Real.sin (-2 * Real.pi / 3 + Y r s) =
      -B r s / Real.sqrt (1 - (r + s) ^ 2) := by
  have hs : 0 < 1 - s ^ 2 := sub_pos.mpr (domain_bounds h).2.1
  have hR : 0 < 1 - (r + s) ^ 2 := sub_pos.mpr (domain_bounds h).2.2
  have hfactor : Real.sqrt (C r s ^ 2 + B r s ^ 2) =
      Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - (r + s) ^ 2) := by
    rw [B_sq h, (norm_identities r s).2, Real.sqrt_mul hs.le]
  have hs0 : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hR0 : Real.sqrt (1 - (r + s) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  rw [(Y_phase h).1, (Y_phase h).2, hfactor]
  constructor <;> field_simp

end
end JainFirst.Pairwise.TrineAngles
