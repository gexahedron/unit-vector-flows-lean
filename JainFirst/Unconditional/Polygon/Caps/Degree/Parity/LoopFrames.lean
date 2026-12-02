module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.CircleParam

/-!
# A continuous frame of the glued loop of GZ, cut at the output puncture

Along the circle from `ζ₀` (`t ∈ [0, 1]`, point `ζ₀ e^{2πit}`, half-plane coordinate `W = gzHalfW t = -cot (πt)`), the
planes `gzPlanes` of the glued loop (`CircleParam.lean`) pass through five regions, cut at the times
`t_c < t_a < t₁ < t_b < t_d` (`t_k = gzTau W_k`, `gzTau w = 1/2 + arctan w / π`):

| `t`            | planes                        | moving factor                     |
|----------------|-------------------------------|-----------------------------------|
| `[0, t_c]`     | `γo.plane x`, `x ∈ [0, ∞)`    | output cap path, forward          |
| `[t_c, t_a]`   | `σ₀.plane s`, `s ↑ -2 … 2`    | side `t = 0`, forward             |
| `[t_a, t_b]`   | `γi.plane x`, `x ↑` (`0` at `ζ₁`) | input cap path, forward       |
| `[t_b, t_d]`   | `σ₁.plane s`, `s ↓ 2 … -2`    | side `t = 1`, BACKWARD            |
| `[t_d, 1]`     | `γo.plane x`, `x ∈ (-∞, 0]`   | output cap path, forward          |

The frame `gzFrame t = γo.frame (a₄ t) ∘ (σ₁.frame (b₃ t) ∘ σ₁.frameInv 1) ∘ γi.frame (a₂ t) ∘ σ₀.frame (b₁ t) ∘
γo.frame (a₀ t)` uses the five parameters CLAMPED to their regions (each parameter is a continuous function of `t` on its
closed region), so it is continuous on all of `ℝ`, `J`-linear and invertible, and

* `map_gzFrame`: `Λ₁.map (gzFrame t) = gzPlanes … (ζ₀ e^{2πit})` for `t ∈ [0, 1]`;
* `gzFrame_one`: `gzFrame 1 = gzFrame 0 ∘ gzMono`, `gzMono = σ₁.frameInv 1 ∘ γi.frame 1 ∘ σ₀.frame 1 ∘ γo.frame 1`, which
  maps `Λ₁` onto itself (`map_gzMono`).

So the loop is `σ₀` forward, `γi` forward, `σ₁` backward, `γo` forward (closing at `ζ₀`), as claimed in
`research/agents/cap_degree/STATE.md` §8.2.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

/-! ### The parameter `t` and its inverse -/

/-- The half-plane coordinate `-cot (πt)` of the point `ζ₀ e^{2πit}`. -/
@[expose] def gzHalfW (t : ℝ) : ℝ := -(Real.cos (Real.pi * t) / Real.sin (Real.pi * t))

/-- The inverse `1/2 + arctan w / π` of `gzHalfW` on `(0, 1)`. -/
@[expose] def gzTau (w : ℝ) : ℝ := 1 / 2 + Real.arctan w / Real.pi

theorem gzTau_mem (w : ℝ) : gzTau w ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.arctan_lt_pi_div_two w
  have h2 := Real.neg_pi_div_two_lt_arctan w
  have hπ := Real.pi_pos
  constructor
  · rw [gzTau]
    have : -(1 / 2 : ℝ) < Real.arctan w / Real.pi := by
      rw [lt_div_iff₀ hπ]
      linarith
    linarith
  · rw [gzTau]
    have : Real.arctan w / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    linarith

theorem gzTau_strictMono : StrictMono gzTau := fun a b hab ↦ by
  have h := Real.arctan_strictMono hab
  unfold gzTau
  have : Real.arctan a / Real.pi < Real.arctan b / Real.pi := div_lt_div_of_pos_right h Real.pi_pos
  linarith

theorem gzW_gzTau (w : ℝ) : gzHalfW (gzTau w) = w := by
  have hπ := Real.pi_ne_zero
  have hx : Real.pi * gzTau w = Real.arctan w + Real.pi / 2 := by
    unfold gzTau
    field_simp
    ring
  rw [gzHalfW, hx, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_div, neg_neg,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

theorem gzTau_gzW {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : gzTau (gzHalfW t) = t := by
  have hπ := Real.pi_pos
  set a := Real.pi * t - Real.pi / 2 with ha
  have hpt : Real.pi * t = a + Real.pi / 2 := by rw [ha]; ring
  have h1 : -(Real.pi / 2) < a := by rw [ha]; nlinarith [ht.1]
  have h2 : a < Real.pi / 2 := by rw [ha]; nlinarith [ht.2]
  have hw : gzHalfW t = Real.tan a := by
    rw [gzHalfW, hpt, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_div, neg_neg,
      Real.tan_eq_sin_div_cos]
  rw [gzTau, hw, Real.arctan_tan h1 h2, ha]
  field_simp
  ring

theorem le_gzTau_iff {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ≤ gzTau w ↔ gzHalfW t ≤ w := by
  conv_lhs => rw [← gzTau_gzW ht]
  exact gzTau_strictMono.le_iff_le

theorem lt_gzTau_iff {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t < gzTau w ↔ gzHalfW t < w := by
  conv_lhs => rw [← gzTau_gzW ht]
  exact gzTau_strictMono.lt_iff_lt

theorem gzTau_le_iff {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : gzTau w ≤ t ↔ w ≤ gzHalfW t := by
  conv_lhs => rw [← gzTau_gzW ht]
  exact gzTau_strictMono.le_iff_le

theorem gzTau_lt_iff {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : gzTau w < t ↔ w < gzHalfW t := by
  conv_lhs => rw [← gzTau_gzW ht]
  exact gzTau_strictMono.lt_iff_lt

theorem sin_pi_mul_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
    (by nlinarith [Real.pi_pos, ht.2])

/-! ### Clamping -/

/-- `t` clamped to `[a, b]`. -/
@[expose] def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

theorem clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clampIcc_of_mem {a b t : ℝ} (h : t ∈ Icc a b) : clampIcc a b t = t := by
  rw [clampIcc, min_eq_right h.2, max_eq_right h.1]

theorem clampIcc_of_le {a b t : ℝ} (hab : a ≤ b) (h : t ≤ a) : clampIcc a b t = a := by
  rw [clampIcc, min_eq_right (h.trans hab), max_eq_left h]

theorem clampIcc_of_ge {a b t : ℝ} (hab : a ≤ b) (h : b ≤ t) : clampIcc a b t = b := by
  rw [clampIcc, min_eq_left h, max_eq_right hab]

theorem continuous_comp_clampIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Continuous fun t ↦ f (clampIcc a b t) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clampIcc_mem hab)

/-! ### The junction times and the parameter functions -/

section Param

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- `t_c`: the time of `W_c` (`s = -2` on the side `t = 0`). -/
abbrev gzTc : ℝ := gzTau (gzWc R)
/-- `t_a`: the time of `W_a` (`s = 2` on the side `t = 0`). -/
abbrev gzTa : ℝ := gzTau (gzWa R)
/-- `t_b`: the time of `W_b` (`s = 2` on the side `t = 1`). -/
abbrev gzTb : ℝ := gzTau (gzWb R)
/-- `t_d`: the time of `W_d` (`s = -2` on the side `t = 1`). -/
abbrev gzTd : ℝ := gzTau (gzWd R)

theorem gzTc_pos : 0 < gzTc R := (gzTau_mem _).1
theorem gzTc_lt_gzTa : gzTc R < gzTa R := gzTau_strictMono (gzWc_lt_gzWa R)
theorem gzTa_lt_gzTb : gzTa R < gzTb R :=
  gzTau_strictMono ((gzWa_lt_gzC R).trans (gzC_lt_gzWb R))
theorem gzTb_lt_gzTd : gzTb R < gzTd R := gzTau_strictMono (gzWb_lt_gzWd R)
theorem gzTd_lt_one : gzTd R < 1 := (gzTau_mem _).2

/-- `sin (π t)`. -/
@[expose] def gzS (t : ℝ) : ℝ := Real.sin (Real.pi * t)

/-- `cos (π t) + c₁ sin (π t) = sin (π t) (c₁ - W)`. -/
@[expose] def gzD (t : ℝ) : ℝ := Real.cos (Real.pi * t) + gzC R * Real.sin (Real.pi * t)

theorem gzD_eq {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) : gzD R t = gzS t * (gzC R - gzHalfW t) := by
  rw [gzD, gzS, gzHalfW]
  field_simp
  ring

theorem gzD_zero : gzD R 0 = 1 := by simp [gzD]

theorem gzD_one : gzD R 1 = -1 := by simp [gzD]

theorem gzS_zero : gzS 0 = 0 := by simp [gzS]

theorem gzS_one : gzS 1 = 0 := by simp [gzS]

theorem gzD_pos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (gzTau (gzC R))) : 0 < gzD R t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, gzD_zero]
    exact one_pos
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hpos, ht.2.trans (gzTau_mem _).2⟩
    have hs := sin_pi_mul_pos ht'
    rw [gzD_eq R hs.ne', gzS]
    exact mul_pos hs (sub_pos.2 ((lt_gzTau_iff ht').1 ht.2))

theorem gzD_neg {t : ℝ} (ht : t ∈ Ioc (gzTau (gzC R)) 1) : gzD R t < 0 := by
  rcases eq_or_lt_of_le ht.2 with h1 | hlt
  · rw [h1, gzD_one]
    exact neg_one_lt_zero
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨(gzTau_mem _).1.trans ht.1, hlt⟩
    have hs := sin_pi_mul_pos ht'
    rw [gzD_eq R hs.ne', gzS]
    exact mul_neg_of_pos_of_neg hs (sub_neg.2 ((gzTau_lt_iff ht').1 ht.1))

/-- The output cap coordinate in the parameter `t` (continuous through `ζ₀`). -/
@[expose] def gzOutT (L' t : ℝ) : ℝ := Real.exp (Real.pi * L') * R.output * gzS t / gzD R t

/-- The strip coordinate `s` in the parameter `t`. -/
@[expose] def gzDepthT (t : ℝ) : ℝ := -Real.log (-gzD R t / (gzR R * gzS t)) / Real.pi

/-- The input cap coordinate in the parameter `t`. -/
@[expose] def gzInT (L t : ℝ) : ℝ := -(Real.exp (Real.pi * L) * gzD R t / (gzR R * gzS t))

theorem gzW_sub_gzC {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) :
    gzHalfW t - gzC R = -(gzD R t / gzS t) := by
  rw [gzD_eq R hs]
  field_simp [show gzS t ≠ 0 from hs]
  ring

theorem gzOutT_eq (L' : ℝ) {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) (hD : gzD R t ≠ 0) :
    gzOutT R L' t = gzOut R L' (gzHalfW t) := by
  rw [gzOutT, gzOut, gzW_sub_gzC R hs]
  field_simp [show gzS t ≠ 0 from hs]

theorem gzDepthT_eq {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) : gzDepthT R t = gzDepth R (gzHalfW t) := by
  rw [gzDepthT, gzDepth, gzW_sub_gzC R hs]
  congr 3
  field_simp [show gzS t ≠ 0 from hs]

theorem gzInT_eq (L : ℝ) {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) : gzInT R L t = gzIn R L (gzHalfW t) := by
  rw [gzInT, gzIn, gzW_sub_gzC R hs]
  have hr := (gzR_pos R).ne'
  field_simp [show gzS t ≠ 0 from hs]

theorem gzOutT_zero (L' : ℝ) : gzOutT R L' 0 = 0 := by simp [gzOutT, gzS_zero]

theorem gzOutT_one (L' : ℝ) : gzOutT R L' 1 = 0 := by simp [gzOutT, gzS_one]

theorem continuous_gzS : Continuous gzS := Real.continuous_sin.comp (continuous_const.mul continuous_id)

theorem continuous_gzD : Continuous (gzD R) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
    (continuous_const.mul continuous_gzS)

theorem continuousOn_gzOutT (L' : ℝ) {s : Set ℝ} (hs : ∀ t ∈ s, gzD R t ≠ 0) :
    ContinuousOn (gzOutT R L') s :=
  ((continuous_const.mul continuous_gzS).continuousOn).div (continuous_gzD R).continuousOn hs

theorem continuousOn_gzInT (L : ℝ) {s : Set ℝ} (hs : ∀ t ∈ s, gzS t ≠ 0) :
    ContinuousOn (gzInT R L) s :=
  (((continuous_const.mul (continuous_gzD R)).continuousOn).div
    (continuous_const.mul continuous_gzS).continuousOn fun t ht ↦
      mul_ne_zero (gzR_pos R).ne' (hs t ht)).neg

theorem continuousOn_gzDepthT {s : Set ℝ} (hs : ∀ t ∈ s, gzS t ≠ 0 ∧ gzD R t ≠ 0) :
    ContinuousOn (gzDepthT R) s := by
  have h1 : ContinuousOn (fun t ↦ -gzD R t / (gzR R * gzS t)) s :=
    ((continuous_gzD R).neg.continuousOn).div (continuous_const.mul continuous_gzS).continuousOn
      fun t ht ↦ mul_ne_zero (gzR_pos R).ne' (hs t ht).1
  have h2 : ContinuousOn (fun t ↦ Real.log (-gzD R t / (gzR R * gzS t))) s :=
    h1.log fun t ht ↦ div_ne_zero (neg_ne_zero.2 (hs t ht).2)
      (mul_ne_zero (gzR_pos R).ne' (hs t ht).1)
  exact h2.neg.div_const _

theorem mem_Ioo_of_mem_Icc_inner {t a b : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Icc a b) :
    t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩

/-- The parameter of the output cap path near the start (`[0, t_c]`). -/
@[expose] def gzA0 (L' t : ℝ) : ℝ := gzOutT R L' (clampIcc 0 (gzTc R) t)
/-- The parameter of `σ₀` (`[t_c, t_a]`). -/
@[expose] def gzB1 (t : ℝ) : ℝ := gzDepthT R (clampIcc (gzTc R) (gzTa R) t)
/-- The parameter of `γi` (`[t_a, t_b]`). -/
@[expose] def gzA2 (L t : ℝ) : ℝ := gzInT R L (clampIcc (gzTa R) (gzTb R) t)
/-- The parameter of `σ₁` (`[t_b, t_d]`). -/
@[expose] def gzB3 (t : ℝ) : ℝ := gzDepthT R (clampIcc (gzTb R) (gzTd R) t)
/-- The parameter of the output cap path near the end (`[t_d, 1]`). -/
@[expose] def gzA4 (L' t : ℝ) : ℝ := gzOutT R L' (clampIcc (gzTd R) 1 t)

theorem gzTc_lt_gzT1 : gzTc R < gzTau (gzC R) :=
  gzTau_strictMono ((gzWc_lt_gzWa R).trans (gzWa_lt_gzC R))
theorem gzTa_lt_gzT1 : gzTa R < gzTau (gzC R) := gzTau_strictMono (gzWa_lt_gzC R)
theorem gzT1_lt_gzTb : gzTau (gzC R) < gzTb R := gzTau_strictMono (gzC_lt_gzWb R)
theorem gzT1_lt_gzTd : gzTau (gzC R) < gzTd R :=
  gzTau_strictMono ((gzC_lt_gzWb R).trans (gzWb_lt_gzWd R))

theorem continuous_gzA0 (L' : ℝ) : Continuous (gzA0 R L') :=
  continuous_comp_clampIcc (gzTc_pos R).le (continuousOn_gzOutT R L' fun _ ht ↦
    (gzD_pos R ⟨ht.1, ht.2.trans_lt (gzTc_lt_gzT1 R)⟩).ne')

theorem continuous_gzB1 : Continuous (gzB1 R) := by
  refine continuous_comp_clampIcc (gzTc_lt_gzTa R).le (continuousOn_gzDepthT R fun t ht ↦ ?_)
  have ht' := mem_Ioo_of_mem_Icc_inner (gzTc_pos R)
    ((gzTa_lt_gzTb R).trans ((gzTb_lt_gzTd R).trans (gzTd_lt_one R))) ht
  exact ⟨(sin_pi_mul_pos ht').ne', (gzD_pos R ⟨ht'.1.le, ht.2.trans_lt (gzTa_lt_gzT1 R)⟩).ne'⟩

theorem continuous_gzA2 (L : ℝ) : Continuous (gzA2 R L) := by
  refine continuous_comp_clampIcc (gzTa_lt_gzTb R).le (continuousOn_gzInT R L fun t ht ↦ ?_)
  exact (sin_pi_mul_pos (mem_Ioo_of_mem_Icc_inner ((gzTc_pos R).trans (gzTc_lt_gzTa R))
    ((gzTb_lt_gzTd R).trans (gzTd_lt_one R)) ht)).ne'

theorem continuous_gzB3 : Continuous (gzB3 R) := by
  refine continuous_comp_clampIcc (gzTb_lt_gzTd R).le (continuousOn_gzDepthT R fun t ht ↦ ?_)
  have ht' := mem_Ioo_of_mem_Icc_inner
    ((gzTc_pos R).trans ((gzTc_lt_gzTa R).trans (gzTa_lt_gzTb R))) (gzTd_lt_one R) ht
  exact ⟨(sin_pi_mul_pos ht').ne', (gzD_neg R ⟨(gzT1_lt_gzTb R).trans_le ht.1, ht'.2.le⟩).ne⟩

theorem continuous_gzA4 (L' : ℝ) : Continuous (gzA4 R L') :=
  continuous_comp_clampIcc (gzTd_lt_one R).le (continuousOn_gzOutT R L' fun _ ht ↦
    (gzD_neg R ⟨(gzT1_lt_gzTd R).trans_le ht.1, ht.2⟩).ne)

/-! #### Values of the parameters at the junctions -/

theorem sin_gzTau_ne_zero (w : ℝ) : Real.sin (Real.pi * gzTau w) ≠ 0 :=
  (sin_pi_mul_pos (gzTau_mem w)).ne'

theorem gzOutT_gzTc (L' : ℝ) : gzOutT R L' (gzTc R) = gzOut R L' (gzWc R) := by
  rw [gzOutT_eq R L' (sin_gzTau_ne_zero _) (gzD_pos R ⟨(gzTc_pos R).le, gzTc_lt_gzT1 R⟩).ne',
    gzW_gzTau]

theorem gzOutT_gzTd (L' : ℝ) : gzOutT R L' (gzTd R) = gzOut R L' (gzWd R) := by
  rw [gzOutT_eq R L' (sin_gzTau_ne_zero _) (gzD_neg R ⟨gzT1_lt_gzTd R, (gzTd_lt_one R).le⟩).ne,
    gzW_gzTau]

theorem gzDepthT_gzTau (w : ℝ) : gzDepthT R (gzTau w) = gzDepth R w := by
  rw [gzDepthT_eq R (sin_gzTau_ne_zero _), gzW_gzTau]

theorem gzInT_gzTau (L w : ℝ) : gzInT R L (gzTau w) = gzIn R L w := by
  rw [gzInT_eq R L (sin_gzTau_ne_zero _), gzW_gzTau]

end Param

/-! ### The frame -/

section CapPathLemmas

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
  (γ : CapPath Ω J Λs Λe)

theorem capPath_frame_comp_frameInv (x : ℝ) :
    γ.frame x ∘L γ.frameInv x = ContinuousLinearMap.id ℝ V := by
  ext v
  exact γ.frame_inv x v

theorem capPath_frameInv_complexLinear (x : ℝ) (v : V) : γ.frameInv x (J v) = J (γ.frameInv x v) := by
  apply γ.frame_injective x
  rw [γ.frame_inv, γ.complexLinear, γ.frame_inv]

theorem capPath_frameInv_injective (x : ℝ) : Function.Injective (γ.frameInv x) := fun v w h ↦ by
  rw [← γ.frame_inv x v, h, γ.frame_inv]

theorem capPath_map_frameInv_one : Λe.map (γ.frameInv 1 : V →ₗ[ℝ] V) = Λs := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ Λs.map (γ.frame 1 : V →ₗ[ℝ] V) := by rw [γ.map_one]; exact hw
    obtain ⟨u, hu, rfl⟩ := hw'
    change γ.frameInv 1 (γ.frame 1 u) ∈ Λs
    rw [γ.inv_frame]
    exact hu
  · intro hv
    have h : γ.frame 1 v ∈ Λs.map (γ.frame 1 : V →ₗ[ℝ] V) := ⟨v, hv, rfl⟩
    rw [γ.map_one] at h
    exact ⟨γ.frame 1 v, h, γ.inv_frame 1 v⟩

theorem capPath_endMap_symm_apply (w : Λe) : (γ.endMap.symm w : V) = γ.frameInv 1 w := by
  obtain ⟨u, hu, hw⟩ : (w : V) ∈ Λs.map (γ.frame 1 : V →ₗ[ℝ] V) := by rw [γ.map_one]; exact w.2
  have hu' : γ.frameInv 1 w = u := by
    rw [← hw]
    exact γ.inv_frame 1 u
  have h : γ.endMap.symm w = ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    rw [CapPath.endMap_apply]
    exact hw.symm
  rw [h, hu']

/-- Complex-linear (commuting with `J`). -/
@[expose] def JComm (J : AlmostComplexStructure V) (f : V →L[ℝ] V) : Prop := ∀ v, f (J v) = J (f v)

theorem jComm_comp {f g : V →L[ℝ] V} (hf : JComm J f) (hg : JComm J g) : JComm J (f ∘L g) :=
  fun v ↦ by rw [ContinuousLinearMap.comp_apply, hg, hf]; rfl

theorem map_clm_comp (f g : V →L[ℝ] V) (p : Submodule ℝ V) :
    p.map ((f ∘L g : V →L[ℝ] V) : V →ₗ[ℝ] V) = (p.map (g : V →ₗ[ℝ] V)).map (f : V →ₗ[ℝ] V) := by
  rw [← Submodule.map_comp]
  rfl

end CapPathLemmas

section Frame

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
  (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
  (σ₁ : CapPath Ω J Λ₁ Λ₁') (L L' : ℝ)

/-- **The frame of the glued loop cut at `ζ₀`**, from the base plane `Λ₁`. -/
@[expose] def gzFrame (t : ℝ) : V →L[ℝ] V :=
  γo.frame (gzA4 R L' t) ∘L ((σ₁.frame (gzB3 R t) ∘L σ₁.frameInv 1) ∘L
    (γi.frame (gzA2 R L t) ∘L (σ₀.frame (gzB1 R t) ∘L γo.frame (gzA0 R L' t))))

/-- **The monodromy of the frame**: `σ₁⁻¹ ∘ γi ∘ σ₀ ∘ γo` at the end parameters. -/
@[expose] def gzMono : V →L[ℝ] V :=
  σ₁.frameInv 1 ∘L (γi.frame 1 ∘L (σ₀.frame 1 ∘L γo.frame 1))

theorem continuous_gzFrame : Continuous (gzFrame R γi γo σ₀ σ₁ L L') := by
  unfold gzFrame
  exact (γo.smooth.continuous.comp (continuous_gzA4 R L')).clm_comp
    (((σ₁.smooth.continuous.comp (continuous_gzB3 R)).clm_comp continuous_const).clm_comp
      ((γi.smooth.continuous.comp (continuous_gzA2 R L)).clm_comp
        ((σ₀.smooth.continuous.comp (continuous_gzB1 R)).clm_comp
          (γo.smooth.continuous.comp (continuous_gzA0 R L')))))

theorem gzFrame_complexLinear (t : ℝ) (v : V) :
    gzFrame R γi γo σ₀ σ₁ L L' t (J v) = J (gzFrame R γi γo σ₀ σ₁ L L' t v) :=
  jComm_comp (γo.complexLinear _) (jComm_comp (jComm_comp (σ₁.complexLinear _)
    (capPath_frameInv_complexLinear σ₁ 1)) (jComm_comp (γi.complexLinear _)
      (jComm_comp (σ₀.complexLinear _) (γo.complexLinear _)))) v

theorem gzFrame_injective (t : ℝ) : Function.Injective (gzFrame R γi γo σ₀ σ₁ L L' t) := by
  intro v w h
  simp only [gzFrame, ContinuousLinearMap.comp_apply] at h
  exact γo.frame_injective _ (σ₀.frame_injective _ (γi.frame_injective _
    (capPath_frameInv_injective σ₁ _ (σ₁.frame_injective _ (γo.frame_injective _ h)))))

theorem gzMono_complexLinear (v : V) : gzMono γi γo σ₀ σ₁ (J v) = J (gzMono γi γo σ₀ σ₁ v) :=
  jComm_comp (capPath_frameInv_complexLinear σ₁ 1) (jComm_comp (γi.complexLinear _)
    (jComm_comp (σ₀.complexLinear _) (γo.complexLinear _))) v

theorem map_gzMono : Λ₁.map (gzMono γi γo σ₀ σ₁ : V →ₗ[ℝ] V) = Λ₁ := by
  rw [gzMono, map_clm_comp, map_clm_comp, map_clm_comp, γo.map_one, σ₀.map_one, γi.map_one,
    capPath_map_frameInv_one]

variable {R γi γo σ₀ σ₁ L L'}

/-! #### The frame on the five regions -/

theorem gzFrame_out0 (hL : 2 ≤ L) (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc 0 (gzTc R)) :
    gzFrame R γi γo σ₀ σ₁ L L' t = γo.frame (gzOutT R L' t) := by
  have hta := ht.2.trans (gzTc_lt_gzTa R).le
  have htb := hta.trans (gzTa_lt_gzTb R).le
  have htd := htb.trans (gzTb_lt_gzTd R).le
  rw [gzFrame, gzA4, clampIcc_of_le (gzTd_lt_one R).le htd, gzOutT_gzTd,
    γo.left _ (gzOut_gzWd_le R hL'), gzB3, clampIcc_of_le (gzTb_lt_gzTd R).le htb, gzDepthT_gzTau,
    gzDepth_gzWb, σ₁.right _ one_le_two, capPath_frame_comp_frameInv σ₁, gzA2,
    clampIcc_of_le (gzTa_lt_gzTb R).le hta, gzInT_gzTau, γi.left _ (gzIn_gzWa_le R hL), gzB1,
    clampIcc_of_le (gzTc_lt_gzTa R).le ht.2, gzDepthT_gzTau, gzDepth_gzWc, σ₀.left _ (by norm_num),
    gzA0, clampIcc_of_mem ht]
  simp only [ContinuousLinearMap.id_comp]

theorem gzFrame_side0 (hL : 2 ≤ L) (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc (gzTc R) (gzTa R)) :
    gzFrame R γi γo σ₀ σ₁ L L' t = σ₀.frame (gzDepthT R t) ∘L γo.frame 1 := by
  have htb := ht.2.trans (gzTa_lt_gzTb R).le
  have htd := htb.trans (gzTb_lt_gzTd R).le
  rw [gzFrame, gzA4, clampIcc_of_le (gzTd_lt_one R).le htd, gzOutT_gzTd,
    γo.left _ (gzOut_gzWd_le R hL'), gzB3, clampIcc_of_le (gzTb_lt_gzTd R).le htb, gzDepthT_gzTau,
    gzDepth_gzWb, σ₁.right _ one_le_two, capPath_frame_comp_frameInv σ₁, gzA2,
    clampIcc_of_le (gzTa_lt_gzTb R).le ht.2, gzInT_gzTau, γi.left _ (gzIn_gzWa_le R hL), gzB1,
    clampIcc_of_mem ht, gzA0, clampIcc_of_ge (gzTc_pos R).le ht.1, gzOutT_gzTc,
    γo.right _ (one_le_gzOut_gzWc R hL')]
  simp only [ContinuousLinearMap.id_comp]

theorem gzFrame_input (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc (gzTa R) (gzTb R)) :
    gzFrame R γi γo σ₀ σ₁ L L' t = γi.frame (gzInT R L t) ∘L (σ₀.frame 1 ∘L γo.frame 1) := by
  have htd := ht.2.trans (gzTb_lt_gzTd R).le
  have htc := (gzTc_lt_gzTa R).le.trans ht.1
  rw [gzFrame, gzA4, clampIcc_of_le (gzTd_lt_one R).le htd, gzOutT_gzTd,
    γo.left _ (gzOut_gzWd_le R hL'), gzB3, clampIcc_of_le (gzTb_lt_gzTd R).le ht.2, gzDepthT_gzTau,
    gzDepth_gzWb, σ₁.right _ one_le_two, capPath_frame_comp_frameInv σ₁, gzA2, clampIcc_of_mem ht, gzB1,
    clampIcc_of_ge (gzTc_lt_gzTa R).le ht.1, gzDepthT_gzTau, gzDepth_gzWa, σ₀.right _ one_le_two,
    gzA0, clampIcc_of_ge (gzTc_pos R).le htc, gzOutT_gzTc, γo.right _ (one_le_gzOut_gzWc R hL')]
  simp only [ContinuousLinearMap.id_comp]

theorem gzFrame_side1 (hL : 2 ≤ L) (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc (gzTb R) (gzTd R)) :
    gzFrame R γi γo σ₀ σ₁ L L' t = σ₁.frame (gzDepthT R t) ∘L gzMono γi γo σ₀ σ₁ := by
  have hta := (gzTa_lt_gzTb R).le.trans ht.1
  have htc := (gzTc_lt_gzTa R).le.trans hta
  rw [gzFrame, gzA4, clampIcc_of_le (gzTd_lt_one R).le ht.2, gzOutT_gzTd,
    γo.left _ (gzOut_gzWd_le R hL'), gzB3, clampIcc_of_mem ht, gzA2,
    clampIcc_of_ge (gzTa_lt_gzTb R).le ht.1, gzInT_gzTau, γi.right _ (one_le_gzIn_gzWb R hL), gzB1,
    clampIcc_of_ge (gzTc_lt_gzTa R).le hta, gzDepthT_gzTau, gzDepth_gzWa, σ₀.right _ one_le_two,
    gzA0, clampIcc_of_ge (gzTc_pos R).le htc, gzOutT_gzTc, γo.right _ (one_le_gzOut_gzWc R hL'),
    gzMono]
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]

theorem gzFrame_out1 (hL : 2 ≤ L) (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc (gzTd R) 1) :
    gzFrame R γi γo σ₀ σ₁ L L' t = γo.frame (gzOutT R L' t) ∘L gzMono γi γo σ₀ σ₁ := by
  have htb := (gzTb_lt_gzTd R).le.trans ht.1
  have hta := (gzTa_lt_gzTb R).le.trans htb
  have htc := (gzTc_lt_gzTa R).le.trans hta
  rw [gzFrame, gzA4, clampIcc_of_mem ht, gzB3, clampIcc_of_ge (gzTb_lt_gzTd R).le ht.1,
    gzDepthT_gzTau, gzDepth_gzWd, σ₁.left _ (by norm_num), gzA2,
    clampIcc_of_ge (gzTa_lt_gzTb R).le htb, gzInT_gzTau, γi.right _ (one_le_gzIn_gzWb R hL), gzB1,
    clampIcc_of_ge (gzTc_lt_gzTa R).le hta, gzDepthT_gzTau, gzDepth_gzWa, σ₀.right _ one_le_two,
    gzA0, clampIcc_of_ge (gzTc_pos R).le htc, gzOutT_gzTc, γo.right _ (one_le_gzOut_gzWc R hL'),
    gzMono]
  simp only [ContinuousLinearMap.id_comp]

theorem gzFrame_zero (hL : 2 ≤ L) (hL' : 2 ≤ L') :
    gzFrame R γi γo σ₀ σ₁ L L' 0 = γo.frame 0 := by
  rw [gzFrame_out0 hL hL' ⟨le_rfl, (gzTc_pos R).le⟩, gzOutT_zero]

/-- **The return of the frame**: `gzFrame 1 = gzFrame 0 ∘ gzMono`. -/
theorem gzFrame_one (hL : 2 ≤ L) (hL' : 2 ≤ L') :
    gzFrame R γi γo σ₀ σ₁ L L' 1 = gzFrame R γi γo σ₀ σ₁ L L' 0 ∘L gzMono γi γo σ₀ σ₁ := by
  rw [gzFrame_out1 hL hL' ⟨(gzTd_lt_one R).le, le_rfl⟩, gzOutT_one, gzFrame_zero hL hL']

/-! #### The frame carries `Λ₁` to the planes of the loop -/

theorem point_eq_puncture_mul (t : ℝ) :
    ((outputPoint d * Circle.exp (2 * Real.pi * t) : Circle) : ℂ) =
      d.puncture 0 * Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I) := by
  rw [coe_outputPoint_mul_exp, mul_assoc]

/-- **The frame carries the base plane `Λ₁` onto the planes of the glued loop** at `ζ₀ e^{2πit}`, `t ∈ [0, 1]`. -/
theorem map_gzFrame (hL : 2 ≤ L) (hL' : 2 ≤ L') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Λ₁.map (gzFrame R γi γo σ₀ σ₁ L L' t : V →ₗ[ℝ] V) =
      gzPlanes R γi γo σ₀ σ₁ L L' ((outputPoint d * Circle.exp (2 * Real.pi * t) : Circle) : ℂ) := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    rw [gzFrame_zero hL hL', mul_zero, Circle.exp_zero, mul_one, coe_outputPoint,
      gzPlanes_outputPuncture]
    rfl
  rcases eq_or_lt_of_le ht.2 with h1 | hlt
  · subst h1
    rw [gzFrame_out1 hL hL' ⟨(gzTd_lt_one R).le, le_rfl⟩, gzOutT_one, mul_one, Circle.exp_two_pi,
      mul_one, coe_outputPoint, gzPlanes_outputPuncture, map_clm_comp, map_gzMono]
    rfl
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
  have hs := (sin_pi_mul_pos ht').ne'
  rw [point_eq_puncture_mul, gzPlanes_puncture_mul R γi γo σ₀ σ₁ L L' hs]
  change Λ₁.map _ = gzPlanesW R γi γo σ₀ σ₁ L L' (gzHalfW t)
  rcases le_or_gt (gzHalfW t) (gzWc R) with h1 | h1
  · -- output cap, start
    have hlt' : gzHalfW t < gzC R := h1.trans_lt ((gzWc_lt_gzWa R).trans (gzWa_lt_gzC R))
    rw [gzPlanesW_outLeft R γi γo σ₀ σ₁ L L' h1,
      gzFrame_out0 hL hL' ⟨hpos.le, (le_gzTau_iff ht').2 h1⟩,
      gzOutT_eq R L' hs (by rw [gzD_eq R hs]; exact mul_ne_zero hs (sub_ne_zero.2 hlt'.ne'))]
    rfl
  rcases lt_or_ge (gzHalfW t) (gzWa R) with h2 | h2
  · -- side `t = 0`
    rw [gzPlanesW_side0 R γi γo σ₀ σ₁ L L' h1 h2,
      gzFrame_side0 hL hL' ⟨(gzTau_le_iff ht').2 h1.le, (le_gzTau_iff ht').2 h2.le⟩,
      gzDepthT_eq R hs, map_clm_comp, γo.map_one]
    rfl
  rcases le_or_gt (gzHalfW t) (gzWb R) with h3 | h3
  · -- input cap
    rw [gzPlanesW_input R γi γo σ₀ σ₁ L L' h2 h3,
      gzFrame_input hL' ⟨(gzTau_le_iff ht').2 h2, (le_gzTau_iff ht').2 h3⟩,
      gzInT_eq R L hs, map_clm_comp, map_clm_comp, γo.map_one, σ₀.map_one]
    rfl
  rcases lt_or_ge (gzHalfW t) (gzWd R) with h4 | h4
  · -- side `t = 1`
    rw [gzPlanesW_side1 R γi γo σ₀ σ₁ L L' h3 h4,
      gzFrame_side1 hL hL' ⟨(gzTau_le_iff ht').2 h3.le, (le_gzTau_iff ht').2 h4.le⟩,
      gzDepthT_eq R hs, map_clm_comp, map_gzMono]
    rfl
  · -- output cap, end
    have hgt : gzC R < gzHalfW t := ((gzC_lt_gzWb R).trans (gzWb_lt_gzWd R)).trans_le h4
    rw [gzPlanesW_outRight R γi γo σ₀ σ₁ L L' h4,
      gzFrame_out1 hL hL' ⟨(gzTau_le_iff ht').2 h4, hlt.le⟩,
      gzOutT_eq R L' hs (by rw [gzD_eq R hs]; exact mul_ne_zero hs (sub_ne_zero.2 hgt.ne)),
      map_clm_comp, map_gzMono]
    rfl

end Frame

end JainFirst.Unconditional.Polygon.Caps.Degree
