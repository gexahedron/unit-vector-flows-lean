module

public import JainFirst.NativeInterface.V2.StripSpaces
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Prod

/-!
# The original weighted norm on a moving continuation splice window

The continuation preglue has its transition at `-R/2` or `R/2`, whereas its
retained weight is still centred at the original `s = 0`. A width-two transition
has measure two, independently of its position. An unweighted error of order
`exp (-rate * R/2)` therefore gives an error of order `exp (-(rate-δ) * R/2)` in the
original weighted equation space. No translated weight or enlarged support is
used. These generic estimates are applied to the literal centre residual in
`Norm.lean`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict JainFirst.Floer.openStrip)

/-- The literal width-two window in the open strip, centred at `c`. -/
def residualWindow (c : ℝ) : Set Point := Icc (c - 1) (c + 1) ×ˢ Ioo (0 : ℝ) 1

theorem measurableSet_residualWindow (c : ℝ) : MeasurableSet (residualWindow c) :=
  measurableSet_Icc.prod measurableSet_Ioo

/-- Its measure is independent of the original source coordinate of the splice. -/
theorem measure_residualWindow (c : ℝ) : μ (residualWindow c) = 2 := by
  have hsub : residualWindow c ⊆ JainFirst.Floer.openStrip := fun z hz ↦ hz.2
  rw [Measure.restrict_apply (measurableSet_residualWindow c),
    inter_eq_left.mpr hsub]
  rw [residualWindow, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Ioo]
  norm_num

theorem mem_residualWindow_iff {c : ℝ} {z : Point} :
    z ∈ residualWindow c ↔ |z.1 - c| ≤ 1 ∧ z ∈ JainFirst.Floer.openStrip := by
  simp only [residualWindow, mem_prod, mem_Icc, JainFirst.Floer.openStrip, mem_ofPred_eq,
    abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hz⟩
    exact ⟨⟨by linarith, by linarith⟩, hz⟩
  · rintro ⟨⟨h₁, h₂⟩, hz⟩
    exact ⟨⟨by linarith, by linarith⟩, hz⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Bound an already retained equation element by its actual pointwise
representative, supported on the moving width-two window. -/
theorem norm_le_of_residualWindow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : StripLp (E := V) p) {f : Point → V} (he : (e : Point → V) =ᵐ[μ] f)
    (c : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z ∈ residualWindow c, ‖f z‖ ≤ B)
    (hsupport : ∀ z ∈ JainFirst.Floer.openStrip, 1 < |z.1 - c| → f z = 0) :
    ‖e‖ ≤ B * (2 : ℝ) ^ (1 / p.toReal) := by
  have hK := measurableSet_residualWindow c
  have hfinite : μ (residualWindow c) ≠ ⊤ := by rw [measure_residualWindow]; norm_num
  let g : StripLp (E := ℝ) p := indicatorConstLp p hK hfinite B
  calc
    ‖e‖ ≤ ‖g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [he,
        indicatorConstLp_coeFn (p := p) (hs := hK) (hμs := hfinite) (c := B),
        JainFirst.Floer.openStrip_ae] with z hez hgz hz
      rw [hez, hgz]
      by_cases hw : z ∈ residualWindow c
      · rw [indicator_of_mem hw, Real.norm_of_nonneg hB]
        exact hbound z hw
      · have ho : 1 < |z.1 - c| := by
          by_contra h
          exact hw (mem_residualWindow_iff.2 ⟨le_of_not_gt h, hz⟩)
        rw [indicator_of_notMem hw, hsupport z hz ho, norm_zero, norm_zero]
    _ ≤ B * (2 : ℝ) ^ (1 / p.toReal) := by
      have h := norm_indicatorConstLp_le (p := p) (hs := hK) (hμs := hfinite) (c := B)
      simpa only [g, Real.norm_of_nonneg hB, measureReal_def,
        measure_residualWindow, ENNReal.toReal_ofNat] using h

/-- On a window centred no farther than `R/2` from zero, the unchanged
two-ended weight consumes exactly the rate `δ/2` in the neck length. -/
theorem weighted_window_decay {δ rate R c B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hc : |c| ≤ R / 2) {z : Point} (hz : z ∈ residualWindow c) :
    Real.exp (δ * |z.1|) * (B * Real.exp (-(rate * (R / 2)))) ≤
      B * Real.exp δ * Real.exp (-(((rate - δ) / 2) * R)) := by
  have hloc := (mem_residualWindow_iff.1 hz).1
  have hs : |z.1| ≤ R / 2 + 1 := by
    calc
      |z.1| = |(z.1 - c) + c| := by rw [sub_add_cancel]
      _ ≤ |z.1 - c| + |c| := abs_add_le _ _
      _ ≤ R / 2 + 1 := by linarith
  calc
    _ = B * Real.exp (δ * |z.1| - rate * (R / 2)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ B * Real.exp (δ - ((rate - δ) / 2) * R) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hs hδ]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual weighted `L⁴` norm on the original strip, from an unweighted
residual on its moving width-two support. The multiplicative constant precedes
the neck and the exponent is the original weight gap divided by two. -/
theorem norm_weighted_residual_le {δ rate R c B : ℝ}
    (e : StripLp (E := V) 4) {f : Point → V}
    (he : (e : Point → V) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • f z)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hc : |c| ≤ R / 2)
    (hbound : ∀ z ∈ residualWindow c, ‖f z‖ ≤ B * Real.exp (-(rate * (R / 2))))
    (hsupport : ∀ z ∈ JainFirst.Floer.openStrip, 1 < |z.1 - c| → f z = 0) :
    ‖e‖ ≤ (B * Real.exp δ * (2 : ℝ) ^ (1 / (4 : ℝ))) *
      Real.exp (-(((rate - δ) / 2) * R)) := by
  have h := norm_le_of_residualWindow e he c
    (B := B * Real.exp δ * Real.exp (-(((rate - δ) / 2) * R))) (by positivity)
    (fun z hz ↦ ?_) (fun z hz ho ↦ by rw [hsupport z hz ho, smul_zero])
  · convert h using 1
    norm_num
    ring
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hbound z hz) (Real.exp_nonneg _)).trans
      (weighted_window_decay hδ hB hc hz)

/-- The rate obtained from the original end-weight gap is strictly positive. -/
theorem residual_rate_pos {δ rate : ℝ} (hgap : δ < rate) : 0 < (rate - δ) / 2 :=
  div_pos (sub_pos.mpr hgap) (by norm_num)

end JainFirst.Unconditional.ContinuationPreglueResidual
