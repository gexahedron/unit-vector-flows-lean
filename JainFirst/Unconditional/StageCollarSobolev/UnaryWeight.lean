module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripTransport
public import JainFirst.Floer.UnaryStripPerturbations

/-! The smooth source weight for the actual unary polygon of a retained
strip collar. The two prescribed end charts start at original lengths
-1 and 1, so their exact cylindrical weight is not the raw strip
weight glued at length zero. The same δ is used and the difference
is uniformly bounded on the full physical source. -/

@[expose] public noncomputable section

open Complex Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false

/-- Smoothly normalized length, agreeing with the actual half-strip
length on each of the two literal unary end charts. -/
def normalizedUnaryLength (s : ℝ) : ℝ :=
  s * Real.smoothTransition s + (-s) * Real.smoothTransition (-s) - 1

theorem normalizedUnaryLength_smooth : ContDiff ℝ ∞ normalizedUnaryLength :=
  ((contDiff_id.mul Real.smoothTransition.contDiff).add
    (contDiff_id.neg.mul (Real.smoothTransition.contDiff.comp contDiff_id.neg))).sub contDiff_const

theorem normalizedUnaryLength_eq (s : ℝ) :
    normalizedUnaryLength s = |s| * Real.smoothTransition |s| - 1 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, normalizedUnaryLength,
      Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr h), mul_zero, add_zero]
  · rw [abs_of_nonpos h, normalizedUnaryLength,
      Real.smoothTransition.zero_of_nonpos h, mul_zero, zero_add]

theorem normalizedUnaryLength_eq_on_ends {s : ℝ} (h : 1 ≤ |s|) :
    normalizedUnaryLength s = |s| - 1 := by
  rw [normalizedUnaryLength_eq, Real.smoothTransition.one_of_one_le h, mul_one]

theorem normalizedUnaryLength_bounds (s : ℝ) :
    |s| - 2 ≤ normalizedUnaryLength s ∧ normalizedUnaryLength s ≤ |s| := by
  by_cases h : 1 ≤ |s|
  · rw [normalizedUnaryLength_eq_on_ends h]
    constructor <;> linarith
  · rw [normalizedUnaryLength_eq]
    have hn := mul_nonneg (abs_nonneg s) (Real.smoothTransition.nonneg |s|)
    have hl := mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one |s|)
    have hs := lt_of_not_ge h
    constructor <;> linarith

/-- Scalar weight in the inverse coordinate of the exact native unary
chart, using the original retained strip rate. -/
def unaryCollarWeight (d : PolygonDomain 1) (δ : ℝ) (z : ℂ) : ℝ :=
  Real.exp (δ * normalizedUnaryLength (unaryStripCoordinate d z).1)

theorem unaryCollarWeight_smooth (d : PolygonDomain 1) (δ : ℝ) :
    ContDiffOn ℝ ∞ (unaryCollarWeight d δ) d.surface := by
  intro z hz
  have h := (unaryStripCoordinate_contDiffAt d hz).fst
  exact ((contDiffAt_const.mul (normalizedUnaryLength_smooth.contDiffAt.comp z h)).exp).contDiffWithinAt

theorem unaryCollarWeight_pos (d : PolygonDomain 1) (δ : ℝ) (z : ℂ) :
    0 < unaryCollarWeight d δ z :=
  Real.exp_pos _

/-- On the real half-strip end charts, the weight is literally
exp(δ|s|), not just an equivalent end norm. -/
theorem unaryCollarWeight_on_actual_end (d : PolygonDomain 1) (δ : ℝ)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    unaryCollarWeight d δ ((unaryEndChart d i).toFun p) = Real.exp (δ * |p.1|) := by
  rw [unaryEndChart_apply, canonicalEndChart_apply]
  have hfull : (p.1 + endOffset i,p.2) ∈ closedStrip := hp.2
  change unaryCollarWeight d δ (unaryFullStripChart d (p.1 + endOffset i,p.2)) = _
  unfold unaryCollarWeight
  rw [unaryStripCoordinate_chart d hfull]
  fin_cases i
  · have hs : p.1 ≤ 0 := hp.1
    change Real.exp (δ * normalizedUnaryLength (p.1 + -1)) = _
    have ht : p.1 + -1 ≤ 0 := by linarith
    have hu : 1 ≤ |p.1 + -1| := by rw [abs_of_nonpos ht]; linarith
    rw [normalizedUnaryLength_eq_on_ends hu, abs_of_nonpos ht, abs_of_nonpos hs]
    congr 2
    ring
  · have hs : 0 ≤ p.1 := hp.1
    change Real.exp (δ * normalizedUnaryLength (p.1 + 1)) = _
    have ht : 0 ≤ p.1 + 1 := by linarith
    have hu : 1 ≤ |p.1 + 1| := by rw [abs_of_nonneg ht]; linarith
    rw [normalizedUnaryLength_eq_on_ends hu, abs_of_nonneg ht, abs_of_nonneg hs]
    congr 2
    ring

/-- The pullback weight controls all raw jets at the same δ. Its
uniform constants do not depend on the unary domain, the broken pair,
the position of the correction, or the neck length. -/
theorem unaryCollarWeight_original_strip_bounds (d : PolygonDomain 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    Real.exp (-(2 * δ)) * Real.exp (δ * |p.1|) ≤
      unaryCollarWeight d δ (unaryFullStripChart d p) ∧
    unaryCollarWeight d δ (unaryFullStripChart d p) ≤ Real.exp (δ * |p.1|) := by
  unfold unaryCollarWeight
  rw [unaryStripCoordinate_chart d hp, ← Real.exp_add]
  obtain ⟨hl,hu⟩ := normalizedUnaryLength_bounds p.1
  constructor
  · apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hl hδ
    linarith
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hδ)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryCollarWeight_on_actual_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryCollarWeight_on_actual_end

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryCollarWeight_original_strip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryCollarWeight_original_strip_bounds
