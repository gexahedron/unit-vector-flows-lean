module

public import JainFirst.Pairwise.ScalarMaximum
public import JainFirst.Pairwise.ScalarBarrierCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Applying the strip barrier to the original PDE

This file proves the full scalar DD, ND, and DN uniqueness statements,
starting with `b_ss + b_tt + c b_s = 0`. The quotient equation is derived
using actual C² product rules, not supplied as an assumption. Uniform end
decay is a hypothesis; its verification for Floer solutions and operator
kernel/cokernel elements remains part of ordinary Floer analysis.
-/

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise

noncomputable def barrierQuotient (b : ℝ × ℝ → ℝ) (a d : ℝ) (p : ℝ × ℝ) : ℝ :=
  b p / quadraticBarrier a d p.2

/-- The actual product-rule passage from the original drift equation to
its strictly negative zeroth-order quotient equation. -/
theorem quadratic_barrier_transformed_equation
    {b c : ℝ × ℝ → ℝ} {a d : ℝ} {p : ℝ × ℝ}
    (hb : ContDiffAt ℝ 2 b p) (hφ : quadraticBarrier a d p.2 ≠ 0)
    (hop : deriv (deriv (fun s => b (s, p.2))) p.1 +
      deriv (deriv (fun t => b (p.1, t))) p.2 +
      c p * deriv (fun s => b (s, p.2)) p.1 = 0) :
    let q := barrierQuotient b a d
    quadraticBarrier a d p.2 *
      (deriv (deriv (fun s => q (s, p.2))) p.1 +
       deriv (deriv (fun t => q (p.1, t))) p.2) +
      (c p * quadraticBarrier a d p.2) * deriv (fun s => q (s, p.2)) p.1 +
      (2 * (d - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 +
      (-2) * q p = 0 := by
  let q := barrierQuotient b a d
  change quadraticBarrier a d p.2 *
      (deriv (deriv (fun s => q (s, p.2))) p.1 +
       deriv (deriv (fun t => q (p.1, t))) p.2) +
      (c p * quadraticBarrier a d p.2) * deriv (fun s => q (s, p.2)) p.1 +
      (2 * (d - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 +
      (-2) * q p = 0
  have hφdiff : ContDiffAt ℝ 2 (quadraticBarrier a d) p.2 := by
    unfold quadraticBarrier
    fun_prop
  have hφprod : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => quadraticBarrier a d z.2) p := by
    unfold quadraticBarrier
    fun_prop
  have hq : ContDiffAt ℝ 2 q p := hb.div hφprod hφ
  have hqt : ContDiffAt ℝ 2 (fun t => q (p.1, t)) p.2 :=
    ContDiffAt.comp (f := fun t : ℝ => (p.1, t)) p.2 hq
      (contDiffAt_const.prodMk contDiffAt_id)
  have heqs : (fun s => b (s, p.2)) =
      fun s => quadraticBarrier a d p.2 * q (s, p.2) := by
    funext s
    dsimp [q, barrierQuotient]
    field_simp
  have hbs : deriv (fun s => b (s, p.2)) p.1 =
      quadraticBarrier a d p.2 * deriv (fun s => q (s, p.2)) p.1 := by
    rw [heqs, deriv_const_mul_field]
  have hbss : deriv (deriv (fun s => b (s, p.2))) p.1 =
      quadraticBarrier a d p.2 * deriv (deriv (fun s => q (s, p.2))) p.1 := by
    rw [heqs, deriv_const_mul_field', deriv_const_mul_field]
  have heqt : (fun t => b (p.1, t)) =ᶠ[𝓝 p.2]
      fun t => quadraticBarrier a d t * q (p.1, t) := by
    filter_upwards [hφdiff.continuousAt.eventually_ne hφ] with t ht
    dsimp [q, barrierQuotient]
    field_simp
  have hbtt := heqt.deriv.deriv_eq.trans (second_deriv_mul_at hφdiff hqt)
  rw [quadraticBarrier_second_deriv, quadraticBarrier_deriv] at hbtt
  rw [hbs, hbss, hbtt] at hop
  nlinarith only [hop]

/-- A nonpositive conclusion for the original PDE, allowing either
Dirichlet data or a zero normal derivative with the appropriate barrier sign. -/
theorem scalar_strip_nonpos
    {b c : ℝ × ℝ → ℝ} {a d : ℝ}
    (hc : ContinuousOn b closedStrip)
    (h2 : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ContDiffAt ℝ 2 b p)
    (hφ : ∀ t ∈ Icc 0 1, 1 ≤ quadraticBarrier a d t)
    (hbottom : ∀ s, b (s, 0) ≤ 0 ∨
      (HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 0 ∧ d < 0))
    (htop : ∀ s, b (s, 1) ≤ 0 ∨
      (HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 1 ∧ 2 < d))
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |b (s, t)| ≤ ε)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => b (s, p.2))) p.1 +
      deriv (deriv (fun t => b (p.1, t))) p.2 +
      c p * deriv (fun s => b (s, p.2)) p.1 = 0) :
    ∀ p ∈ closedStrip, b p ≤ 0 := by
  let q := barrierQuotient b a d
  have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < quadraticBarrier a d t :=
    lt_of_lt_of_le zero_lt_one (hφ t ht)
  have hqc : ContinuousOn q closedStrip := by
    apply hc.div
    · unfold quadraticBarrier
      fun_prop
    · intro p hp
      exact ne_of_gt (hpos p.2 hp.2)
  have hqb : ∀ s, 0 < q (s, 0) → ∃ d' : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d' (Icc 0 1) 0 ∧ 0 < d' := by
    intro s hqs
    have hbpos : 0 < b (s, 0) :=
      (div_pos_iff_of_pos_right (hpos 0 (by constructor <;> norm_num))).mp hqs
    rcases hbottom s with hb | ⟨hb, hd⟩
    · exact (hb.not_gt hbpos).elim
    · have hφ0 := (quadraticBarrier_hasDerivAt a d 0).hasDerivWithinAt (s := Icc 0 1)
      have hden := hpos 0 (by constructor <;> norm_num)
      refine ⟨(0 * quadraticBarrier a d 0 - b (s, 0) * (d - 2 * 0)) /
        (quadraticBarrier a d 0) ^ 2, hb.div hφ0 (ne_of_gt hden), ?_⟩
      simp only [mul_zero, sub_zero, zero_mul, zero_sub]
      exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hbpos hd)) (pow_pos hden 2)
  have hqt : ∀ s, 0 < q (s, 1) → ∃ d' : ℝ,
      HasDerivWithinAt (fun t => q (s, t)) d' (Icc 0 1) 1 ∧ d' < 0 := by
    intro s hqs
    have hbpos : 0 < b (s, 1) :=
      (div_pos_iff_of_pos_right (hpos 1 (by constructor <;> norm_num))).mp hqs
    rcases htop s with hb | ⟨hb, hd⟩
    · exact (hb.not_gt hbpos).elim
    · have hφ1 := (quadraticBarrier_hasDerivAt a d 1).hasDerivWithinAt (s := Icc 0 1)
      have hden := hpos 1 (by constructor <;> norm_num)
      refine ⟨(0 * quadraticBarrier a d 1 - b (s, 1) * (d - 2 * 1)) /
        (quadraticBarrier a d 1) ^ 2, hb.div hφ1 (ne_of_gt hden), ?_⟩
      simp only [mul_one, zero_mul, zero_sub]
      exact div_neg_of_neg_of_pos
        (neg_neg_of_pos (mul_pos hbpos (sub_pos.mpr hd))) (pow_pos hden 2)
  have hqtail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := htail ε hε
    refine ⟨R, fun s t hs ht => ?_⟩
    have hbound : q (s, t) ≤ |b (s, t)| := by
      apply (div_le_iff₀ (hpos t ht)).mpr
      exact (le_abs_self _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hφ t ht) (abs_nonneg (b (s, t))))
    exact hbound.trans (hR s t hs ht)
  have hqop := strip_nonpos_of_strict_operator_mixed
    (q := q) (weight := fun p => quadraticBarrier a d p.2)
    (driftS := fun p => c p * quadraticBarrier a d p.2)
    (driftT := fun p => 2 * (d - 2 * p.2)) (zeroOrder := fun _ => -2)
    hqc hqb hqt hqtail
    (fun p h0 h1 => hpos p.2 ⟨h0.le, h1.le⟩)
    (fun _ _ _ => by norm_num)
    (fun p h0 h1 => quadratic_barrier_transformed_equation (h2 p h0 h1)
      (ne_of_gt (hpos p.2 ⟨h0.le, h1.le⟩)) (hop p h0 h1))
  intro p hp
  have h := (div_le_iff₀ (hpos p.2 hp.2)).mp (hqop p hp)
  simpa only [zero_mul] using h

/-- The original drift equation has only the zero solution with any of the
three scalar boundary conditions used in the local Floer calculation. -/
theorem scalar_strip_zero
    {b c : ℝ × ℝ → ℝ} {a d : ℝ}
    (hc : ContinuousOn b closedStrip)
    (h2 : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ContDiffAt ℝ 2 b p)
    (hφ : ∀ t ∈ Icc 0 1, 1 ≤ quadraticBarrier a d t)
    (hbottom : ∀ s, b (s, 0) = 0 ∨
      (HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 0 ∧ d < 0))
    (htop : ∀ s, b (s, 1) = 0 ∨
      (HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 1 ∧ 2 < d))
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |b (s, t)| ≤ ε)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => b (s, p.2))) p.1 +
      deriv (deriv (fun t => b (p.1, t))) p.2 +
      c p * deriv (fun s => b (s, p.2)) p.1 = 0) :
    ∀ p ∈ closedStrip, b p = 0 := by
  have hle := scalar_strip_nonpos hc h2 hφ
    (fun s => (hbottom s).imp (fun h => h.le) id)
    (fun s => (htop s).imp (fun h => h.le) id) htail hop
  have hnBottom : ∀ s, -b (s, 0) ≤ 0 ∨
      (HasDerivWithinAt (fun t => -b (s, t)) 0 (Icc 0 1) 0 ∧ d < 0) := by
    intro s
    rcases hbottom s with h | ⟨h, hd⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨by simpa only [neg_zero] using h.fun_neg, hd⟩
  have hnTop : ∀ s, -b (s, 1) ≤ 0 ∨
      (HasDerivWithinAt (fun t => -b (s, t)) 0 (Icc 0 1) 1 ∧ 2 < d) := by
    intro s
    rcases htop s with h | ⟨h, hd⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨by simpa only [neg_zero] using h.fun_neg, hd⟩
  have hnTail : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |-b (s, t)| ≤ ε := by
    simpa only [abs_neg] using htail
  have hnOp : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => -b (s, p.2))) p.1 +
      deriv (deriv (fun t => -b (p.1, t))) p.2 +
      c p * deriv (fun s => -b (s, p.2)) p.1 = 0 := by
    intro p h0 h1
    simp only [deriv.fun_neg', deriv.fun_neg]
    nlinarith only [hop p h0 h1]
  have hnle := scalar_strip_nonpos hc.neg (fun p h0 h1 => (h2 p h0 h1).neg)
    hφ hnBottom hnTop hnTail hnOp
  intro p hp
  exact le_antisymm (hle p hp) (neg_nonpos.mp (hnle p hp))

/-- Precisely the common analytic hypotheses in the scalar strip lemma:
continuity to the edges, interior C² regularity, uniform end decay, and
the original equation. Boundary conditions are supplied separately. -/
structure ScalarStripData (b c : ℝ × ℝ → ℝ) : Prop where
  continuous : ContinuousOn b closedStrip
  smooth : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ContDiffAt ℝ 2 b p
  decay : ∀ ε > 0, ∃ R : ℝ, ∀ s t : ℝ,
    R ≤ |s| → t ∈ Icc 0 1 → |b (s, t)| ≤ ε
  equation : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
    deriv (deriv (fun s => b (s, p.2))) p.1 +
    deriv (deriv (fun t => b (p.1, t))) p.2 +
    c p * deriv (fun s => b (s, p.2)) p.1 = 0

theorem scalar_strip_zero_DD {b c : ℝ × ℝ → ℝ} (h : ScalarStripData b c)
    (hbottom : ∀ s, b (s, 0) = 0) (htop : ∀ s, b (s, 1) = 0) :
    ∀ p ∈ closedStrip, b p = 0 :=
  scalar_strip_zero h.continuous h.smooth
    (a := 1) (d := 1) (fun _ ht => (quadraticBarriers_one_le ht).1)
    (fun s => Or.inl (hbottom s)) (fun s => Or.inl (htop s)) h.decay h.equation

theorem scalar_strip_zero_ND {b c : ℝ × ℝ → ℝ} (h : ScalarStripData b c)
    (hbottom : ∀ s, HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 0)
    (htop : ∀ s, b (s, 1) = 0) :
    ∀ p ∈ closedStrip, b p = 0 :=
  scalar_strip_zero h.continuous h.smooth
    (a := 3) (d := -1) (fun _ ht => (quadraticBarriers_one_le ht).2.1)
    (fun s => Or.inr ⟨hbottom s, by norm_num⟩)
    (fun s => Or.inl (htop s)) h.decay h.equation

theorem scalar_strip_zero_DN {b c : ℝ × ℝ → ℝ} (h : ScalarStripData b c)
    (hbottom : ∀ s, b (s, 0) = 0)
    (htop : ∀ s, HasDerivWithinAt (fun t => b (s, t)) 0 (Icc 0 1) 1) :
    ∀ p ∈ closedStrip, b p = 0 :=
  scalar_strip_zero h.continuous h.smooth
    (a := 1) (d := 3) (fun _ ht => (quadraticBarriers_one_le ht).2.2)
    (fun s => Or.inl (hbottom s))
    (fun s => Or.inr ⟨htop s, by norm_num⟩) h.decay h.equation

end JainFirst.Pairwise
