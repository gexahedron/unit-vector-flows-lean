module

public import JainFirst.Pairwise.BalancedHamiltonian
public import JainFirst.Pairwise.ScalarBarrierApplication

@[expose] public section

/-!
# Applying the balanced-Hamiltonian barrier to the original semilinear PDE

This file proves `b = 0` directly from the original equation
`b_ss + b_tt + c b_s + κ sin(b) cos(b) = 0`, zero values on both
boundary edges, interior C² regularity, and uniform end decay.  The
quotient equation is derived using actual derivatives.  No transformed
PDE, kernel regularity, or weak-adjoint assumption is supplied.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Simplification12

open JainFirst.Pairwise

/-- The native quadratic-barrier product calculation, with its residual
retained so it also applies to an equation with a reaction term. -/
theorem quadratic_barrier_operator_identity
    {b c : ℝ × ℝ → ℝ} {a d : ℝ} {p : ℝ × ℝ}
    (hb : ContDiffAt ℝ 2 b p) (hφ : quadraticBarrier a d p.2 ≠ 0) :
    let q := barrierQuotient b a d
    quadraticBarrier a d p.2 *
        (deriv (deriv (fun s => q (s, p.2))) p.1 +
         deriv (deriv (fun t => q (p.1, t))) p.2) +
      (c p * quadraticBarrier a d p.2) * deriv (fun s => q (s, p.2)) p.1 +
      (2 * (d - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 +
      (-2) * q p =
        deriv (deriv (fun s => b (s, p.2))) p.1 +
        deriv (deriv (fun t => b (p.1, t))) p.2 +
        c p * deriv (fun s => b (s, p.2)) p.1 := by
  let q := barrierQuotient b a d
  change quadraticBarrier a d p.2 *
      (deriv (deriv (fun s => q (s, p.2))) p.1 +
       deriv (deriv (fun t => q (p.1, t))) p.2) +
      (c p * quadraticBarrier a d p.2) * deriv (fun s => q (s, p.2)) p.1 +
      (2 * (d - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 +
      (-2) * q p =
        deriv (deriv (fun s => b (s, p.2))) p.1 +
        deriv (deriv (fun t => b (p.1, t))) p.2 +
        c p * deriv (fun s => b (s, p.2)) p.1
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
  rw [hbs, hbss, hbtt]
  ring

/-- A nonpositive conclusion from the original semilinear PDE and DD data. -/
theorem balanced_strip_nonpos_DD
    {b c : ℝ × ℝ → ℝ} {κ : ℝ}
    (hc : ContinuousOn b closedStrip)
    (h2 : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ContDiffAt ℝ 2 b p)
    (hbottom : ∀ s, b (s, 0) ≤ 0) (htop : ∀ s, b (s, 1) ≤ 0)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |b (s, t)| ≤ η)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => b (s, p.2))) p.1 +
      deriv (deriv (fun t => b (p.1, t))) p.2 +
      c p * deriv (fun s => b (s, p.2)) p.1 +
      κ * (Real.sin (b p) * Real.cos (b p)) = 0) :
    ∀ p ∈ closedStrip, b p ≤ 0 := by
  let q := barrierQuotient b 1 1
  have hφ (t : ℝ) (ht : t ∈ Icc 0 1) : 1 ≤ quadraticBarrier 1 1 t :=
    (quadraticBarriers_one_le ht).1
  have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < quadraticBarrier 1 1 t :=
    lt_of_lt_of_le zero_lt_one (hφ t ht)
  have hqc : ContinuousOn q closedStrip := by
    apply hc.div
    · unfold quadraticBarrier
      fun_prop
    · intro p hp
      exact ne_of_gt (hpos p.2 hp.2)
  have hqb : ∀ s, q (s, 0) ≤ 0 := by
    intro s
    exact div_nonpos_of_nonpos_of_nonneg (hbottom s)
      (hpos 0 (by constructor <;> norm_num)).le
  have hqt : ∀ s, q (s, 1) ≤ 0 := by
    intro s
    exact div_nonpos_of_nonpos_of_nonneg (htop s)
      (hpos 1 (by constructor <;> norm_num)).le
  have hqtail : ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → q (s, t) ≤ η := by
    intro η hη
    obtain ⟨R, hR⟩ := htail η hη
    refine ⟨R, fun s t hs ht => ?_⟩
    have hbound : q (s, t) ≤ |b (s, t)| := by
      apply (div_le_iff₀ (hpos t ht)).mpr
      exact (le_abs_self _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hφ t ht) (abs_nonneg (b (s, t))))
    exact hbound.trans (hR s t hs ht)
  have hqop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      quadraticBarrier 1 1 p.2 *
          (deriv (deriv (fun s => q (s, p.2))) p.1 +
           deriv (deriv (fun t => q (p.1, t))) p.2) +
        (c p * quadraticBarrier 1 1 p.2) * deriv (fun s => q (s, p.2)) p.1 +
        (2 * (1 - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 - 2 * q p +
        κ * (Real.sin (quadraticBarrier 1 1 p.2 * q p) *
             Real.cos (quadraticBarrier 1 1 p.2 * q p)) = 0 := by
    intro p h0 h1
    have hφne := (hpos p.2 ⟨h0.le, h1.le⟩).ne'
    have hid := quadratic_barrier_operator_identity (c := c) (a := 1) (d := 1)
      (h2 p h0 h1) hφne
    have hval : quadraticBarrier 1 1 p.2 * q p = b p := by
      dsimp [q, barrierQuotient]
      field_simp
    rw [hval]
    change quadraticBarrier 1 1 p.2 *
        (deriv (deriv (fun s => q (s, p.2))) p.1 +
         deriv (deriv (fun t => q (p.1, t))) p.2) +
      (c p * quadraticBarrier 1 1 p.2) * deriv (fun s => q (s, p.2)) p.1 +
      (2 * (1 - 2 * p.2)) * deriv (fun t => q (p.1, t)) p.2 +
      (-2) * q p = _ at hid
    nlinarith only [hid, hop p h0 h1]
  have hqle := strip_nonpos_of_sin_reaction hqc hqb hqt hqtail hκ hκupper hqop
  intro p hp
  have h := (div_le_iff₀ (hpos p.2 hp.2)).mp (hqle p hp)
  simpa only [zero_mul] using h

/-- Complete DD uniqueness for the original balanced-Hamiltonian PDE.
Only continuity, interior C² regularity, uniform end decay, and the
displayed original equation are assumed. -/
theorem balanced_strip_zero_DD
    {b c : ℝ × ℝ → ℝ} {κ : ℝ}
    (hc : ContinuousOn b closedStrip)
    (h2 : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ContDiffAt ℝ 2 b p)
    (hbottom : ∀ s, b (s, 0) = 0) (htop : ∀ s, b (s, 1) = 0)
    (htail : ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |b (s, t)| ≤ η)
    (hκ : 0 ≤ κ) (hκupper : κ ≤ 1)
    (hop : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => b (s, p.2))) p.1 +
      deriv (deriv (fun t => b (p.1, t))) p.2 +
      c p * deriv (fun s => b (s, p.2)) p.1 +
      κ * (Real.sin (b p) * Real.cos (b p)) = 0) :
    ∀ p ∈ closedStrip, b p = 0 := by
  have hle := balanced_strip_nonpos_DD hc h2
    (fun s => (hbottom s).le) (fun s => (htop s).le) htail hκ hκupper hop
  have hnBottom : ∀ s, -b (s, 0) ≤ 0 := by
    intro s
    simp [hbottom s]
  have hnTop : ∀ s, -b (s, 1) ≤ 0 := by
    intro s
    simp [htop s]
  have hnTail : ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |-b (s, t)| ≤ η := by
    simpa only [abs_neg] using htail
  have hnOp : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 →
      deriv (deriv (fun s => -b (s, p.2))) p.1 +
      deriv (deriv (fun t => -b (p.1, t))) p.2 +
      c p * deriv (fun s => -b (s, p.2)) p.1 +
      κ * (Real.sin (-b p) * Real.cos (-b p)) = 0 := by
    intro p h0 h1
    simp only [deriv.fun_neg', deriv.fun_neg, Real.sin_neg, Real.cos_neg]
    nlinarith only [hop p h0 h1]
  have hnle := balanced_strip_nonpos_DD hc.neg (fun p h0 h1 => (h2 p h0 h1).neg)
    hnBottom hnTop hnTail hκ hκupper hnOp
  intro p hp
  exact le_antisymm (hle p hp) (neg_nonpos.mp (hnle p hp))

end JainFirst.Simplification12
