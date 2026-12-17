module

public import JainFirst.Pairwise.BalancedGradientArcs
public import Mathlib.Analysis.ODE.ExistUnique

/-! Classification of the scalar sine equation on the circle. The proof compares
sine and cosine directly, so no choice of angular lift or winding number is needed. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Simplification14

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A bounded linear scalar equation has no nonzero solution with zero initial value. -/
theorem scalarLinear_eq_zero {A F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ s, |A s| ≤ K)
    (hF : ∀ s, HasDerivAt F (A s * F s) s) (h₀ : F 0 = 0) :
    F = fun _ ↦ 0 := by
  apply ODE_solution_unique_univ (K := ⟨K,hK⟩)
    (v := fun s x ↦ A s*x) (s := fun _ ↦ (univ : Set ℝ))
    (t₀ := 0) _ _ _ h₀
  · intro s
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hA s) (abs_nonneg _)
  · intro s
    exact ⟨hF s,mem_univ _⟩
  · intro s
    exact ⟨by simpa only [mul_zero] using hasDerivAt_const s (0 : ℝ),mem_univ _⟩

/-- Solutions of the sine equation with the same initial point on the circle
have the same point on the circle at every time. -/
theorem scalarSine_phase_unique (ε : ℝ) {Q R : ℝ → ℝ}
    (hQ : ∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s)
    (hR : ∀ s, HasDerivAt R (ε*Real.sin (R s)) s)
    (hs : Real.sin (Q 0)=Real.sin (R 0))
    (hc : Real.cos (Q 0)=Real.cos (R 0)) :
    ∀ s, Real.sin (Q s)=Real.sin (R s) ∧ Real.cos (Q s)=Real.cos (R s) := by
  let F : ℝ → ℝ := fun s ↦
    (Real.sin (Q s)-Real.sin (R s))^2 + (Real.cos (Q s)-Real.cos (R s))^2
  let A : ℝ → ℝ := fun s ↦ ε*(Real.cos (Q s)+Real.cos (R s))
  have hA (s : ℝ) : |A s| ≤ 2*|ε| := by
    dsimp [A]
    rw [abs_mul]
    have hsum : |Real.cos (Q s)+Real.cos (R s)| ≤ 2 := by
      calc
        _ ≤ |Real.cos (Q s)|+|Real.cos (R s)| := abs_add_le _ _
        _ ≤ 2 := by linarith [Real.abs_cos_le_one (Q s),Real.abs_cos_le_one (R s)]
    nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg ε)]
  have hF (s : ℝ) : HasDerivAt F (A s*F s) s := by
    have hd := (((hQ s).sin.sub (hR s).sin).pow 2).add
      (((hQ s).cos.sub (hR s).cos).pow 2)
    convert hd using 1
    dsimp [F,A]
    simp only [pow_one]
    have hn : Real.sin (Q s)^2+Real.cos (Q s)^2 -
        (Real.sin (R s)^2+Real.cos (R s)^2)=0 := by
      rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq,sub_self]
    calc
      _ = 2*(Real.sin (Q s)-Real.sin (R s))*
            (Real.cos (Q s)*(ε*Real.sin (Q s))-
              Real.cos (R s)*(ε*Real.sin (R s))) +
          2*(Real.cos (Q s)-Real.cos (R s))*
            (-Real.sin (Q s)*(ε*Real.sin (Q s))+
              Real.sin (R s)*(ε*Real.sin (R s))) +
          ε*(Real.cos (Q s)-Real.cos (R s))*
            (Real.sin (Q s)^2+Real.cos (Q s)^2 -
              (Real.sin (R s)^2+Real.cos (R s)^2)) := by ring
      _ = _ := by rw [hn]; ring
  have hz : F=fun _ ↦ 0 := scalarLinear_eq_zero (by positivity) hA hF
    (by simp [F,hs,hc])
  intro s
  have hh : (Real.sin (Q s)-Real.sin (R s))^2+
      (Real.cos (Q s)-Real.cos (R s))^2=0 := congrFun hz s
  constructor
  · nlinarith [sq_nonneg (Real.cos (Q s)-Real.cos (R s))]
  · nlinarith [sq_nonneg (Real.sin (Q s)-Real.sin (R s))]

/-- A critical initial point gives a stationary circle-valued trajectory. -/
theorem scalarSine_phase_constant (ε : ℝ) {Q : ℝ → ℝ}
    (hQ : ∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s)
    (h₀ : Real.sin (Q 0)=0) :
    ∀ s, Real.sin (Q s)=Real.sin (Q 0) ∧ Real.cos (Q s)=Real.cos (Q 0) := by
  apply scalarSine_phase_unique ε hQ (R := fun _ ↦ Q 0) _ rfl rfl
  intro s
  simpa only [h₀,mul_zero] using hasDerivAt_const s (Q 0)

/-- Every noncritical circle point occurs on exactly one of the two open semicircles.
Only existence is needed here; their disjointness is established geometrically. -/
theorem scalarSine_initial_phase (ε : ℝ) (hε : 0<ε) (q : ℝ)
    (hq : Real.sin q ≠ 0) :
    (∃ a : ℝ, Real.sin q=Real.sin (positiveGradientAngle ε a) ∧
      Real.cos q=Real.cos (positiveGradientAngle ε a)) ∨
    (∃ a : ℝ, Real.sin q=Real.sin (negativeGradientAngle ε a) ∧
      Real.cos q=Real.cos (negativeGradientAngle ε a)) := by
  have hcos : Real.cos q ∈ Ioo (-1 : ℝ) 1 := by
    have hs := sq_pos_of_ne_zero hq
    have hn := Real.sin_sq_add_cos_sq q
    constructor <;> nlinarith [Real.neg_one_le_cos q,Real.cos_le_one q]
  have hbot : Tendsto (fun s ↦ Real.cos (positiveGradientAngle ε s)) atBot (𝓝 1) := by
    simpa only [Real.cos_zero,Function.comp_def] using
      (Real.continuous_cos.tendsto 0).comp (positiveGradientAngle_atBot hε)
  have htop : Tendsto (fun s ↦ Real.cos (positiveGradientAngle ε s)) atTop (𝓝 (-1)) := by
    simpa only [Real.cos_pi,Function.comp_def] using
      (Real.continuous_cos.tendsto Real.pi).comp (positiveGradientAngle_atTop hε)
  have hrange : Ioo (-1 : ℝ) 1 ⊆
      (fun s ↦ Real.cos (positiveGradientAngle ε s)) '' (univ : Set ℝ) :=
    isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
      (Real.continuous_cos.comp (contDiff_positiveGradientAngle ε).continuous).continuousOn
      htop hbot
  obtain ⟨a,_ha,ha⟩ := hrange hcos
  change Real.cos (positiveGradientAngle ε a)=Real.cos q at ha
  have heq : Real.sin q^2=Real.sin (positiveGradientAngle ε a)^2 := by
    have hn := Real.sin_sq_add_cos_sq (positiveGradientAngle ε a)
    rw [ha] at hn
    linarith [Real.sin_sq_add_cos_sq q]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq|heq
  · exact Or.inl ⟨a,heq,ha.symm⟩
  · exact Or.inr ⟨a,by simpa only [negativeGradientAngle,Real.sin_neg] using heq,
      by simpa only [negativeGradientAngle,Real.cos_neg] using ha.symm⟩

/-- Every nonstationary solution on the circle is a translate of one of the
two explicit gradient trajectories. -/
theorem scalarSine_phase_classification (ε : ℝ) (hε : 0<ε) {Q : ℝ → ℝ}
    (hQ : ∀ s, HasDerivAt Q (ε*Real.sin (Q s)) s)
    (h₀ : Real.sin (Q 0)≠0) :
    (∃ a : ℝ, ∀ s, Real.sin (Q s)=Real.sin (positiveGradientAngle ε (s+a)) ∧
      Real.cos (Q s)=Real.cos (positiveGradientAngle ε (s+a))) ∨
    (∃ a : ℝ, ∀ s, Real.sin (Q s)=Real.sin (negativeGradientAngle ε (s+a)) ∧
      Real.cos (Q s)=Real.cos (negativeGradientAngle ε (s+a))) := by
  have hp (a s : ℝ) : HasDerivAt (fun r ↦ positiveGradientAngle ε (r+a))
      (ε*Real.sin (positiveGradientAngle ε (s+a))) s := by
    have hd := (hasDerivAt_positiveGradientAngle ε (s+a)).comp s
      ((hasDerivAt_id s).add_const a)
    simpa only [Function.comp_def,id_eq,mul_one,sin_positiveGradientAngle,mul_one_div] using hd
  have hn (a s : ℝ) : HasDerivAt (fun r ↦ negativeGradientAngle ε (r+a))
      (ε*Real.sin (negativeGradientAngle ε (s+a))) s := by
    convert! (hp a s).neg using 1
    simp [negativeGradientAngle]
  rcases scalarSine_initial_phase ε hε (Q 0) h₀ with ⟨a,hs,hc⟩|⟨a,hs,hc⟩
  · refine Or.inl ⟨a,scalarSine_phase_unique ε hQ (hp a) ?_ ?_⟩
    · simpa only [zero_add] using hs
    · simpa only [zero_add] using hc
  · refine Or.inr ⟨a,scalarSine_phase_unique ε hQ (hn a) ?_ ?_⟩
    · simpa only [zero_add] using hs
    · simpa only [zero_add] using hc

end JainFirst.Simplification14
