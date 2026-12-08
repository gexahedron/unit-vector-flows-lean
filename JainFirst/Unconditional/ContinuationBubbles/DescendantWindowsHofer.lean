module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindows
public import JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Hofer

/-! Normalize a genuine second blow-up in the original closed source with
a radius small relative to the previous scale. Both the new inverse
gradient scale and its physical control window are infinitesimal relative
to the parent; merely shrinking in the original source would not suffice. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Hofer normalization at native points whose derivative blows up even
after multiplication by the *parent* scale. This produces the relative
smallness needed to declare a genuine child, together with its exact
finite parent attachment. The original closed domain is always used. -/
theorem exists_hofer_descendant_at_parent_attachment
    {S : Set ℂ} (hS : IsClosed S) {ϕ : ℕ → ℂ → ℝ}
    (hϕ : ∀ n, ContinuousOn (ϕ n) S) (hϕ₀ : ∀ n z, z ∈ S → 0 ≤ ϕ n z)
    {a x : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hx : ∀ n, x n ∈ S) {p : ℂ}
    (hp : Tendsto (fun n ↦ (x n - a n) / (r n : ℂ)) atTop (𝓝 p))
    (hblow : Tendsto (fun n ↦ |r n| * ϕ n (x n)) atTop atTop) :
    ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      (∀ n, c n ∈ S) ∧ (∀ n, 0 < ε n) ∧
      Tendsto (fun n ↦ (c n - a n) / (r n : ℂ)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ ε n / |r n|) atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n / |r n|) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ϕ n (c n) = 1 ∧
        ∀ y ∈ S, dist (c n) y ≤ ε n * R n → ε n * ϕ n y ≤ 2 := by
  have : CompleteSpace S := hS.completeSpace_coe
  have habs (n : ℕ) : 0 < |r n| := abs_pos.2 (hr n)
  let g (n : ℕ) := |r n| * ϕ n (x n)
  let b (n : ℕ) := (Real.sqrt (max 1 (g n)))⁻¹
  have hb (n : ℕ) : 0 < b n := inv_pos.2 (Real.sqrt_pos.2 (lt_max_of_lt_left one_pos))
  have hg : Tendsto g atTop atTop := hblow
  have hmax : Tendsto (fun n ↦ max 1 (g n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right _ _) hg
  have hb₀ : Tendsto b atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmax)
  have hbtop : Tendsto (fun n ↦ b n * g n) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hg).congr' ?_
    filter_upwards [hg.eventually_ge_atTop 1] with n hn
    simp only [b,Function.comp_apply,max_eq_right hn,← div_eq_inv_mul,Real.div_sqrt]
  let d (n : ℕ) := |r n| * b n
  have hd (n : ℕ) : 0 < d n := mul_pos (habs n) (hb n)
  have hsource (n : ℕ) := hofer_of_continuousOn_closedBall
    (X := S) (ϕ := fun y ↦ ϕ n y) ⟨x n,hx n⟩ (hd n)
    (hϕ n).domRestrict.continuousOn (fun y _ ↦ hϕ₀ n y y.2)
  choose ρ hρ c hρd hcx hcϕ hBall using hsource
  have hcϕ' (n : ℕ) : b n * g n ≤ ρ n * ϕ n (c n) := by
    convert hcϕ n using 1; dsimp [d,g]; ring
  have hρtop : Tendsto (fun n ↦ ρ n * ϕ n (c n)) atTop atTop :=
    tendsto_atTop_mono hcϕ' hbtop
  let N (n : ℕ) := if 0 < ϕ n (c n) then ϕ n (c n) else 1
  have hN (n : ℕ) : 0 < N n := by
    by_cases hn : 0 < ϕ n (c n) <;> simp [N,hn]
  have hNeq : ∀ᶠ n in atTop, N n = ϕ n (c n) := by
    filter_upwards [hρtop.eventually_gt_atTop 0] with n hn
    exact ite_eq_left (pos_of_mul_pos_right hn (hρ n).le)
  let R (n : ℕ) := ρ n * N n
  let ε (n : ℕ) := (N n)⁻¹
  have hε (n : ℕ) : 0 < ε n := inv_pos.2 (hN n)
  have heR (n : ℕ) : ε n * R n = ρ n := by
    dsimp [ε,R]
    field_simp [(hN n).ne']
  have hRtop : Tendsto R atTop atTop := hρtop.congr' (hNeq.mono fun n hn ↦
    (congrArg (fun y ↦ ρ n * y) hn).symm)
  have hdrel (n : ℕ) : d n / |r n| = b n :=
    mul_div_cancel_left₀ (b n) (habs n).ne'
  have hρrel : Tendsto (fun n ↦ ρ n / |r n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (hρ n).le (habs n).le) (fun n ↦ ?_) hb₀
    rw [← hdrel n]
    exact div_le_div_of_nonneg_right (hρd n) (habs n).le
  have hRel : Tendsto (fun n ↦ (↑(c n) - a n) / (r n : ℂ)) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero] at hp ⊢
    have hdist (n : ℕ) : dist ((↑(c n) - a n) / (r n : ℂ))
        ((x n - a n) / (r n : ℂ)) ≤ 2 * b n := by
      rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div,
        Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (habs n)]
      have h := hcx n
      rw [Subtype.dist_eq, dist_eq_norm] at h
      simpa only [d,mul_assoc,mul_comm (b n)] using h
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_triangle _ ((x n - a n) / (r n : ℂ)) p).trans
        (add_le_add_left (hdist n) _)) ?_
    simpa only [mul_zero,zero_add] using (hb₀.const_mul 2).add hp
  refine ⟨fun n ↦ c n,ε,R,fun n ↦ (c n).2,hε,hRel,?_,hRtop,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hε n).le (habs n).le)
      ?_ hρrel
    filter_upwards [hRtop.eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (habs n).le
    calc
      ε n = ε n * 1 := (mul_one _).symm
      _ ≤ ε n * R n := mul_le_mul_of_nonneg_left hn (hε n).le
      _ = ρ n := heR n
  · simpa only [heR] using hρrel
  · filter_upwards [hNeq] with n hn
    refine ⟨?_,fun y hy hyd ↦ ?_⟩
    · change (N n)⁻¹ * ϕ n (c n) = 1
      rw [← hn,inv_mul_cancel₀ (hN n).ne']
    · have hdy : dist (c n) (⟨y,hy⟩ : S) ≤ ρ n := by
        simpa only [Subtype.dist_eq,heR] using hyd
      have hY := hBall n ⟨y,hy⟩ hdy
      change ε n * ϕ n y ≤ 2
      calc
        ε n * ϕ n y ≤ ε n * (2 * ϕ n (c n)) :=
          mul_le_mul_of_nonneg_left hY (hε n).le
        _ = 2 := by
          rw [← hn]
          dsimp [ε]
          field_simp [(hN n).ne']

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_hofer_descendant_at_parent_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_hofer_descendant_at_parent_attachment
