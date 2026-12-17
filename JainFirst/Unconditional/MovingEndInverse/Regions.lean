module

public import JainFirst.Unconditional.MovingHomotopyLevels.Region
public import JainFirst.Unconditional.MovingTransitionIntegral.Long

/-! Recover the label of an additional centre from its exact position in the
ordered family, including centres on either side of the two comparison windows. -/

@[expose] public noncomputable section

open Filter Function Topology
namespace JainFirst.Unconditional.MovingEndInverse
open MovingHomotopyLevels MovingTransitionIntegral
set_option autoImplicit false

variable {N : ℕ} {a : Fin N → ℕ → ℝ} {T : ℕ → ℝ} {j k i : Fin N}

def middle (j k i : Fin N) : Bool := decide (j < i ∧ i < k)

theorem label_middle (d : Bool) (_hj : i ≠ j) (hk : i ≠ k) :
    label d j k i.castSucc = side (if middle j k i then !d else d) := by
  simp only [label,Fin.val_castSucc,middle,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem finite_region
    (hd : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    {t : ℝ} (ht : Tendsto T atTop (𝓝 t)) (hj : ∀ n, a j n = 0)
    (hi : i ≠ j) : Region T (a i) false := by
  have hb := ht.eventually (gt_mem_nhds (lt_add_one t))
  rcases hi.lt_or_gt with h|h
  · left
    refine tendsto_atBot.2 fun r ↦ ?_
    filter_upwards [hb,(hd i j h).eventually (eventually_ge_atTop (t+1-r))] with n hn hm
    rw [hj] at hm
    linarith
  right
  refine tendsto_atTop.2 fun r ↦ ?_
  filter_upwards [hb,(hd j i h).eventually (eventually_ge_atTop (r+t+1))] with n hn hm
  rw [hj] at hm
  linarith

theorem split_order (hinc : ∀ n i j, i < j → a i n < a j n)
    (ht : Tendsto T atTop atTop) (hj : ∀ n, a j n = -T n) (hk : ∀ n, a k n = T n) :
    j < k := by
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop 0)).exists
  have h : a j n < a k n := by rw [hj,hk]; linarith
  exact lt_of_not_ge fun h' ↦ h.not_ge ((show StrictMono (fun i ↦ a i n) from
    fun _ _ h'' ↦ hinc n _ _ h'').monotone h')

theorem split_region
    (hd : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hj : ∀ n, a j n = -T n) (hk : ∀ n, a k n = T n)
    (hi : i ≠ j) (hi' : i ≠ k) : Region T (a i) (middle j k i) := by
  simp only [Region,middle,decide_eq_true_eq]
  split
  · next h =>
      constructor
      · simpa only [hj,sub_neg_eq_add] using hd j i h.1
      have hv : Tendsto (fun n ↦ -(a k n - a i n)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (hd i k h.2)
      simpa only [hk,neg_sub] using hv
  · next h =>
      rcases hi.lt_or_gt with h₁|h₁
      · left
        have hv : Tendsto (fun n ↦ -(a j n - a i n)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hd i j h₁)
        simpa only [hj,neg_sub,sub_neg_eq_add] using hv
      right
      have h₂ : k < i := by omega
      simpa only [hk] using hd k i h₂

end JainFirst.Unconditional.MovingEndInverse
