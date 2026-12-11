module

public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Transfer original neck readings to continuous complements.
A vanishing uniform exterior error outside fixed original level windows
is enough. Body convergence is supplied separately for the filled levels;
the original maps are never assumed to converge across bubble sites. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {X : Type*} [PseudoMetricSpace X] {N : ℕ}

private theorem left_neck_far_from_ordered_centers
    (c : Fin (N+1) → ℝ) (hc : Monotone c) (x R : ℝ)
    (hx : x ≤ c 0-R) :
    ∀ k,R ≤ |x-c k| := by
  intro k
  have hOrder := hc (Fin.zero_le k)
  have hAbs : c k-x ≤ |x-c k| := by
    simpa only [abs_sub_comm] using le_abs_self (c k-x)
  linarith

private theorem right_neck_far_from_ordered_centers
    (c : Fin (N+1) → ℝ) (hc : Monotone c) (x R : ℝ)
    (hx : c (Fin.last N)+R ≤ x) :
    ∀ k,R ≤ |x-c k| := by
  intro k
  have hOrder := hc (Fin.le_last k)
  have hAbs := le_abs_self (x-c k)
  linarith

private theorem middle_neck_far_from_ordered_centers
    (c : Fin (N+1) → ℝ) (hc : Monotone c) (j : Fin N) (x R : ℝ)
    (hx : x ∈ Icc (c j.castSucc+R) (c j.succ-R)) :
    ∀ k,R ≤ |x-c k| := by
  intro k
  by_cases hk : k ≤ j.castSucc
  · have hOrder := hc hk
    have hAbs := le_abs_self (x-c k)
    have hLeft := hx.1
    linarith
  · have hjk : j.succ ≤ k := by
      change j.val+1 ≤ k.val
      change ¬ k.val ≤ j.val at hk
      omega
    have hOrder := hc hjk
    have hAbs : c k-x ≤ |x-c k| := by
      simpa only [abs_sub_comm] using le_abs_self (c k-x)
    have hRight := hx.2
    linarith

/-- Original neck estimates and the constructed complement's vanishing
exterior error give a common fixed-cut reading, once convergence of the
complement to each actual filled body has been established separately.

The same centers, full outer chords and middle chords occur throughout.
No neck estimate or class identity is assumed for the modified maps. -/
theorem fixed_cut_readings_of_body_and_original_necks
    (original complement : ℕ → ℝ → X)
    (v : Fin (N+1) → ℝ → X) (c : Fin (N+1) → ℕ → ℝ)
    (out inp : X) (middle : Fin N → X)
    (hc : ∀ n,Monotone (fun k ↦ c k n))
    (error : ℕ → ℝ) (hError : Tendsto error atTop (𝓝 0))
    (hExterior : ∃ R₀ > (0:ℝ),∀ R ≥ R₀,∀ᶠ n in atTop,
      ∀ x : ℝ,(∀ k,R ≤ |x-c k n|) →
        dist (complement n x) (original n x) ≤ error n)
    (hBody : ∀ R ε : ℝ,0 < ε → ∀ᶠ n in atTop,
      ∀ i x,x ∈ Icc (-R) R →
        dist (complement n (x+c i n)) (v i x) < ε)
    (hNeck : ∀ ε > (0:ℝ),∃ R₀ > (0:ℝ),∀ R ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin N,c j.castSucc n+R ≤ c j.succ n-R) ∧
      (∀ x ≤ c 0 n-R,dist (original n x) out < ε) ∧
      (∀ x ≥ c (Fin.last N) n+R,dist (original n x) inp < ε) ∧
      (∀ (j : Fin N) x,x ∈ Icc (c j.castSucc n+R) (c j.succ n-R) →
        dist (original n x) (middle j) < ε)) :
    ∀ ε > (0:ℝ),∃ R₀ > (0:ℝ),∀ R ≥ R₀,∀ᶠ n in atTop,
      OriginalLongitudinalCutReading complement v c out inp middle n R ε := by
  obtain ⟨Rext,hRext,hExt⟩ := hExterior
  intro ε hε
  obtain ⟨Rneck,_hRneck,hN⟩ := hNeck (ε/2) (half_pos hε)
  refine ⟨max Rext Rneck,hRext.trans_le (le_max_left _ _),?_⟩
  intro R hR
  have hRE : Rext ≤ R := (le_max_left _ _).trans hR
  have hRN : Rneck ≤ R := (le_max_right _ _).trans hR
  have hErr : ∀ᶠ n in atTop,error n < ε/2 :=
    hError.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hExt R hRE,hErr,hN R hRN,hBody R ε hε] with n hn hErrorN hNeckN hBodyN
  have hTransfer (x : ℝ) (target : X)
      (hFar : ∀ k,R ≤ |x-c k n|)
      (hClose : dist (original n x) target < ε/2) :
      dist (complement n x) target < ε := by
    have hDistance := dist_triangle (complement n x) (original n x) target
    have hExteriorN := hn x hFar
    linarith
  refine ⟨hNeckN.1,hBodyN,?_,?_,?_⟩
  · intro x hx
    exact hTransfer x out
      (left_neck_far_from_ordered_centers (fun k ↦ c k n) (hc n) x R hx)
      (hNeckN.2.1 x hx)
  · intro x hx
    exact hTransfer x inp
      (right_neck_far_from_ordered_centers (fun k ↦ c k n) (hc n) x R hx)
      (hNeckN.2.2.1 x hx)
  · intro j x hx
    exact hTransfer x (middle j)
      (middle_neck_far_from_ordered_centers (fun k ↦ c k n) (hc n) j x R hx)
      (hNeckN.2.2.2 j x hx)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_cut_readings_of_body_and_original_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_cut_readings_of_body_and_original_necks
