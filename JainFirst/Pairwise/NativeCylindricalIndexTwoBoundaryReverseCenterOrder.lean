module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseCenterCapture

/-! The two prescribed broken shifts cannot be swapped or assigned to
one profile. Once captured, their bounded offsets from the original
ordered profile centers transfer the same exhaustive residual bound
to the prescribed physical pair. -/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Two ordered, diverging prescribed shifts captured by an exhaustive
chain of at most two levels force the exact original first/last order.
The output retains the original shifts on the same sequence, with
eventual bounded error, not merely a count of the possible profiles. -/
theorem cylindrical_ordered_twoCentre_capture
    {k : ℕ} (hk : k ≤ 1) (C : Fin (k+1) → ℕ → ℝ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ C j n-C i n) atTop atTop)
    (a b : ℕ → ℝ) (hGap : Tendsto (fun n ↦ b n-a n) atTop atTop)
    {A B : ℝ} (hA : ∀ᶠ n in atTop, ∃ i, |a n-C i n| ≤ A)
    (hB : ∀ᶠ n in atTop, ∃ i, |b n-C i n| ≤ B) :
    k = 1 ∧ ∀ᶠ n in atTop, |a n-C 0 n| ≤ A ∧ |b n-C (Fin.last k) n| ≤ B := by
  have hkpos : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    obtain ⟨n,ha,hb,hwide⟩ := (hA.and (hB.and (hGap.eventually_gt_atTop (A+B)))).exists
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    have hiBound := i.isLt
    have hjBound := j.isLt
    have he : i = j := Fin.ext (by omega)
    rw [← he] at hj
    exact (not_lt_of_ge (show b n-a n ≤ A+B by linarith [(abs_le.mp hi).1,(abs_le.mp hj).2])) hwide
  have hk₁ : k = 1 := by omega
  have hEdge (i : Fin (k+1)) : i = 0 ∨ i = Fin.last k := by
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · have hBound := i.isLt
      exact Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))
  have hOrd : ∀ᶠ n in atTop, C 0 n ≤ C (Fin.last k) n := by
    have hlt : (0 : Fin (k+1)) < Fin.last k := by
      change 0 < k
      exact hkpos
    have h := (hOrder 0 (Fin.last k) hlt).eventually_ge_atTop 0
    exact h.mono (fun _ hn ↦ sub_nonneg.mp hn)
  refine ⟨hk₁,?_⟩
  filter_upwards [hA,hB,hOrd,hGap.eventually_gt_atTop (A+B)] with n ha hb hn hwide
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hlt : C i n < C j n := by
    by_contra h
    exact (not_lt_of_ge (show b n-a n ≤ A+B by
      linarith [(abs_le.mp hi).1,(abs_le.mp hj).2,le_of_not_gt h])) hwide
  rcases hEdge i with h0 | hLast
  · rcases hEdge j with h0' | hLast'
    · rw [h0,h0'] at hlt
      exact False.elim ((lt_irrefl _) hlt)
    · exact ⟨h0 ▸ hi,hLast' ▸ hj⟩
  · rcases hEdge j with h0' | hLast'
    · rw [hLast,h0'] at hlt
      exact False.elim ((not_lt_of_ge hn) hlt)
    · rw [hLast,hLast'] at hlt
      exact False.elim ((lt_irrefl _) hlt)

/-- Retain the originally prescribed geometric shifts, rather than
translating the user's pair to a new independently selected pair:
the original residual-small statement now holds outside two fixed
windows around those very same prescribed shifts. -/
theorem cylindrical_prescribedCentres_residual_small
    {k : ℕ} (hOne : k = 1) (C : Fin (k+1) → ℕ → ℝ) (a b : ℕ → ℝ)
    {A B : ℝ} (ha : 0 ≤ A) (_hb : 0 ≤ B)
    (hNear : ∀ᶠ n in atTop, |a n-C 0 n| ≤ A ∧ |b n-C (Fin.last k) n| ≤ B)
    (mass : ℕ → ℝ → ℝ)
    (hResidual : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s, (∀ i, R ≤ |s-C i n|) → mass n s < ε) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
      R ≤ |s-a n| → R ≤ |s-b n| → mass n s < ε := by
  intro ε hε
  obtain ⟨R,hR,hMass⟩ := hResidual ε hε
  refine ⟨R+max A B,add_pos_of_pos_of_nonneg hR (ha.trans (le_max_left _ _)),?_⟩
  filter_upwards [hNear,hMass] with n hn hm s hsa hsb
  apply hm s
  intro i
  have he : i = 0 ∨ i = Fin.last k := by
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · have hBound := i.isLt
      exact Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))
  rcases he with h | h <;> subst i
  · have hT := dist_triangle s (C 0 n) (a n)
    simp only [Real.dist_eq,abs_sub_comm (C 0 n) (a n)] at hT
    linarith [hn.1,le_max_left A B]
  · have hT := dist_triangle s (C (Fin.last k) n) (b n)
    simp only [Real.dist_eq,abs_sub_comm (C (Fin.last k) n) (b n)] at hT
    linarith [hn.2,le_max_right A B]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_ordered_twoCentre_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_ordered_twoCentre_capture

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_prescribedCentres_residual_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_prescribedCentres_residual_small

