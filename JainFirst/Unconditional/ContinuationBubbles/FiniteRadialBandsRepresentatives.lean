module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands

/-! Occupied bands are represented by actual finite chart distance
sequences (rather than invented radii). A true gap between consecutive
represented bands has no old distance with nonzero finite ratio to any
intermediate radius. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

/-- Finite comparable radial bands are represented by old indices,
uniquely up to the proof's choice of representative. The middle
relations use the actual old scale sequences unchanged. -/
theorem exists_finite_radial_representatives {J : Type*} [Fintype J]
    (r : J → ℕ → ℝ) (hr : ∀ j, ∀ᶠ n in atTop, 0 < r j n)
    (hTri : ∀ i j, RadialTrichotomy (r i) (r j)) :
    ∃ R : J → J, (∀ j, RadialComparable (r j) (r (R j))) ∧
      (∀ i j, R i = R j ↔ RadialComparable (r i) (r j)) ∧
      (∀ i j, R i ≠ R j → RadialBelow (r (R i)) (r (R j)) ∨ RadialBelow (r (R j)) (r (R i))) ∧
      (∀ j, R (R j) = R j) := by
  let hNZ (j : J) : ∀ᶠ n in atTop, r j n ≠ 0 := (hr j).mono fun _ h ↦ h.ne'
  let s : Setoid J :=
    { r := fun i j ↦ RadialComparable (r i) (r j)
      iseqv := ⟨fun i ↦ radialComparable_refl (hNZ i),
        (by intro i j h; exact radialComparable_symm h),
        (by intro i j k h₁ h₂; exact radialComparable_trans (hNZ j) (hNZ k) h₁ h₂)⟩ }
  let q (j : J) : Quotient s := Quotient.mk s j
  let R (j : J) := (q j).out
  have hR (j : J) : RadialComparable (r j) (r (R j)) := by
    change s.r j (R j)
    exact Quotient.exact (Quotient.out_eq (q j)).symm
  have hSame (i j : J) : R i = R j ↔ RadialComparable (r i) (r j) := by
    constructor
    · intro hij
      exact Quotient.exact ((Quotient.out_eq (q i)).symm.trans
        ((congrArg (Quotient.mk s) hij).trans (Quotient.out_eq (q j))))
    · intro h
      exact congrArg Quotient.out (Quotient.sound (s := s) h)
  refine ⟨R,hR,hSame,?_,fun j ↦ (hSame (R j) j).2 (radialComparable_symm (hR j))⟩
  intro i j hij
  rcases hTri (R i) (R j) with h | h | h
  · exact .inl h
  · exact (hij ((hSame _ _).2 (radialComparable_trans (hNZ (R j)) (hNZ j)
      (radialComparable_trans (hNZ (R i)) (hNZ (R j)) (hR i) h)
      (radialComparable_symm (hR j))))).elim
  · exact .inr h

/-- No actual old distance has intermediate comparability in a true
gap between consecutive occupied bands. The premise excludes only
an actual represented distance strictly in between, not arbitrary
hypothetical scales. -/
theorem finite_radial_gap_no_nonzero_comparable {J : Type*}
    {r : J → ℕ → ℝ} (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    (hTri : ∀ i j, RadialTrichotomy (r i) (r j))
    (lo hi : J) {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, d n ≠ 0)
    (hlo : RadialBelow (r lo) d) (hhi : RadialBelow d (r hi))
    (hGap : ¬∃ j, RadialBelow (r lo) (r j) ∧ RadialBelow (r j) (r hi))
    (i : J) : RadialBelow (r i) d ∨ RadialBelow d (r i) := by
  rcases hTri (i) lo with hL | hL | hL
  · exact .inl (radialBelow_trans (hr lo) hd hL hlo)
  · exact .inl (radialComparable_below_trans (hr lo) hd hL hlo)
  rcases hTri i hi with hU | hU | hU
  · exact (hGap ⟨i,hL,hU⟩).elim
  · exact .inr (radialBelow_comparable_trans (hr hi) (hr i) hhi (radialComparable_symm hU))
  · exact .inr (radialBelow_trans (hr hi) (hr i) hhi hU)

/-- If a genuine occupied band representative relates two actual old
distances by positive finite ratio, replacing the representative by
the old distance preserves the no-intermediate-index condition. -/
theorem finite_radial_gap_from_representatives {J : Type*} {r : J → ℕ → ℝ}
    (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    {R : J → J} (hR : ∀ j, RadialComparable (r j) (r (R j)))
    (lo hi : J) (hGap : ¬∃ j, R j = j ∧ RadialBelow (r lo) (r j) ∧ RadialBelow (r j) (r hi))
    (hIdem : ∀ j, R (R j) = R j) :
    ¬∃ j, RadialBelow (r lo) (r j) ∧ RadialBelow (r j) (r hi) := by
  rintro ⟨j,h₁,h₂⟩
  exact hGap ⟨R j,hIdem j,
    radialBelow_comparable_trans (hr j) (hr (R j)) h₁ (hR j),
    radialComparable_below_trans (hr j) (hr hi) (radialComparable_symm (hR j)) h₂⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_finite_radial_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_finite_radial_representatives

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_radial_gap_no_nonzero_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_radial_gap_no_nonzero_comparable

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_radial_gap_from_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_radial_gap_from_representatives
