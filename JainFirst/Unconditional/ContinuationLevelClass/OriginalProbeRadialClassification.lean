module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands
public import Mathlib.Data.Nat.Find

/-! Classify an additional original probe between retained radial endpoints.

The finite widths stay fixed. After the existing common strict refinement,
the probe is comparable to an interior width or lies strictly between
two consecutive widths. No new geometric band or readout is constructed. -/

@[expose] public noncomputable section

open Filter Function Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

/-- A probe strictly between the endpoint scales is either comparable
to an interior retained width or lies in a consecutive gap. The argument
uses the least index above the probe, so it needs no replacement ordering
or new representative of a band. -/
theorem radial_probe_band_or_gap
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ) (probe : ℕ → ℝ)
    (hWidth : ∀ j, ∀ᶠ n in atTop, width j n ≠ 0)
    (hProbe : ∀ᶠ n in atTop, probe n ≠ 0)
    (hCompare : ∀ j, RadialTrichotomy probe (width j))
    (hInner : RadialBelow (width 0) probe)
    (hOuter : RadialBelow probe (width (Fin.last m))) :
    (∃ j : Fin (m+1), j ≠ 0 ∧ j ≠ Fin.last m ∧
      RadialComparable probe (width j)) ∨
    (∃ j : Fin m, RadialBelow (width j.castSucc) probe ∧
      RadialBelow probe (width j.succ)) := by
  classical
  by_cases hOccupied : ∃ j, RadialComparable probe (width j)
  · obtain ⟨j,hj⟩ := hOccupied
    refine Or.inl ⟨j,?_,?_,hj⟩
    · intro heq
      subst j
      exact hInner.not_comparable (radialComparable_symm hj)
    · intro heq
      rw [heq] at hj
      exact hOuter.not_comparable hj
  · right
    let Above (k : ℕ) : Prop :=
      ∃ hk : k < m+1, RadialBelow probe (width ⟨k,hk⟩)
    have hExists : ∃ k, Above k := ⟨m,Nat.lt_succ_self m,hOuter⟩
    let k := Nat.find hExists
    obtain ⟨hk,hAbove⟩ : Above k := Nat.find_spec hExists
    have hkPos : 0 < k := by
      by_contra! h
      have hkZero : k = 0 := by omega
      have hIndex : (⟨k,hk⟩ : Fin (m+1)) = 0 := Fin.ext hkZero
      rw [hIndex] at hAbove
      have hSelf := radialBelow_trans hProbe (hWidth 0) hInner hAbove
      exact hSelf.not_comparable (radialComparable_refl (hWidth 0))
    let j : Fin m := ⟨k-1,by omega⟩
    have hSucc : j.succ = (⟨k,hk⟩ : Fin (m+1)) := by
      apply Fin.ext
      change k - 1 + 1 = k
      omega
    have hNotBefore : ¬ RadialBelow probe (width j.castSucc) := by
      intro hBefore
      have hWitness : Above j.val := ⟨Nat.lt_succ_of_lt j.isLt,hBefore⟩
      have hMinimum : Nat.find hExists ≤ j.val := Nat.find_min' hExists hWitness
      change k ≤ j.val at hMinimum
      dsimp only [j] at hMinimum
      omega
    have hLower : RadialBelow (width j.castSucc) probe := by
      rcases hCompare j.castSucc with h | h | h
      · exact (hNotBefore h).elim
      · exact (hOccupied ⟨j.castSucc,h⟩).elim
      · exact h
    refine ⟨j,hLower,?_⟩
    rw [hSucc]
    exact hAbove

/-- One common strict refinement classifies an arbitrary eventually
positive probe against the same finite family of positive widths.
The endpoint separation and every retained width are simply reindexed. -/
theorem exists_strict_radial_probe_band_or_gap
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ) (probe : ℕ → ℝ)
    (hWidth : ∀ j, ∀ᶠ n in atTop, 0 < width j n)
    (hProbe : ∀ᶠ n in atTop, 0 < probe n)
    (hInner : RadialBelow (width 0) probe)
    (hOuter : RadialBelow probe (width (Fin.last m))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ((∃ j : Fin (m+1), j ≠ 0 ∧ j ≠ Fin.last m ∧
        RadialComparable (probe ∘ τ) (width j ∘ τ)) ∨
      (∃ j : Fin m, RadialBelow (width j.castSucc ∘ τ) (probe ∘ τ) ∧
        RadialBelow (probe ∘ τ) (width j.succ ∘ τ))) := by
  classical
  let family (j : Option (Fin (m+1))) : ℕ → ℝ :=
    match j with
    | none => probe
    | some j => width j
  have hFamily : ∀ j, ∀ᶠ n in atTop, 0 < family j n := by
    intro j
    cases j with
    | none => exact hProbe
    | some j => exact hWidth j
  obtain ⟨τ,hτ,hAll⟩ := exists_common_finite_radial_subsequence family hFamily
  have hWidthNZ (j : Fin (m+1)) : ∀ᶠ n in atTop, (width j ∘ τ) n ≠ 0 :=
    (hτ.tendsto_atTop.eventually (hWidth j)).mono fun _ hn ↦ hn.ne'
  have hProbeNZ : ∀ᶠ n in atTop, (probe ∘ τ) n ≠ 0 :=
    (hτ.tendsto_atTop.eventually hProbe).mono fun _ hn ↦ hn.ne'
  have hCompare (j : Fin (m+1)) : RadialTrichotomy (probe ∘ τ) (width j ∘ τ) :=
    hAll none (some j)
  exact ⟨τ,hτ,radial_probe_band_or_gap (fun j ↦ width j ∘ τ) (probe ∘ τ)
    hWidthNZ hProbeNZ hCompare
    (hInner.comp hτ.tendsto_atTop) (hOuter.comp hτ.tendsto_atTop)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.radial_probe_band_or_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.radial_probe_band_or_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_radial_probe_band_or_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_radial_probe_band_or_gap
