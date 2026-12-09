module

public import JainFirst.Pairwise.TrineHeightChainEnergy

/-!
# No repeated chord below the first disc period

Every nonstationary segment between two occurrences of the same chord
would be a closed chain costing at least `2π`. Thus an actual chain below
that threshold visits distinct chords and has at most three strip levels.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A chain of original nonstationary strips with total energy below `2π`
cannot revisit an actual chord, including either external endpoint. -/
theorem prescribedHeight_stripChain_chords_injective_of_energy_lt_two_pi
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {N : ℕ}
    (c : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i : Fin N, Strip D (c i.succ) (c i.castSucc))
    (hNonstationary : ∀ i, (u i).Nonstationary)
    (hEnergy : (∑ i, (u i).energy) < 2 * Real.pi) :
    Injective c := by
  classical
  have hNoReturn (i j : Fin (N + 1)) (hij : i < j) : c i ≠ c j := by
    intro hSame
    let m : ℕ := j.val - i.val - 1
    let ix (k : Fin (m + 1)) : Fin N := ⟨i.val + k.val, by
      have hk := k.isLt
      have hj := j.isLt
      dsimp only [m] at hk
      omega⟩
    have hInjective : Injective ix := by
      intro a b hab
      apply Fin.ext
      have h := congrArg Fin.val hab
      change i.val + a.val = i.val + b.val at h
      omega
    have hMatch (k : Fin m) :
        c (ix k.castSucc).succ = c (ix k.succ).castSucc := by
      congr 1
    have hFirst : (ix 0).castSucc = i := by
      apply Fin.ext
      simp [ix]
    have hLast : (ix (Fin.last m)).succ = j := by
      apply Fin.ext
      change i.val + m + 1 = j.val
      dsimp only [m]
      omega
    have hClosed : c (ix (Fin.last m)).succ = c (ix 0).castSucc := by
      rw [hLast, hFirst]
      exact hSame.symm
    have hCost := prescribedHeight_closedStripChain_two_pi_le_energy
      ε D hH hε hπ (fun k ↦ c (ix k).succ) (fun k ↦ c (ix k).castSucc)
        (fun k ↦ u (ix k)) hMatch hClosed ⟨0, hNonstationary (ix 0)⟩
    have hSub : (∑ k, (u (ix k)).energy) ≤ ∑ k, (u k).energy :=
      Finset.sum_le_sum_of_injOn ix hInjective.injOn (Finset.subset_univ _)
        (fun _ _ ↦ le_rfl) (fun k _ _ ↦ (u k).energy_nonneg)
    exact (not_lt_of_ge (hCost.trans hSub)) hEnergy
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hNoReturn i j hij h)
  · exact hij
  · exact False.elim (hNoReturn j i hij h.symm)

/-- The actual four-chord carrier bounds every nonstationary chain below
the disc threshold by three levels. No index comparison is required. -/
theorem prescribedHeight_stripChain_length_le_three_of_energy_lt_two_pi
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {N : ℕ}
    (c : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i : Fin N, Strip D (c i.succ) (c i.castSucc))
    (hNonstationary : ∀ i, (u i).Nonstationary)
    (hEnergy : (∑ i, (u i).energy) < 2 * Real.pi) :
    N ≤ 3 := by
  have h := prescribedHeight_stripChain_chords_injective_of_energy_lt_two_pi
    ε D hH hε hπ c u hNonstationary hEnergy
  have hCard := Fintype.card_le_of_injective
    ((prescribedHeightChordEquiv D ε hH hε hπ).symm ∘ c)
    ((prescribedHeightChordEquiv D ε hH hε hπ).symm.injective.comp h)
  norm_num at hCard
  omega

end JainFirst.Pairwise.TrineAmbient
