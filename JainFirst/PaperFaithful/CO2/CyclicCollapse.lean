module

public import JainFirst.PaperFaithful.CO2.CyclicCuts
import all JainFirst.PaperFaithful.CO2.CyclicCuts

/-!
# Coordinates of a cyclic collapse after cutting

This is the word-coordinate part of comparing the counted cyclic contraction with
the ordinary path-bar differential. It includes wraparound blocks and blocks which
contain the distinguished letter.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2.CyclicCuts

private theorem difference_zero_iff {S : ℕ} (i p : Fin S) :
    (i.val + S - p.val) % S = 0 ↔ i = p := by
  have hi := i.isLt
  have hp := p.isLt
  by_cases h : i.val < p.val
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hz
      omega
    · intro he
      have := congrArg Fin.val he
      omega
  · rw [show i.val + S - p.val = i.val - p.val + S by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hz
      apply Fin.ext
      omega
    · intro he
      subst p
      simp

/-- Cutting a collapsed cyclic word is the ordinary non-wrapping replacement word. -/
theorem collapse_value {Γ : Type*} {N r : ℕ} (hr : r < N)
    (v : Fin N → Γ) (y : Γ) (j : Fin N) (p i : Fin (N - r)) :
    let a := (forward N r hr (j, p)).1.val
    let t := (forward N r hr (j, p)).2.val
    let δ := if a = 0 ∨ N < a + r + 1 then 0 else N - a - r
    let s := (((i.val + (N - r) - t) % (N - r)) + δ) % (N - r)
    (if s = 0 then y else
      v ⟨(a + r + 1 + (s - 1)) % N, Nat.mod_lt _ (by omega)⟩) =
      if i.val < p.val then
        v ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩
      else if i = p then y else
        v ⟨(i.val + r + N - j.val) % N, Nat.mod_lt _ (by omega)⟩ := by
  dsimp only
  have hc := collapse_coordinate hr j p i
  have he : (N < (forward N r hr (j, p)).1.val + r + 1) ↔
      N ≤ (forward N r hr (j, p)).1.val + r := by omega
  simp only [he, hc]
  by_cases hip : i = p
  · subst i
    simp
  · have hs : (i.val + (N - r) - p.val) % (N - r) ≠ 0 :=
      mt (difference_zero_iff i p).mp hip
    rw [ite_eq_right hs]
    have ha : (forward N r hr (j, p)).1.val + r + 1 +
        ((i.val + (N - r) - p.val) % (N - r) - 1) =
        (forward N r hr (j, p)).1.val + r +
          (i.val + (N - r) - p.val) % (N - r) := by omega
    simp only [ha, surviving_coordinate hr j p i hip]
    split_ifs with h
    · rfl
    · rfl

/-- The block inputs have the same cyclic order before and after moving the cut. -/
theorem block_coordinate {N r : ℕ} (hr : r < N)
    (j : Fin N) (p : Fin (N - r)) (i : Fin (r + 1)) :
    ((forward N r hr (j, p)).1.val + i.val) % N =
      (p.val + i.val + N - j.val) % N := by
  change Nat.ModEq N _ _
  apply Nat.ModEq.add_right_cancel' j.val
  have hstart : Nat.ModEq N
      ((forward N r hr (j, p)).1.val + j.val) p.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show p.val < N by omega)] using
      forward_start_add hr j p
  calc
    (forward N r hr (j, p)).1.val + i.val + j.val ≡ p.val + i.val [MOD N] := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hstart.add (Nat.ModEq.refl i.val)
    _ ≡ p.val + i.val + N [MOD N] := (Nat.add_modEq_right).symm
    _ ≡ p.val + i.val + N - j.val + j.val [MOD N] := by
      rw [Nat.sub_add_cancel (by have := j.isLt; omega)]

end JainFirst.PaperFaithful.CO2.CyclicCuts
