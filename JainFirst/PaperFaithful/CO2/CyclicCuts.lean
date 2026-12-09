module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Fin
import all Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Moving a cut across a cyclic contraction

A cyclic word with a distinguished letter can be cut into a linear word at any
position. Collapsing a non-wrapping block in that linear word gives a new position
for the distinguished letter. The resulting reindexing is a permutation, including
blocks which contain that letter. No division by the word length is involved.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2.CyclicCuts

private def start (N j p : ℕ) : ℕ := (p + N - j) % N

private def mark (r j p : ℕ) : ℕ :=
  if j < p then j else if p + r < j then j - r else p

private theorem start_eq {N j p : ℕ} (hj : j < N) (hp : p < N) :
    start N j p = if p < j then N + p - j else p - j := by
  unfold start
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : p + N - j = p - j + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The linear cut and block start become the cyclic block start and output cut. -/
def forward (N r : ℕ) (hr : r < N) :
    Fin N × Fin (N - r) → Fin N × Fin (N - r) := fun x ↦
  (⟨start N x.1.val x.2.val, Nat.mod_lt _ (by omega)⟩,
    ⟨mark r x.1.val x.2.val, by
      have hj := x.1.isLt
      have hp := x.2.isLt
      dsimp [mark]
      split_ifs <;> omega⟩)

/-- The cyclic start associated to a linear cut and block start. -/
theorem forward_start (N r : ℕ) (hr : r < N) (j : Fin N) (p : Fin (N - r)) :
    (forward N r hr (j, p)).1.val = (p.val + N - j.val) % N := by
  simp [forward, start]

/-- The distinguished position after an ordinary linear collapse. -/
theorem forward_mark (N r : ℕ) (hr : r < N) (j : Fin N) (p : Fin (N - r)) :
    (forward N r hr (j, p)).2.val =
      if j.val < p.val then j.val else if p.val + r < j.val then j.val - r else p.val := by
  simp [forward, mark]

private def inverse (N r : ℕ) (hr : r < N) :
    Fin N × Fin (N - r) → Fin N × Fin (N - r) := fun x ↦
  if h : x.1.val = 0 ∨ N ≤ x.1.val + r then
    (⟨x.2.val + if x.1.val = 0 then 0 else N - x.1.val, by
      have ha := x.1.isLt
      have ht := x.2.isLt
      split_ifs <;> omega⟩, x.2)
  else
    let p := (x.1.val + x.2.val) % (N - r)
    (⟨if x.2.val < p then x.2.val else x.2.val + r, by
      have ht := x.2.isLt
      split_ifs <;> omega⟩, ⟨p, Nat.mod_lt _ (by omega)⟩)

private theorem inverse_forward (N r : ℕ) (hr : r < N)
    (x : Fin N × Fin (N - r)) : inverse N r hr (forward N r hr x) = x := by
  rcases x with ⟨⟨j, hj⟩, ⟨p, hp⟩⟩
  have hpN : p < N := by omega
  have hs := start_eq hj hpN
  by_cases h₁ : j < p
  · have hs' : start N j p = p - j := by simp [hs, show ¬p < j by omega]
    have hm : mark r j p = j := by simp [mark, h₁]
    have ha : ¬(p - j = 0 ∨ N ≤ p - j + r) := by omega
    have he : (p - j + j) % (N - r) = p := by
      rw [show p - j + j = p by omega, Nat.mod_eq_of_lt hp]
    simp [inverse, forward, hs', hm, ha, he, h₁]
  · by_cases h₂ : j = p
    · subst j
      simp [inverse, forward, mark, hs]
    · by_cases h₃ : j ≤ p + r
      · have hpj : p < j := by omega
        have hs' : start N j p = N + p - j := by simp [hs, hpj]
        have hm : mark r j p = p := by simp [mark, h₁, show ¬p + r < j by omega]
        have ha : N ≤ N + p - j + r := by omega
        have hz : N + p - j ≠ 0 := by omega
        have he : p + (N - (N + p - j)) = j := by omega
        simp [inverse, forward, hs', hm, ha, hz, he]
      · have hpj : p < j := by omega
        have hs' : start N j p = N + p - j := by simp [hs, hpj]
        have hm : mark r j p = j - r := by simp [mark, h₁, show p + r < j by omega]
        have ha : ¬(N + p - j = 0 ∨ N ≤ N + p - j + r) := by omega
        have he : (N + p - j + (j - r)) % (N - r) = p := by
          rw [show N + p - j + (j - r) = p + (N - r) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        have hlt : ¬j - r < p := by omega
        have he' : j - r + r = j := by omega
        simp [inverse, forward, hs', hm, ha, he, hlt, he']

/-- Moving the cut across one collapsed block is an equivalence of finite index sets. -/
def equiv (N r : ℕ) (hr : r < N) :
    Fin N × Fin (N - r) ≃ Fin N × Fin (N - r) :=
  Equiv.ofBijective (forward N r hr)
    ⟨Function.LeftInverse.injective (inverse_forward N r hr),
      Finite.surjective_of_injective (Function.LeftInverse.injective
        (inverse_forward N r hr))⟩

/-- The explicit cut permutation, with no hidden normalization by a word length. -/
theorem equiv_apply (N r : ℕ) (hr : r < N) (x : Fin N × Fin (N - r)) :
    equiv N r hr x = forward N r hr x := by simp [equiv, Equiv.ofBijective]

/-- Reindex a sum of linear blocks by the cyclic block and the surviving cut. -/
theorem sum_equiv {A : Type*} [AddCommMonoid A] (N r : ℕ) (hr : r < N)
    (f : Fin N × Fin (N - r) → A) :
    (∑ x, f (forward N r hr x)) = ∑ x, f x :=
  (equiv N r hr).sum_comp f

private def shift (N r a : ℕ) : ℕ :=
  if a = 0 ∨ N ≤ a + r then 0 else N - a - r

private theorem start_add {N r j p : ℕ} (hr : r < N) (hj : j < N)
    (hp : p < N - r) : (start N j p + j) % N = p := by
  have hs := start_eq hj (show p < N by omega)
  by_cases h : p < j
  · rw [hs, ite_eq_left h, show N + p - j + j = p + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hs, ite_eq_right h, show p - j + j = p by omega, Nat.mod_eq_of_lt (by omega)]

/-- The cyclic block start returns to the linear block start after restoring the cut. -/
theorem forward_start_add {N r : ℕ} (hr : r < N)
    (j : Fin N) (p : Fin (N - r)) :
    ((forward N r hr (j, p)).1.val + j.val) % N = p.val :=
  start_add hr j.isLt p.isLt

private theorem shift_add {N r j p : ℕ} (hr : r < N) (hj : j < N)
    (hp : p < N - r) :
    (shift N r (start N j p) + p) % (N - r) = mark r j p := by
  have hs := start_eq hj (show p < N by omega)
  by_cases h₁ : j < p
  · have ha : ¬(p - j = 0 ∨ N ≤ p - j + r) := by omega
    have he : N - (p - j) - r + p = j + (N - r) := by omega
    simp [shift, hs, show ¬p < j by omega, ha, he, mark, h₁,
      Nat.mod_eq_of_lt (show j < N - r by omega)]
  · by_cases h₂ : j = p
    · subst j
      simp [shift, hs, mark, Nat.mod_eq_of_lt hp]
    · by_cases h₃ : j ≤ p + r
      · have ha : N ≤ N + p - j + r := by omega
        simp [shift, hs, show p < j by omega, ha, mark, h₁,
          show ¬p + r < j by omega, Nat.mod_eq_of_lt hp]
      · have ha : ¬(N + p - j = 0 ∨ N ≤ N + p - j + r) := by omega
        have he : N - (N + p - j) - r + p = j - r := by omega
        simp [shift, hs, show p < j by omega, ha, he, mark, h₁,
          show p + r < j by omega, Nat.mod_eq_of_lt (show j - r < N - r by omega)]

private theorem rotate_shift {S i t p δ : ℕ} (ht : t < S) (hp : p < S)
    (hδ : (δ + p) % S = t) :
    (((i + S - t) % S) + δ) % S = (i + S - p) % S := by
  change Nat.ModEq S (((i + S - t) % S) + δ) (i + S - p)
  apply Nat.ModEq.add_right_cancel' p
  have hd : Nat.ModEq S (δ + p) t := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ht] using hδ
  calc
    (((i + S - t) % S) + δ) + p ≡ (i + S - t) + (δ + p) [MOD S] := by
      simp [Nat.ModEq, Nat.add_mod, Nat.add_assoc]
    _ ≡ (i + S - t) + t [MOD S] := (Nat.ModEq.refl _).add hd
    _ ≡ (i + S - p) + p [MOD S] := by
      rw [show i + S - t + t = i + S by omega,
        show i + S - p + p = i + S by omega]

/-- The coordinate of a letter after moving the cut and collapsing its block. -/
theorem collapse_coordinate {N r : ℕ} (hr : r < N)
    (j : Fin N) (p i : Fin (N - r)) :
    let a := (forward N r hr (j, p)).1.val
    let t := (forward N r hr (j, p)).2.val
    (((i.val + (N - r) - t) % (N - r)) +
      (if a = 0 ∨ N ≤ a + r then 0 else N - a - r)) % (N - r) =
        (i.val + (N - r) - p.val) % (N - r) := by
  exact rotate_shift (forward N r hr (j, p)).2.isLt p.isLt
    (shift_add hr j.isLt p.isLt)

/-- Input positions before and after the collapsed block agree under cut transport. -/
theorem surviving_coordinate {N r : ℕ} (hr : r < N)
    (j : Fin N) (p i : Fin (N - r)) (hi : i ≠ p) :
    let a := (forward N r hr (j, p)).1.val
    let s := (i.val + (N - r) - p.val) % (N - r)
    (a + r + s) % N =
      ((if i.val < p.val then i.val else i.val + r) + N - j.val) % N := by
  dsimp only
  have hj := j.isLt
  have hp := p.isLt
  have hi' := i.isLt
  have hstart : Nat.ModEq N (start N j.val p.val + j.val) p.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show p.val < N by omega)] using
      start_add hr j.isLt p.isLt
  change Nat.ModEq N _ _
  apply Nat.ModEq.add_right_cancel' j.val
  have hδ (s : ℕ) :
      Nat.ModEq N (start N j.val p.val + r + s + j.val) (p.val + r + s) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hstart.add (Nat.ModEq.refl (r + s))
  have hine : i.val ≠ p.val := fun h ↦ hi (Fin.ext h)
  by_cases h : i.val < p.val
  · have hs : (i.val + (N - r) - p.val) % (N - r) =
        i.val + (N - r) - p.val := Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left h, hs]
    have hv := hδ (i.val + (N - r) - p.val)
    have he : p.val + r + (i.val + (N - r) - p.val) =
        i.val + N - j.val + j.val := by omega
    rw [he] at hv
    exact hv
  · have hs : (i.val + (N - r) - p.val) % (N - r) = i.val - p.val := by
      rw [show i.val + (N - r) - p.val = i.val - p.val + (N - r) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right h, hs]
    have hv := hδ (i.val - p.val)
    have he : p.val + r + (i.val - p.val) = i.val + r := by omega
    have he' : i.val + r + N - j.val + j.val = i.val + r + N := by omega
    rw [he] at hv
    rw [he']
    exact hv.trans Nat.add_modEq_right.symm

end JainFirst.PaperFaithful.CO2.CyclicCuts
