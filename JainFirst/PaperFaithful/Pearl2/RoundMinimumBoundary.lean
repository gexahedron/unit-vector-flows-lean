module

public import JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCompleteBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBrokenExhaustion
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryLocalBoundaryRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-!
# The complete minimum unary slot with the actual round unary strings

The only complementary operations in this boundary have arities zero
and two, and the existing geometric selection fixes both of those
pieces. The remaining unary insertions come from the actual degree-zero
strings and complete Morse flow.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

open FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

section

variable (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)

local notation "U" => withRoundUnary D
local notation "δ" => withRoundUnaryDiscs D discs
local notation "C" => withCollisionEntries U δ

/-- A rigid unary piece with input at the minimum uses the true
one-index Morse step. The positive round part is empty at these labels. -/
theorem minimum_inner_degree (y : Fin 4)
    (a : (withLocalEntries U δ).moduli 1 ![0] y) : y = 1 := by
  rcases a with a | ⟨a, ha⟩
  · exact ((by decide : (0 : Fin 4) ≠ 1) (a.property.2.2 0)).elim
  rcases a with a | a
  · have h : (0 : ℕ) + 1 = y.val := a.property
    exact Fin.ext h.symm
  · exact ((rigidFibre_minimum_empty y).false a.val).elim

private theorem minimum_inner_surjective (a : (withLocalEntries U δ).moduli 1 ![0] 1) :
    ∃ z : AntipodalTrajectory, purePiece U δ z = a := by
  rcases a with a | ⟨a, ha⟩
  · exact ((by decide : (0 : Fin 4) ≠ 1) (a.property.2.2 0)).elim
  rcases a with a | a
  · refine ⟨pureLowArityUnaryEquivSlice 0 1 rfl a, ?_⟩
    unfold purePiece
    rw [Equiv.symm_apply_apply]
  · exact ((rigidFibre_minimum_empty 1).false a.val).elim

private theorem round_morse_broken_surjective (y : Fin 4)
    (u : (C).moduli wholeUnary.length
      (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y)
    (v : (C).moduli wholeUnary.outerArity
      (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0) :
    ∃ (i : Fin 3) (z : AntipodalTrajectory), toMorseBroken U δ i z = ⟨wholeUnary, y, u, v⟩ := by
  let ein := unaryModuliEquiv U δ (n := wholeUnary.length) rfl
    (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y
  let a : (withLocalEntries U δ).moduli 1 ![0] y := wholeUnary_inner ▸ ein.symm u
  have hy := minimum_inner_degree D discs y a
  subst y
  obtain ⟨s, hs⟩ := minimum_inner_surjective D discs a
  let eout := unaryModuliEquiv U δ (n := wholeUnary.outerArity) rfl
    (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 1) 0
  let b : (withLocalEntries U δ).moduli 1 ![1] 0 := wholeUnary_outer ▸ eout.symm v
  obtain ⟨i, hi⟩ := antipodalPiece_surjective U δ b
  have hu : ein (wholeUnary_inner.symm ▸ purePiece U δ s) = u := by
    rw [hs, show a = wholeUnary_inner ▸ ein.symm u from rfl, transport_back]
    exact ein.apply_symm_apply u
  have hv : eout (wholeUnary_outer.symm ▸ antipodalPiece U δ i) = v := by
    rw [hi, show b = wholeUnary_outer ▸ eout.symm v from rfl, transport_back]
    exact eout.apply_symm_apply v
  refine ⟨i, s, ?_⟩
  change (⟨wholeUnary, 1, ein (wholeUnary_inner.symm ▸ purePiece U δ s),
    eout (wholeUnary_outer.symm ▸ antipodalPiece U δ i)⟩ : (C).Broken ![0] 0) =
      ⟨wholeUnary, 1, u, v⟩
  rw [hu, hv]

/-- The physical endpoints exhaust the broken fibre using the selected unary,
nullary and minimum binary data. -/
theorem round_minimum_broken_exhaustive (q : (C).Broken ![0] 0) :
    ∃ (i : Fin 3) (a : AntipodalTrajectory ⊕ Bool), toLocalUnaryBroken U δ i a = q := by
  rcases q with ⟨b, y, u, v⟩
  rcases unary_block_cases b with rfl | ⟨upper, rfl⟩
  · obtain ⟨i, s, hs⟩ := round_morse_broken_surjective D discs y u v
    exact ⟨i, .inl s, hs⟩
  · obtain ⟨i, hi⟩ := collision_broken_surjective U δ upper y u v
    exact ⟨i, .inr upper, hi⟩

theorem round_minimum_classPreservingGluing :
    PSS.ClassPreservingGluing (minimumLocalEndClass U δ) ((C).brokenClass ![0] 0) := by
  have hs : Surjective (minimumLocalEndToBroken U δ) := by
    intro q
    obtain ⟨i, a, ha⟩ := round_minimum_broken_exhaustive D discs q
    exact ⟨⟨i, q, a, ha⟩, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨minimumLocalEndToBroken_injective U δ, hs⟩,
    fun a ↦ (minimumLocalEndToBroken_class U δ a).symm⟩

/-- The actual minimum unary compactification and the entire geometric
broken carrier for the selected round unary data. -/
theorem round_minimum_boundaryRealization :
    PSS.BoundaryCompactification MinimumLocalInterior (minimumLocalEndClass U δ) ∧
      PSS.ClassPreservingGluing (minimumLocalEndClass U δ) ((C).brokenClass ![0] 0) :=
  ⟨minimumLocalBoundaryCompactification U δ, round_minimum_classPreservingGluing D discs⟩

theorem round_minimum_broken_card (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {u : (C).Broken ![0] 0 // (C).brokenClass ![0] 0 u = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 4 else 0 := by
  obtain ⟨e, he⟩ := round_minimum_classPreservingGluing D discs
  let eB : {a : MinimumLocalEnds U δ // minimumLocalEndClass U δ a = B} ≃
      {u : (C).Broken ![0] 0 // (C).brokenClass ![0] 0 u = B} :=
    e.subtypeEquiv (fun a ↦ by rw [he a])
  rw [← Nat.card_congr eB]
  by_cases hb : ∃ i : Fin 3, trineDiagonalBasis i = B
  · rw [ite_eq_left hb]
    obtain ⟨i, hi⟩ := hb
    exact (Nat.card_congr (diagonalEndEquiv U δ i hi)).trans (selected_local_unary_end_count U δ i)
  · rw [ite_eq_right hb]
    let : IsEmpty {a : MinimumLocalEnds U δ // minimumLocalEndClass U δ a = B} :=
      ⟨fun a ↦ hb ⟨a.val.1, a.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end

end JainFirst.PaperFaithful.Pearl2.RoundUnary
