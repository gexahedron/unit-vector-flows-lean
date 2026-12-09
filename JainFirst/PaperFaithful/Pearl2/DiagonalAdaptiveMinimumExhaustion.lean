module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBroken
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBrokenExhaustion
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! Exhaustion of the actual selected minimum unary broken fibre. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable (D : Family)

local notation "U" => withAdaptivePureUnary D
local notation "C" => withMinimumCollisions D

private theorem adaptiveMorseBroken_injective (i : Fin 3) : Injective (toAdaptiveMorseBroken D i) := by
  intro s t h
  unfold toAdaptiveMorseBroken at h
  have h₁ := eq_of_heq (Sigma.mk.inj h).2
  have h₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₁).2)
  have hp := moduli_transport_injective (U) wholeUnary_inner.symm ((unaryEquiv D _ _).injective h₂)
  exact (purePieceEquiv D).symm.injective hp

private theorem adaptiveCollisionBroken_injective (i : Fin 3) : Injective (toAdaptiveCollisionBroken D i) := by
  intro s t h
  have he := congrArg (fun q : (C).Broken ![0] (0 : Fin 4) ↦ q.1.start) h
  change (nodeSlot s).val = (nodeSlot t).val at he
  cases s <;> cases t <;> simp_all [nodeSlot]

private theorem adaptiveLocalBroken_injective (i : Fin 3) : Injective (toAdaptiveLocalBroken D i) := by
  rintro (s | s) (t | t) h
  · exact congrArg Sum.inl (adaptiveMorseBroken_injective D i h)
  · have he := congrArg (fun q : (C).Broken ![0] (0 : Fin 4) ↦ q.1.length) h
    exact (one_ne_zero (show (1 : ℕ) = 0 from he)).elim
  · have he := congrArg (fun q : (C).Broken ![0] (0 : Fin 4) ↦ q.1.length) h
    exact (one_ne_zero (show (1 : ℕ) = 0 from he.symm)).elim
  · exact congrArg Sum.inr (adaptiveCollisionBroken_injective D i h)

private theorem adaptiveMorseBroken_surjective (y : Fin 4)
    (u : (C).moduli wholeUnary.length
      (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y)
    (v : (C).moduli wholeUnary.outerArity
      (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0) :
    ∃ (i : Fin 3) (s : NewAntipodalTrajectory), toAdaptiveMorseBroken D i s = ⟨wholeUnary, y, u, v⟩ := by
  let ein := unaryEquiv D (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y
  let a : (U).moduli 1 ![0] y := wholeUnary_inner ▸ ein.symm u
  have hy := unaryInputMinimum_output D y a
  subst y
  let s := purePieceEquiv D a
  let eout := unaryEquiv D (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 1) 0
  let b : (U).moduli 1 ![1] 0 := wholeUnary_outer ▸ eout.symm v
  let i := adaptiveFirstIndex D b
  have hu : ein (wholeUnary_inner.symm ▸ (purePieceEquiv D).symm s) = u := by
    rw [show s = purePieceEquiv D a from rfl, Equiv.symm_apply_apply,
      show a = wholeUnary_inner ▸ ein.symm u from rfl, transport_back]
    exact ein.apply_symm_apply u
  have hv : eout (wholeUnary_outer.symm ▸ antipodalPiece D i) = v := by
    rw [antipodalPiece_eq_inv, show i = adaptiveFirstIndex D b from rfl, Equiv.symm_apply_apply,
      show b = wholeUnary_outer ▸ eout.symm v from rfl, transport_back]
    exact eout.apply_symm_apply v
  refine ⟨i, s, ?_⟩
  change (⟨wholeUnary, 1, ein (wholeUnary_inner.symm ▸ (purePieceEquiv D).symm s),
    eout (wholeUnary_outer.symm ▸ antipodalPiece D i)⟩ : (C).Broken ![0] 0) = ⟨wholeUnary, 1, u, v⟩
  rw [hu, hv]

private theorem adaptiveCollisionBroken_surjective (upper : Bool) (y : Fin 4)
    (u : (C).moduli (block upper).length
      ((block upper).innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y)
    (v : (C).moduli (block upper).outerArity
      ((block upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0) :
    ∃ i : Fin 3, toAdaptiveCollisionBroken D i upper = ⟨block upper, y, u, v⟩ := by
  rcases u with u | mu | cu
  · rcases u with ⟨⟨i, a⟩, ha⟩
    have hy : y = 0 := ha.2
    subst y
    rcases v with v | mv | cv
    · exact ((by decide : (2 : ℕ) ≠ 0) ((block_outer_arity upper).symm.trans v.property.1)).elim
    · rcases mv with ⟨b, hb⟩
      have hq : a = Quotient.mk _ (TriangleNullaryCarrier.normalizedRaw i) := by
        let := triangleClassFibreUnique i Incidence.axialBasePoint
        exact (TriangleNullaryCarrier.classEquivDisc _).injective (Subsingleton.elim _ _)
      have hg : b = MinimumY.minimum := Subsingleton.elim _ _
      subst a b
      exact ⟨i, rfl⟩
    · exact (cv.property.2 ⟨block_outer_arity upper, rfl, block_outer_zero upper⟩).elim
  · exact ((by decide : (0 : ℕ) ≠ 2) mu.property.1).elim
  · exact (cu.property.1 rfl).elim

/-- All the fixed minimum boundary insertions are actual antipodal
trajectories or the two separate mark-collision slots. -/
theorem adaptiveLocalBroken_exhaustive (q : (C).Broken ![0] 0) :
    ∃ (i : Fin 3) (a : NewAntipodalTrajectory ⊕ Bool), toAdaptiveLocalBroken D i a = q := by
  rcases q with ⟨b, y, u, v⟩
  rcases unary_block_cases b with rfl | ⟨upper, rfl⟩
  · obtain ⟨i, s, hs⟩ := adaptiveMorseBroken_surjective D y u v
    exact ⟨i, .inl s, hs⟩
  · obtain ⟨i, hi⟩ := adaptiveCollisionBroken_surjective D upper y u v
    exact ⟨i, .inr upper, hi⟩

abbrev MinimumEnd := Σ _i : Fin 3, NewAntipodalTrajectory ⊕ Bool

def minimumEndClass (e : MinimumEnd) : IntegralTrineRelativeSecondHomology := trineDiagonalBasis e.1

def minimumEndToBroken (q : MinimumEnd) : (C).Broken ![0] 0 := toAdaptiveLocalBroken D q.1 q.2

theorem minimumEndToBroken_class (q : MinimumEnd) :
    (C).brokenClass ![0] 0 (minimumEndToBroken D q) = minimumEndClass q :=
  toAdaptiveLocalBroken_class D q.1 q.2

private theorem minimumEndToBroken_bijective : Bijective (minimumEndToBroken D) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he := congrArg ((C).brokenClass ![0] 0) h
    rw [minimumEndToBroken_class, minimumEndToBroken_class] at he
    have hij : i = j := trineDiagonalBasis.injective he
    subst j
    exact congrArg (Sigma.mk i) (adaptiveLocalBroken_injective D i h)
  · intro q
    obtain ⟨i, u, hu⟩ := adaptiveLocalBroken_exhaustive D q
    exact ⟨⟨i, u⟩, hu⟩

def minimumEndEquivBroken : MinimumEnd ≃ (C).Broken ![0] 0 :=
  Equiv.ofBijective (minimumEndToBroken D) (minimumEndToBroken_bijective D)

theorem minimumClassPreservingGluing : PSS.ClassPreservingGluing minimumEndClass ((C).brokenClass ![0] 0) :=
  ⟨minimumEndEquivBroken D, fun q ↦ (minimumEndToBroken_class D q).symm⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
