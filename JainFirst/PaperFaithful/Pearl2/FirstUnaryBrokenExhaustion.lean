module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-!
# Exhaustion of the selected minimum unary broken fibre

Rigid index and actual disc class accounting on the supplied geometric
complement suffice for arbitrary broken configurations in this slot.
Each broken configuration is one of the four actual ends in a unique
integral diagonal class.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryOperationSelection MorseCarriers
open Pearl (OperationFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem unary_block_cases (b : AInfinityBlock 1) :
    b = wholeUnary ∨ ∃ upper : Bool, b = block upper := by
  rcases b with ⟨s, l⟩
  fin_cases s
  · fin_cases l
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩
  · fin_cases l
    exact Or.inl rfl

private theorem collision_broken_surjective (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (upper : Bool) (y : Fin 4)
    (u : (withCollisionEntries D discs).moduli (block upper).length
      ((block upper).innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y)
    (v : (withCollisionEntries D discs).moduli (block upper).outerArity
      ((block upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0) :
    ∃ i : Fin 3, toCollisionBroken D discs i upper = ⟨block upper, y, u, v⟩ := by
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

private theorem purePiece_surjective_of_maslov_zero
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hclass : OperationFamily.DiscClassAccounting D discs)
    (u : (withLocalEntries D discs).moduli 1 ![0] 1)
    (hμ : trineRelativeMaslov ((withLocalEntries D discs).relClass 1 ![0] 1 u) = 0) :
    ∃ z : AntipodalTrajectory, purePiece D discs z = u := by
  rcases u with u | ⟨u, hu⟩
  · exact ((by decide : (1 : Fin 4) ≠ 0) u.property.2.1).elim
  rcases u with p | p
  · refine ⟨pureLowArityUnaryEquivSlice 0 1 rfl p, ?_⟩
    unfold purePiece
    rw [Equiv.symm_apply_apply]
  · have hp := OperationFamily.positiveClasses_of_discComponents D
      triangleProductStructure_tames discs hclass 1 ![0] 1 p.val
    change trineRelativeMaslov (D.relClass 1 ![0] 1 p.val) = 0 at hμ
    have hz : D.relClass 1 ![0] 1 p.val = 0 := hp.resolve_right (fun h ↦ by
      change 0 < trineRelativeMaslov (D.relClass 1 ![0] 1 p.val) at h
      exact h.not_ge hμ.le)
    have he := (OperationFamily.class_zero_iff_empty_discs D
      (fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)) triangleProductStructure_tames
      (OperationFamily.discClassAccounting_nonconstantDiscs D discs hclass)
      (OperationFamily.nonconstantDiscs_filtered D discs) ![0] 1 p.val).1 hz
    exact (p.property (Or.inl rfl) he).elim

private theorem antipodalPiece_relClass (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    (withLocalEntries D discs).relClass 1 ![1] 0 (antipodalPiece D discs i) = trineDiagonalBasis i := by
  change (withFirstEntry (withPureLowArity D discs)).relClass 1 ![1] 0 (antipodalPiece D discs i) = _
  rw [firstEntryEquiv_relClass]
  unfold antipodalPiece
  rw [Equiv.apply_symm_apply, FirstUnaryStrings.equivRaw_relClass, Equiv.apply_symm_apply]

private theorem antipodalPiece_surjective (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    Surjective (antipodalPiece D discs) := by
  let (i : Fin 3) := Incidence.twoMarkedIncidenceFibreUnique i
  let e := eFirst (withPureLowArity D discs)
  let f := e.trans (Equiv.sigmaUnique (Fin 3) fun i ↦ Incidence.TwoMarkedIncidenceFibre i)
  have hf (a : (withLocalEntries D discs).moduli 1 ![1] 0) :
      (withLocalEntries D discs).relClass 1 ![1] 0 a = trineDiagonalBasis (f a) :=
    eFirst_relClass (withPureLowArity D discs) a
  intro a
  refine ⟨f a, f.injective (trineDiagonalBasis.injective ?_)⟩
  exact (hf (antipodalPiece D discs (f a))).symm.trans (antipodalPiece_relClass D discs (f a))

private theorem transport_back (D : Family) {n : ℕ} {x y : Fin n → Fin 4} {z : Fin 4}
    (h : x = y) (u : D.moduli n x z) :
    (h.symm ▸ (h ▸ u : D.moduli n y z) : D.moduli n x z) = u := by
  subst y
  rfl

private theorem morse_broken_surjective
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hclass : OperationFamily.DiscClassAccounting D discs)
    (y : Fin 4)
    (u : (withCollisionEntries D discs).moduli wholeUnary.length
      (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y)
    (v : (withCollisionEntries D discs).moduli wholeUnary.outerArity
      (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0) :
    ∃ (i : Fin 3) (z : AntipodalTrajectory), toMorseBroken D discs i z = ⟨wholeUnary, y, u, v⟩ := by
  let ein := unaryModuliEquiv D discs (n := wholeUnary.length) rfl
    (wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y
  let a : (withLocalEntries D discs).moduli 1 ![0] y := wholeUnary_inner ▸ ein.symm u
  let B := (withLocalEntries D discs).relClass 1 ![0] y a
  have hR := withFirstEntry_rigidIndex _ (withPureLowArity_rigidIndex D discs hindex) 1 ![0] y a
  have hNonneg : 0 ≤ trineRelativeMaslov B := hR.1
  have hValue : (y.val : ℤ) + trineRelativeMaslov B = 1 := by
    have hb := hR.2.1
    change (y.val : ℤ) + trineRelativeMaslov B =
      (∑ j : Fin 1, ((![0] : Fin 1 → Fin 4) j).val : ℤ) + 2 - 1 at hb
    simpa using hb
  have hμ : trineRelativeMaslov B = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne hNonneg (fun h ↦ hne h.symm)
    have htwo := (Int.two_le_iff_pos_of_even (trineRelativeMaslov_even B)).2 hp
    have hbad : (2 : ℤ) ≤ (y.val : ℤ) + trineRelativeMaslov B :=
      htwo.trans (le_add_of_nonneg_left (by positivity))
    rw [hValue] at hbad
    norm_num at hbad
  have hy : y = (1 : Fin 4) := by
    apply Fin.ext
    have h : (y.val : ℤ) = 1 := by simpa only [hμ, add_zero] using hValue
    exact_mod_cast h
  subst y
  obtain ⟨z, hz⟩ := purePiece_surjective_of_maslov_zero D discs hclass a hμ
  let eout := unaryModuliEquiv D discs (n := wholeUnary.outerArity) rfl
    (wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 1) 0
  let b : (withLocalEntries D discs).moduli 1 ![1] 0 := wholeUnary_outer ▸ eout.symm v
  obtain ⟨i, hi⟩ := antipodalPiece_surjective D discs b
  have hU : ein (wholeUnary_inner.symm ▸ purePiece D discs z) = u := by
    rw [hz, show a = wholeUnary_inner ▸ ein.symm u from rfl, transport_back]
    exact ein.apply_symm_apply u
  have hV : eout (wholeUnary_outer.symm ▸ antipodalPiece D discs i) = v := by
    rw [hi, show b = wholeUnary_outer ▸ eout.symm v from rfl, transport_back]
    exact eout.apply_symm_apply v
  refine ⟨i, z, ?_⟩
  change (⟨wholeUnary, 1, ein (wholeUnary_inner.symm ▸ purePiece D discs z),
    eout (wholeUnary_outer.symm ▸ antipodalPiece D discs i)⟩ :
      (withCollisionEntries D discs).Broken ![0] 0) = ⟨wholeUnary, 1, u, v⟩
  rw [hU, hV]

/-- For the actual selected family, the four geometric ends per class
exhaust the entire broken fibre at the minimum unary slot. -/
theorem actual_minimum_unary_broken_exhaustive
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hclass : OperationFamily.DiscClassAccounting D discs)
    (q : (withCollisionEntries D discs).Broken ![0] 0) :
    ∃ (i : Fin 3) (a : AntipodalTrajectory ⊕ Bool), toLocalUnaryBroken D discs i a = q := by
  rcases q with ⟨b, y, u, v⟩
  rcases unary_block_cases b with rfl | ⟨upper, rfl⟩
  · obtain ⟨i, z, hz⟩ := morse_broken_surjective D discs hindex hclass y u v
    exact ⟨i, .inl z, hz⟩
  · obtain ⟨i, hi⟩ := collision_broken_surjective D discs upper y u v
    exact ⟨i, .inr upper, hi⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
