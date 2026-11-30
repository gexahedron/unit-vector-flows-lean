module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourNormalizedMarked
public import JainFirst.PaperFaithful.Pearl2.MaslovFourMatchingDivisorRigidity
import all JainFirst.PaperFaithful.Pearl2.MaslovFourNormalizedMarked
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-! Rigidity on the literal normalized two-marked mixed-disc quotient. -/

public noncomputable section

open CategoryTheory Complex Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private theorem complexRepresentativeAndClass
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    ∃ v : TrineHolomorphicDisc, EqOn v.round u.val closedDisc ∧ v.relClass = u.val.relClass := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  refine ⟨v, hv, ?_⟩
  rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard, map_neg]
  rfl

/-- In the actual normalized slice the second labelled contact and the
output evaluation determine the physical closed-disc map. -/
theorem mixedTriangleTwoMarked_eqOn_of_parameters {i j : Fin 3} (hij : i ≠ j)
    (u v : TriangleTwoMarked (trineDiagonalBasis i + trineDiagonalBasis j))
    (hu : TriangleTwoMarkedNormalized i u) (hv : TriangleTwoMarkedNormalized i v)
    (hcontact : u.map.val.triangleDiagonalPoints j = v.map.val.triangleDiagonalPoints j)
    (heval : u.map.val.eval (u.mark 0) = v.map.val.eval (v.mark 0)) :
    EqOn u.map.val v.map.val closedDisc := by
  obtain ⟨a, ha, hac⟩ := complexRepresentativeAndClass u.map
  obtain ⟨b, hb, hbc⟩ := complexRepresentativeAndClass v.map
  have hsets (k : Fin 3) (hk : u.map.val.triangleDiagonalPoints k = v.map.val.triangleDiagonalPoints k) :
      b.diagonalPoints k = a.diagonalPoints k :=
    (triangleDiagonalPoints_eq_complex v.map b hb k).symm.trans
      (hk.symm.trans (triangleDiagonalPoints_eq_complex u.map a ha k))
  have h₁ : (1 : ℂ) ∈ closedDisc := by simp
  have hp : a (1 : ℂ) = b 1 := by
    apply riemannTrineToRound.injective
    have hf := congrArg Subtype.val heval
    change u.map.val (u.mark 0) = v.map.val (v.mark 0) at hf
    rw [hu.1, hv.1] at hf
    exact (ha h₁).trans (hf.trans (hb h₁).symm)
  have he := a.eqOn_of_mixed_labelled_contacts_and_boundary_value b hij
    (hac.trans u.class_eq) (hbc.trans v.class_eq) (hsets i (hu.2.trans hv.2.symm))
    (hsets j hcontact) 1 hp
  intro z hz
  exact (ha hz).symm.trans ((congrArg riemannTrineToRound (he hz)).trans (hb hz))

/-- The second boundary mark is retained, so the same parameters also
determine the exact marked reparametrization orbit. -/
theorem mixedTriangleTwoMarked_reparametrized_of_parameters {i j : Fin 3} (hij : i ≠ j)
    (u v : TriangleTwoMarked (trineDiagonalBasis i + trineDiagonalBasis j))
    (hu : TriangleTwoMarkedNormalized i u) (hv : TriangleTwoMarkedNormalized i v)
    (hcontact : u.map.val.triangleDiagonalPoints j = v.map.val.triangleDiagonalPoints j)
    (heval : u.map.val.eval (u.mark 0) = v.map.val.eval (v.mark 0))
    (hphase : u.mark 1 = v.mark 1) :
    u.Reparametrized v :=
  (reparametrized_triangleTwoMarkedNormalized_iff u v hu hv).2
    ⟨mixedTriangleTwoMarked_eqOn_of_parameters hij u v hu hv hcontact heval, hphase⟩

end JainFirst.Floer
