module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
public import JainFirst.J0MarkedSourceSlice
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.Floer.Disc
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! Once the actual based minimal quotient is unique, the raw second
mark is exactly a point of its normalized physical boundary. The
unique centre contact fixes the remaining conformal gauge. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
  {B : IntegralTrineRelativeSecondHomology} {p : TrineLevel}

private def firstOnly (u : MarkedDisc (L := triangle) J 2 B) : MarkedDisc (L := triangle) J 1 B :=
  ⟨u.map, u.class_eq, ⟨fun _ ↦ u.mark 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- The actual two-marked incidence with a specified second evaluation set. -/
abbrev BasedSecondIncidence (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (B : IntegralTrineRelativeSecondHomology) (p : TrineLevel) (A : Set TrineLevel) :=
  {u : DiscModuli (L := triangle) J 2 B // DiscModuli.eval 0 u = p ∧ DiscModuli.eval 1 u ∈ A}

/-- The second point on this one physical closed disc, retaining its distinctness and cut. -/
abbrev SecondBoundaryCut (u : MarkedDisc (L := triangle) J 1 B) (A : Set TrineLevel) :=
  {w : discBoundary // w ≠ triangleFirstMark ∧ u.map.val.eval w ∈ A}

private def addSecondMark (u : MarkedDisc (L := triangle) J 1 B) {w : discBoundary}
    (hw : w ≠ triangleFirstMark) : MarkedDisc (L := triangle) J 2 B :=
  ⟨u.map, u.class_eq, ⟨![triangleFirstMark, w], by
    intro j k h
    fin_cases j <;> fin_cases k
    · rfl
    · exact (hw h.symm).elim
    · exact (hw h).elim
    · rfl⟩⟩

private theorem preserves_contact_normalization_eqOn_id (i : Fin 3)
    (u : MarkedDisc (L := triangle) J 1 B)
    (hC : ∀ z ∈ closedDisc, markedCentreContact i (axialAffineChart i (u.map.val z)) = 0 ↔ z = 0)
    (ρ : DiscAutomorphism) (he : EqOn u.map.val (u.map.val ∘ ρ.toFun) closedDisc)
    (hρ : ρ.toFun 1 = 1) : EqOn ρ.toFun id closedDisc := by
  apply ρ.eqOn_id_of_fixes_zero_one _ hρ
  have h0 : (0 : ℂ) ∈ closedDisc := by simp
  have hp := congrArg (fun z ↦ markedCentreContact i (axialAffineChart i z)) (he h0)
  exact (hC (ρ.toFun 0) (ρ.mapsTo_closed h0)).1 (hp.symm.trans ((hC 0 h0).2 rfl))

/-- For a unique actual based disc, its physical second marks cut by
the specified cell give exactly the full relative class's two-marked
conformal incidence. The centre condition removes any stabilizer. -/
def basedSecondIncidenceEquiv_boundaryCut (i : Fin 3)
    (u : MarkedDisc (L := triangle) J 1 B) (hu : u.mark 0 = triangleFirstMark)
    (hp : u.map.val.eval (u.mark 0) = p)
    (hC : ∀ z ∈ closedDisc, markedCentreContact i (axialAffineChart i (u.map.val z)) = 0 ↔ z = 0)
    (hf : Subsingleton (DiscEvaluationFiber (L := triangle) J B p)) (A : Set TrineLevel) :
    BasedSecondIncidence J B p A ≃ SecondBoundaryCut u A := by
  let f (w : SecondBoundaryCut u A) : BasedSecondIncidence J B p A :=
    ⟨Quotient.mk _ (addSecondMark u w.property.1), (congrArg (u.map.val.eval) hu).symm.trans hp,
      w.property.2⟩
  apply (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro a b h
    obtain ⟨ρ, hr, hm⟩ := Quotient.exact (congrArg Subtype.val h)
    have h₁ : ρ.toFun 1 = 1 := hm 0
    have hid := preserves_contact_normalization_eqOn_id i u hC ρ hr h₁
    apply Subtype.ext
    apply Subtype.ext
    exact (hid (sphere_subset_closedBall a.val.property)).symm.trans (hm 1)
  · intro q
    obtain ⟨v, hv⟩ := Quotient.exists_rep q.val
    have hvp : v.map.val.eval (v.mark 0) = p := by
      change DiscModuli.eval 0 (Quotient.mk _ v) = _
      rw [hv]
      exact q.property.1
    have hvs : v.map.val.eval (v.mark 1) ∈ A := by
      change DiscModuli.eval 1 (Quotient.mk _ v) ∈ _
      rw [hv]
      exact q.property.2
    let a : DiscEvaluationFiber (L := triangle) J B p := ⟨Quotient.mk _ (firstOnly v), hvp⟩
    let b : DiscEvaluationFiber (L := triangle) J B p := ⟨Quotient.mk _ u, hp⟩
    have hq : (Quotient.mk _ (firstOnly v) : DiscModuli (L := triangle) J 1 B) = Quotient.mk _ u :=
      congrArg Subtype.val (hf.elim a b)
    obtain ⟨ρ, hr, hm⟩ := Quotient.exact hq
    let w : discBoundary := ⟨ρ.toFun (v.mark 1), ρ.boundary (v.mark 1).property⟩
    have hMark : (firstOnly v).mark 0 = v.mark 0 := rfl
    have hFirst : ρ.toFun (v.mark 0) = triangleFirstMark.val := by simpa only [hMark, hu] using hm 0
    have hw : w ≠ triangleFirstMark := by
      intro he
      have h := (congrArg Subtype.val he).trans hFirst.symm
      have hEq := congrArg ρ.invFun h
      change ρ.invFun (ρ.toFun (v.mark 1)) = ρ.invFun (ρ.toFun (v.mark 0)) at hEq
      rw [ρ.inverse.1 (sphere_subset_closedBall (v.mark 1).property),
        ρ.inverse.1 (sphere_subset_closedBall (v.mark 0).property)] at hEq
      exact (by decide : (1 : Fin 2) ≠ 0) (v.mark.injective (Subtype.ext hEq))
    have hCut : u.map.val.eval w ∈ A := by
      have hEval : v.map.val.eval (v.mark 1) = u.map.val.eval w :=
        Subtype.ext (hr (sphere_subset_closedBall (v.mark 1).property))
      exact hEval ▸ hvs
    refine ⟨⟨w, hw, hCut⟩, Subtype.ext ?_⟩
    have hEq : v.Reparametrized (addSecondMark u hw) := ⟨ρ, hr, fun j ↦ by
      fin_cases j
      · exact hFirst
      · rfl⟩
    exact (Quotient.sound hEq).symm.trans hv

end JainFirst.PaperFaithful.Pearl2.Incidence
