module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection

/-!
# The four manifold endpoints and the actual local insertion pieces

The lower endpoint of each interval gives its binary/nullary
collision. The upper endpoint gives the actual first-positive disc
and the unique Morse trajectory of that phase sector.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Fact.Manifold Manifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private theorem closedPhaseEnd_injective :
    Injective (fun a : Bool × Bool ↦ closedPhaseEnd a.1 a.2) := by
  have h : (⊥ : ClosedPhaseArc) ≠ ⊤ := by
    intro he
    exact Real.pi_pos.ne (congrArg (fun t : ClosedPhaseArc ↦ (t : ℝ)) he)
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [closedPhaseEnd, h, Ne.symm h]

/-- The two sector choices and the two endpoint choices are the
literal boundary points of the compact chart. -/
def closedPhaseEndpointsEquiv :
    Bool × Bool ≃ ((𝓡∂ 1).boundary ClosedPhaseArcs) :=
  (Equiv.ofInjective _ closedPhaseEnd_injective).trans
    (Homeomorph.setCongr closedPhaseArcs_boundary.symm).toEquiv

private def endTagEquiv (i : Fin 3) : Bool × Bool ≃ AntipodalTrajectory ⊕ Bool where
  toFun b := if b.2 then .inl (antipodalSectorTrajectoryEquiv i b.1) else .inr b.1
  invFun := Sum.elim (fun a ↦ ((antipodalSectorTrajectoryEquiv i).symm a, true))
    (fun b ↦ (b, false))
  left_inv := by
    rintro ⟨upper, antipodal⟩
    cases antipodal <;> simp
  right_inv := by
    intro a
    cases a <;> simp

/-- Each compact chart boundary point has exactly its actual local
broken insertion in the common selected operation family. -/
def compactChartBoundaryEquivLocalBroken
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    ((𝓡∂ 1).boundary ClosedPhaseArcs) ≃ range (toLocalUnaryBroken D discs i) :=
  closedPhaseEndpointsEquiv.symm.trans ((endTagEquiv i).trans
    (Equiv.ofInjective _ (toLocalUnaryBroken_injective D discs i)))

private theorem sectorTrajectoryEquiv_apply (i : Fin 3) (upper : Bool) :
    antipodalSectorTrajectoryEquiv i upper = antipodalSectorTrajectory i upper := by
  rfl

theorem compactChartBoundaryEquivLocalBroken_apply
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3)
    (upper antipodal : Bool) :
    (compactChartBoundaryEquivLocalBroken D discs i (closedPhaseEndpointsEquiv (upper, antipodal))).val =
      if antipodal then toMorseBroken D discs i (antipodalSectorTrajectory i upper)
      else toCollisionBroken D discs i upper := by
  simp only [compactChartBoundaryEquivLocalBroken, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases antipodal <;> simp [endTagEquiv, toLocalUnaryBroken, sectorTrajectoryEquiv_apply]

theorem compactChartBoundaryIntegralClass
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3)
    (z : (𝓡∂ 1).boundary ClosedPhaseArcs) :
    (withCollisionEntries D discs).brokenClass ![0] 0
      (compactChartBoundaryEquivLocalBroken D discs i z).val = trineDiagonalBasis i := by
  obtain ⟨b, hb⟩ := (compactChartBoundaryEquivLocalBroken D discs i z).property
  rw [← hb]
  exact toLocalUnaryBroken_class D discs i b

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
