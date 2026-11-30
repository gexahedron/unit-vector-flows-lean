module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryCompactChart
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryCompactChart
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection

/-!
# Exact interior and boundary of the local physical unary chart

The complement of the manifold boundary is the whole actual unbroken
quotient. Adjoining the image of its actual local broken insertions
gives the two compact manifold charts.
-/

public noncomputable section

open Function Set Topology
open JainFirst.Floer
open scoped Fact.Manifold Manifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private theorem interiorIcc_iff (t : ClosedPhaseArc) :
    (0 < (t : ℝ) ∧ (t : ℝ) < Real.pi) ↔ t ≠ ⊥ ∧ t ≠ ⊤ := by
  constructor
  · intro ht
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst t
      exact (lt_irrefl (0 : ℝ)) ht.1
    · subst t
      exact (lt_irrefl Real.pi) ht.2
  · intro ht
    exact ⟨lt_of_le_of_ne t.property.1 (fun he ↦ ht.1 (Subtype.ext he.symm)),
      lt_of_le_of_ne t.property.2 (fun he ↦ ht.2 (Subtype.ext he))⟩

private theorem phaseArcs_range :
    range includePhaseArcs =
      (Sum.inl : ClosedPhaseArc → ClosedPhaseArcs) '' range includeArc ∪
      (Sum.inr : ClosedPhaseArc → ClosedPhaseArcs) '' range includeArc := by
  unfold includePhaseArcs
  rw [range_comp, splitOpenArcs.surjective.range_eq, image_univ]
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    cases q with
    | inl t => exact Or.inl ⟨includeArc t, ⟨t, rfl⟩, rfl⟩
    | inr t => exact Or.inr ⟨includeArc t, ⟨t, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl t, rfl⟩
    · exact ⟨Sum.inr t, rfl⟩

/-- Every point in the manifold interior belongs to the actual geometric quotient. -/
theorem embedMinimumFibre_range (i : Fin 3) :
    range (embedMinimumFibre i) = ((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ := by
  unfold embedMinimumFibre
  rw [range_comp, range_comp, (minimumFibreHomeomorphPhase i).surjective.range_eq, image_univ,
    minimumPhaseHomeomorphArcs.surjective.range_eq, image_univ, phaseArcs_range,
    ModelWithCorners.boundary_disjointUnion, boundary_Icc, includeArc_range]
  ext z
  cases z with
  | inl t => simp [interiorIcc_iff]
  | inr t => simp [interiorIcc_iff]

/-- The open part of this chart has exactly the native quotient topology. -/
def minimumFibreHomeomorphChartInterior (i : Fin 3) :
    MinimumFibre i ≃ₜ (((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ : Set ClosedPhaseArcs) :=
  (embedMinimumFibre_open i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (embedMinimumFibre_range i))

/-- Geometric representatives and actual selected broken insertions form
the whole compact chart. -/
def compactChartRealization
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    MinimumFibre i ⊕ range (toLocalUnaryBroken D discs i) ≃ ClosedPhaseArcs := by
  classical
  exact ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (compactChartBoundaryEquivLocalBroken D discs i).symm
      (minimumFibreHomeomorphChartInterior i).toEquiv)).trans (Equiv.Set.sumCompl _)

theorem compactChartRealization_interior
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3)
    (q : MinimumFibre i) :
    compactChartRealization D discs i (.inl q) = embedMinimumFibre i q := by
  classical
  simp [compactChartRealization, minimumFibreHomeomorphChartInterior, Homeomorph.setCongr]

theorem compactChartRealization_boundary
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3)
    (q : range (toLocalUnaryBroken D discs i)) :
    compactChartRealization D discs i (.inr q) =
      ((compactChartBoundaryEquivLocalBroken D discs i).symm q).val := by
  classical
  simp [compactChartRealization]

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
