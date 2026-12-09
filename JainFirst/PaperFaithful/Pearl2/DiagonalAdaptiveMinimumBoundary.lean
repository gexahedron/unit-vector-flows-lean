module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumChart
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumExhaustion
public import JainFirst.PSSClassCounts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumExhaustion
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryLocalBoundaryRealization

/-! The complete compactified minimum unary slot of the chosen adapted family. -/

public noncomputable section

open Function Set Topology
open scoped Classical Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- The actual native interior quotient, labelled by its original integral class. -/
abbrev MinimumInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, Fibre i.val

private def diagonalInterior {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) : MinimumInterior B ≃ₜ Fibre i := by
  letI := diagonalUnique i hi
  refine ⟨Equiv.uniqueSigma (fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ Fibre j.val), ?_, ?_⟩
  · apply continuous_sigma
    intro j
    have hj : j = ⟨i, hi⟩ := Unique.eq_default j
    subst j
    change Continuous (fun a : Fibre i ↦ a)
    exact continuous_id
  · exact continuous_sigmaMk (σ := fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ Fibre j.val)
      (i := ⟨i, hi⟩)

private def diagonalEnds {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) : {a : MinimumEnd // minimumEndClass a = B} ≃ PhysicalEnds := by
  letI := diagonalUnique i hi
  exact (Equiv.subtypeSigmaEquiv (fun _ : Fin 3 ↦ PhysicalEnds)
    (fun j ↦ trineDiagonalBasis j = B)).trans (Equiv.uniqueSigma _)

private theorem embedFibre_range (i : Fin 3) :
    range (embedFibre i) = ((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ := by
  rw [show embedFibre i = embedMinimumFibre i ∘ fibreHomeomorphMinimum i from rfl,
    range_comp, (fibreHomeomorphMinimum i).surjective.range_eq, image_univ]
  exact embedMinimumFibre_range i

/-- The classwise geometric compactification with the physical quotient topology
and the actual new shifted-trajectory labels at the antipodal endpoints. -/
theorem minimumBoundaryCompactification : PSS.BoundaryCompactification MinimumInterior minimumEndClass := by
  intro B
  let E := {a : MinimumEnd // minimumEndClass a = B}
  let S := MinimumInterior B ⊕ E
  by_cases hb : ∃ i : Fin 3, trineDiagonalBasis i = B
  · obtain ⟨i, hi⟩ := hb
    let ei := diagonalInterior i hi
    let ee := diagonalEnds i hi
    let e : S ≃ ClosedPhaseArcs := (Equiv.sumCongr ei.toEquiv ee).trans (compactChart i)
    let top : TopologicalSpace S := .induced e inferInstance
    let : TopologicalSpace S := top
    let g : S ≃ₜ ClosedPhaseArcs := e.toHomeomorphOfIsInducing ⟨rfl⟩
    let cs := pullbackCharts g
    let : ChartedSpace (EuclideanHalfSpace 1) S := cs
    have he : (g : S → ClosedPhaseArcs) ∘ (Sum.inl : MinimumInterior B → S) = embedFibre i ∘ ei :=
      funext fun q ↦ compactChart_interior i (ei q)
    have hd : DenseRange ((g : S → ClosedPhaseArcs) ∘ (Sum.inl : MinimumInterior B → S)) := by
      rw [he]
      exact (embedFibre_dense i).comp ei.surjective.denseRange (embedFibre_open i).continuous
    refine ⟨top, cs, g.symm.compactSpace, g.symm.t2Space, ?_, ?_, ?_⟩
    · apply g.comp_isOpenEmbedding_iff.1
      rw [he]
      exact (embedFibre_open i).comp ei.isOpenEmbedding
    · simpa only [comp_def, Homeomorph.symm_apply_apply] using
        g.symm.surjective.denseRange.comp hd g.symm.continuous
    · rw [pullbackCharts_boundary g]
      ext u
      cases u with
      | inl q =>
        have hp : g (Sum.inl q) ∈ range (embedFibre i) := ⟨ei q, (congrFun he q).symm⟩
        rw [embedFibre_range] at hp
        refine ⟨fun h ↦ (hp h).elim, ?_⟩
        rintro ⟨_, h⟩
        cases h
      | inr q =>
        have hp : g (Sum.inr q) = ((chartBoundaryEquiv i).symm (ee q)).val :=
          compactChart_endpoint i (ee q)
        refine ⟨fun _ ↦ mem_range_self q, fun _ ↦ ?_⟩
        change g (Sum.inr q) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs
        rw [hp]
        exact ((chartBoundaryEquiv i).symm (ee q)).property
  · let : IsEmpty (MinimumInterior B) := ⟨fun a ↦ hb ⟨a.1.val, a.1.property⟩⟩
    let : IsEmpty E := ⟨fun a ↦ hb ⟨a.val.1, a.property⟩⟩
    let : IsEmpty S := inferInstance
    let : TopologicalSpace E := ⊥
    let top : TopologicalSpace S := inferInstance
    let : TopologicalSpace S := top
    let cs := ChartedSpace.empty (EuclideanHalfSpace 1) S
    let : ChartedSpace (EuclideanHalfSpace 1) S := cs
    refine ⟨top, cs, inferInstance, inferInstance, IsOpenEmbedding.inl, ?_, ?_⟩
    · exact fun p ↦ (IsEmpty.false p).elim
    · ext p
      exact (IsEmpty.false p).elim

/-- The exact fixed minimum slot of the mixed family has the native
compactification and the entire class-preserving broken carrier. -/
theorem minimumBoundaryRealization (D : Family) :
    PSS.BoundaryCompactification MinimumInterior minimumEndClass ∧
      PSS.ClassPreservingGluing minimumEndClass ((withMinimumCollisions D).brokenClass ![0] 0) :=
  ⟨minimumBoundaryCompactification, minimumClassPreservingGluing D⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
