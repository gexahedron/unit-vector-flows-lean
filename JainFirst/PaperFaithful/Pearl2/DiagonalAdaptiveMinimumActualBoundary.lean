module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumInteriorCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PSSClassCounts

/-! The one-dimensional minimum slot, with all actual interior strings and broken pieces. -/

public noncomputable section

open Function Set TauCeti Topology
open scoped Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

abbrev MinimumActualInterior (B : IntegralTrineRelativeSecondHomology) :=
  {a : MinimumStringFibre // a.2.val.relClass = B}

@[expose] def minimumClassEquiv (B : IntegralTrineRelativeSecondHomology) :
    MinimumInterior B ≃ MinimumActualInterior B :=
  (Equiv.subtypeSigmaEquiv (fun i : Fin 3 ↦ Fibre i) (fun i ↦ trineDiagonalBasis i = B)).symm.trans
    (minimumInteriorStringEquiv.subtypeEquiv (fun a ↦ by rw [minimumInteriorStringEquiv_class]))

/-- The topology on actual strings is the quotient topology of their physical
marked disc and two actual compact-open rays. -/
instance minimumActualInteriorTopology (B : IntegralTrineRelativeSecondHomology) :
    TopologicalSpace (MinimumActualInterior B) :=
  .induced (minimumClassEquiv B).symm inferInstance

def minimumInteriorClassHomeomorph (B : IntegralTrineRelativeSecondHomology) :
    MinimumInterior B ≃ₜ MinimumActualInterior B :=
  ((minimumClassEquiv B).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

@[instance_reducible] private def chartsBefore {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 1) Y] (e : X ≃ₜ Y) :
    ChartedSpace (EuclideanHalfSpace 1) X := by
  let c (x : X) := e.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 1) (e x))
  refine ⟨range c, c, ?_, fun x ↦ mem_range_self x⟩
  intro x
  simp [c, mem_chart_source]

/-- The entire actual expected-one minimum string fibre compactifies with
exactly the entire broken carrier of this same selected minimum slot. -/
theorem minimumActualBoundaryCompactification (D : Family) :
    PSS.BoundaryCompactification MinimumActualInterior ((withMinimumCollisions D).brokenClass ![0] 0) := by
  intro B
  let E := {a : MinimumEnd // minimumEndClass a = B}
  let F := {a : (withMinimumCollisions D).Broken ![0] 0 // (withMinimumCollisions D).brokenClass ![0] 0 a = B}
  let X := MinimumInterior B ⊕ E
  let Y := MinimumActualInterior B ⊕ F
  obtain ⟨xh, xc, hcompact, ht₂, hopen, hdense, hboundary⟩ := minimumBoundaryCompactification B
  let : TopologicalSpace X := xh
  let : ChartedSpace (EuclideanHalfSpace 1) X := xc
  let : CompactSpace X := hcompact
  let : T2Space X := ht₂
  let eI := (minimumInteriorClassHomeomorph B).symm
  let eB : F ≃ E := ((minimumEndEquivBroken D).subtypeEquiv (fun a ↦ by
    rw [← minimumEndToBroken_class D a]; rfl)).symm
  let e : Y ≃ X := Equiv.sumCongr eI.toEquiv eB
  let ytop : TopologicalSpace Y := .induced e xh
  let : TopologicalSpace Y := ytop
  let g : Y ≃ₜ X := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let yc := chartsBefore g
  let : ChartedSpace (EuclideanHalfSpace 1) Y := yc
  have hcomp : (g : Y → X) ∘ (Sum.inl : MinimumActualInterior B → Y) =
      (Sum.inl : MinimumInterior B → X) ∘ eI := rfl
  have hden : DenseRange ((g : Y → X) ∘ (Sum.inl : MinimumActualInterior B → Y)) := by
    rw [hcomp, denseRange_iff_closure_range, range_comp, eI.surjective.range_eq, image_univ]
    exact denseRange_iff_closure_range.1 hdense
  refine ⟨ytop, yc, g.symm.compactSpace, g.symm.t2Space, ?_, ?_, ?_⟩
  · apply g.comp_isOpenEmbedding_iff.1
    rw [hcomp]
    exact hopen.comp eI.isOpenEmbedding
  · simpa only [comp_def, Homeomorph.symm_apply_apply] using
      g.symm.surjective.denseRange.comp hden g.symm.continuous
  · change (g : Y → X) ⁻¹' (𝓡∂ 1).boundary X = range (Sum.inr : F → Y)
    rw [hboundary]
    ext a
    rcases a with a | a
    · change Sum.inl (eI a) ∈ range (Sum.inr : E → X) ↔ Sum.inl a ∈ range (Sum.inr : F → Y)
      constructor <;> rintro ⟨a, h⟩ <;> cases h
    · change Sum.inr (eB a) ∈ range (Sum.inr : E → X) ↔ Sum.inr a ∈ range (Sum.inr : F → Y)
      exact ⟨fun _ ↦ mem_range_self a, fun _ ↦ mem_range_self (eB a)⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
