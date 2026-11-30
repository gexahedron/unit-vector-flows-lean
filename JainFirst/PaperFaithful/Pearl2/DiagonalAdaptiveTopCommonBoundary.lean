module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonTopology
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumActualBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumActualBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact

/-! Both actual unary compactifications use the same chosen minimum nullary piece. -/

public noncomputable section

open Function Set Topology
open scoped Fact.Manifold Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private def earlierEnds (D : Family) (i : Fin 3) : TopCommonPhysicalEnd D i ≃ TopPhysicalEnd D i :=
  Equiv.sumCongr (Equiv.refl _) ((targetTag i).symm.trans (Equiv.ofInjective _ (topCollisionTarget_injective i)))

private def earlierTotalEnds (D : Family) : TopCommonPhysicalEnds D ≃ TopSelectedPhysicalEnds D :=
  Equiv.sigmaCongrRight (earlierEnds D)

private theorem compactification_transport {Λ E F : Type} {I J : Λ → Type}
    [∀ B, TopologicalSpace (I B)] [∀ B, TopologicalSpace (J B)]
    {oldClass : E → Λ} {newClass : F → Λ} (gI : ∀ B, J B ≃ₜ I B) (gF : F ≃ E)
    (hF : ∀ f, oldClass (gF f) = newClass f)
    (hc : PSS.BoundaryCompactification I oldClass) :
    PSS.BoundaryCompactification J newClass := by
  intro B
  let A := {a : E // oldClass a = B}
  let U := {a : F // newClass a = B}
  let X := I B ⊕ A
  let Y := J B ⊕ U
  obtain ⟨top, charts, hcompact, ht2, hopen, hdense, hboundary⟩ := hc B
  let : TopologicalSpace X := top
  let : ChartedSpace (EuclideanHalfSpace 1) X := charts
  let : CompactSpace X := hcompact
  let : T2Space X := ht2
  let eF : U ≃ A := gF.subtypeEquiv (fun f ↦ by rw [hF f])
  let e : Y ≃ X := Equiv.sumCongr (gI B).toEquiv eF
  let ytop : TopologicalSpace Y := .induced e top
  let : TopologicalSpace Y := ytop
  let h : Y ≃ₜ X := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let ycharts := chartsBefore h
  let : ChartedSpace (EuclideanHalfSpace 1) Y := ycharts
  have hcomp : (h : Y → X) ∘ (Sum.inl : J B → Y) = (Sum.inl : I B → X) ∘ gI B := rfl
  have hden : DenseRange ((h : Y → X) ∘ (Sum.inl : J B → Y)) := by
    rw [hcomp, denseRange_iff_closure_range, range_comp, (gI B).surjective.range_eq, image_univ]
    exact denseRange_iff_closure_range.1 hdense
  refine ⟨ytop, ycharts, h.symm.compactSpace, h.symm.t2Space, ?_, ?_, ?_⟩
  · apply h.comp_isOpenEmbedding_iff.1
    rw [hcomp]
    exact hopen.comp (gI B).isOpenEmbedding
  · simpa only [comp_def, Homeomorph.symm_apply_apply] using
      h.symm.surjective.denseRange.comp hden h.symm.continuous
  · change (h : Y → X) ⁻¹' (𝓡∂ 1).boundary X = range (Sum.inr : U → Y)
    rw [hboundary]
    ext a
    rcases a with a | a
    · change Sum.inl (gI B a) ∈ range (Sum.inr : A → X) ↔ Sum.inl a ∈ range (Sum.inr : U → Y)
      constructor <;> rintro ⟨a, h⟩ <;> cases h
    · change Sum.inr (eF a) ∈ range (Sum.inr : A → X) ↔ Sum.inr a ∈ range (Sum.inr : U → Y)
      exact ⟨fun _ ↦ mem_range_self a, fun _ ↦ mem_range_self (eF a)⟩

theorem topCommonPhysicalBoundaryCompactification (D : Family) :
    PSS.BoundaryCompactification TopCommonActualInterior (topCommonEndClass D) :=
  compactification_transport topCommonInteriorHomeomorph (earlierTotalEnds D) (fun _ ↦ rfl)
    (topSelectedBoundaryCompactification D)

theorem topCommonClassPreservingGluing (D : Family) :
    PSS.ClassPreservingGluing (topCommonEndClass D)
      ((withTopMinimumCommonCollisions D).brokenClass ![3] 3) :=
  ⟨topCommonEndEquivBroken D, fun a ↦ (topCommonEndEquivBroken_class D a).symm⟩

theorem topCommonActualBoundaryCompactification (D : Family) :
    PSS.BoundaryCompactification TopCommonActualInterior ((withTopMinimumCommonCollisions D).brokenClass ![3] 3) := by
  refine compactification_transport (fun _ ↦ Homeomorph.refl _) (topCommonEndEquivBroken D).symm
    (fun a ↦ ?_) (topCommonPhysicalBoundaryCompactification D)
  rw [← topCommonEndEquivBroken_class, Equiv.apply_symm_apply]

theorem minimumCommonActualBoundaryCompactification (D : Family) :
    PSS.BoundaryCompactification MinimumActualInterior ((withTopMinimumCommonCollisions D).brokenClass ![0] 0) := by
  refine compactification_transport (fun _ ↦ Homeomorph.refl _) (minimumBrokenEquivCommon D).symm
    (fun a ↦ ?_) (minimumActualBoundaryCompactification D)
  rw [← minimumBrokenEquivCommon_class, Equiv.apply_symm_apply]

/-- The selected minimum and top expected-one unary fibres compactify with
the broken components of one operation selector.
Full trine acceptance requires a `BoundaryData (withTopMinimumCommonCollisions D)`
extending these physical choices to every slot, together with its `Accepted` proof
and a realization by the common native data. -/
theorem topMinimumCommonCompactifications (D : Family) :
    PSS.BoundaryCompactification MinimumActualInterior ((withTopMinimumCommonCollisions D).brokenClass ![0] 0) ∧
    PSS.BoundaryCompactification TopCommonActualInterior ((withTopMinimumCommonCollisions D).brokenClass ![3] 3) :=
  ⟨minimumCommonActualBoundaryCompactification D, topCommonActualBoundaryCompactification D⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
