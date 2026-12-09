module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopShiftPhase
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteSectors
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopBroken
public import JainFirst.PSSClassCounts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopShiftPhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumActualBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-! The compact phase chart of the fixed top slot and its exact physical endpoints. -/

public noncomputable section

open Complex Function Set TauCeti Topology
open JainFirst.Floer
open scoped Classical Fact.Manifold Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection FirstUnaryMarkCollision FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private def twoFiniteSectors (i : Fin 3) : Bool ≃ TopMorseTail := by
  have hi : Injective (topFiniteSectorTail i) := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (topFiniteSectorTail_ne i h).elim
    · exact (topFiniteSectorTail_ne i h.symm).elim
    · rfl
  let e := topMorseTailEquivSigns.symm
  have hs := Finite.surjective_of_injective (e.injective.comp hi)
  exact Equiv.ofBijective (topFiniteSectorTail i) ⟨hi, fun a ↦ by
    obtain ⟨b, hb⟩ := hs (e a)
    exact ⟨b, e.injective hb⟩⟩

private theorem topCollisionTarget_injective (i : Fin 3) : Injective (topCollisionTarget i) := by
  intro a b h
  have hp := congrArg (fun q : TwoMarkedStableDisc ↦ q.tree.mark.val) h
  change (((ghostInputPosition a : discBoundary) : ℂ) : OnePoint ℂ) =
    (((ghostInputPosition b : discBoundary) : ℂ) : OnePoint ℂ) at hp
  have he := congrArg Complex.im (OnePoint.coe_injective hp)
  cases a <;> cases b <;> first | rfl | norm_num [ghostInputPosition] at he

abbrev TopFiniteEnd (D : Family) (i : Fin 3) :=
  {a : TopWholeUnaryBroken D // (withMinimumCollisions D).brokenClass ![3] 3 a.val = trineDiagonalBasis i}

private def finiteEndOfTail (D : Family) (i : Fin 3) (a : TopMorseTail) : TopFiniteEnd D i :=
  ⟨topWholeUnaryBrokenEquiv D (i, a), topWholeUnaryBrokenEquiv_class D (i, a)⟩

private def finiteEndEquiv (D : Family) (i : Fin 3) : TopMorseTail ≃ TopFiniteEnd D i := by
  let e := topWholeUnaryBrokenEquiv D
  refine Equiv.ofBijective (finiteEndOfTail D i) ⟨?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective a
    rw [topWholeUnaryBrokenEquiv_class] at ha
    obtain rfl := trineDiagonalBasis.injective ha
    exact ⟨t, Subtype.ext rfl⟩

/-- The endpoints are the entire actual two-unary-piece broken fibre in this
class and the two actual two-marked stable collision trees. -/
abbrev TopPhysicalEnd (D : Family) (i : Fin 3) := TopFiniteEnd D i ⊕ range (topCollisionTarget i)

private def chartEndEquiv (D : Family) (i : Fin 3) :
    ((𝓡∂ 1).boundary ClosedPhaseArcs) ≃ TopPhysicalEnd D i := by
  let ie := Equiv.ofInjective (topCollisionTarget i) (topCollisionTarget_injective i)
  let fe := (twoFiniteSectors i).trans (finiteEndEquiv D i)
  refine closedPhaseEndpointsEquiv.symm.trans ⟨?_, ?_, ?_, ?_⟩
  · exact fun a ↦ if a.2 then .inl (fe a.1) else .inr (ie a.1)
  · exact Sum.elim (fun a ↦ (fe.symm a, true)) (fun a ↦ (ie.symm a, false))
  · rintro ⟨a, b⟩; cases b <;> simp
  · intro a; cases a <;> simp

private def topChart (D : Family) (i : Fin 3) : TopPhaseFibre i ⊕ TopPhysicalEnd D i ≃ ClosedPhaseArcs :=
  ((Equiv.sumComm _ _).trans (Equiv.sumCongr (chartEndEquiv D i).symm
    (topPhaseHomeomorphChartInterior i).toEquiv)).trans (Equiv.Set.sumCompl _)

private theorem topChart_interior (D : Family) (i : Fin 3) (a : TopPhaseFibre i) :
    topChart D i (.inl a) = (topPhaseHomeomorphChartInterior i a).val := by
  simp [topChart]

/-- The closed phase intervals compactify the exact observed physical
interior with the actual fixed-profile finite and stable endpoints. -/
theorem topPhysicalPhaseCompactification (D : Family) (i : Fin 3) :
    PSS.BoundaryCompactification (fun _ : Unit ↦ TopPhaseFibre i) (fun _ : TopPhysicalEnd D i ↦ ()) := by
  intro B
  cases B
  let E := {a : TopPhysicalEnd D i // () = ()}
  let X := TopPhaseFibre i ⊕ E
  let eE : E ≃ TopPhysicalEnd D i :=
    ⟨Subtype.val, fun a ↦ ⟨a, rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let e : X ≃ ClosedPhaseArcs := (Equiv.sumCongr (Equiv.refl _) eE).trans (topChart D i)
  let htop : TopologicalSpace X := .induced e inferInstance
  let : TopologicalSpace X := htop
  let g : X ≃ₜ ClosedPhaseArcs := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let charts := chartsBefore g
  let : ChartedSpace (EuclideanHalfSpace 1) X := charts
  have hop (a : TopPhaseFibre i) : g (.inl a) = (topPhaseHomeomorphChartInterior i a).val :=
    topChart_interior D i a
  have hroute : (g : X → ClosedPhaseArcs) ∘ (Sum.inl : TopPhaseFibre i → X) =
      Subtype.val ∘ topPhaseHomeomorphChartInterior i := funext hop
  let p := (topShiftedPhaseHomeomorph i).trans (FirstUnaryMorseBoundary.minimumFibreHomeomorphPhase i).symm
  have hroute' : (g : X → ClosedPhaseArcs) ∘ (Sum.inl : TopPhaseFibre i → X) =
      FirstUnaryMorseBoundary.embedMinimumFibre i ∘ p := by
    rw [hroute]
    rfl
  have hd : DenseRange ((g : X → ClosedPhaseArcs) ∘ (Sum.inl : TopPhaseFibre i → X)) := by
    rw [hroute']
    exact (FirstUnaryMorseBoundary.embedMinimumFibre_dense i).comp p.surjective.denseRange
      (FirstUnaryMorseBoundary.embedMinimumFibre_open i).continuous
  refine ⟨htop, charts, g.symm.compactSpace, g.symm.t2Space, ?_, ?_, ?_⟩
  · apply g.comp_isOpenEmbedding_iff.1
    rw [hroute']
    exact (FirstUnaryMorseBoundary.embedMinimumFibre_open i).comp p.isOpenEmbedding
  · simpa only [comp_def, Homeomorph.symm_apply_apply] using
      g.symm.surjective.denseRange.comp hd g.symm.continuous
  · change (g : X → ClosedPhaseArcs) ⁻¹' (𝓡∂ 1).boundary ClosedPhaseArcs = range (Sum.inr : E → X)
    ext a
    rcases a with a | a
    · change g (.inl a) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs ↔ _
      rw [hop]
      refine ⟨fun h ↦ ((topPhaseHomeomorphChartInterior i a).property h).elim, ?_⟩
      rintro ⟨b, h⟩
      cases h
    · have h : g (.inr a) = ((chartEndEquiv D i).symm (eE a)).val := by
        change topChart D i (.inr (eE a)) = _
        simp [topChart]
      change g (.inr a) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs ↔ _
      rw [h]
      exact ⟨fun _ ↦ mem_range_self a, fun _ ↦ ((chartEndEquiv D i).symm (eE a)).property⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
