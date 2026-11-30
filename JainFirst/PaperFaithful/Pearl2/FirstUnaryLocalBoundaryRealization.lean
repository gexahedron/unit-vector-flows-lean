module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
public import JainFirst.PSSClassCounts
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-!
# The existing compactification contract for the physical local unary stratum

This is the actual Maslov-two minimum-to-minimum carrier. The class
index picks its diagonal summand, the chart topology is the native
interior topology, and the labels are the full integral classes.
-/

public noncomputable section

open Function Set TauCeti Topology
open JainFirst.Floer
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- The actual unbroken local fibres, labeled by their full integral class. -/
abbrev MinimumLocalInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, MinimumFibre i.val

/-- The actual local ends in every diagonal class of the same selected family. -/
abbrev MinimumLocalEnds (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :=
  Σ i : Fin 3, range (toLocalUnaryBroken D discs i)

def minimumLocalEndClass (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (a : MinimumLocalEnds D discs) : IntegralTrineRelativeSecondHomology :=
  trineDiagonalBasis a.1

def minimumLocalEndToBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (a : MinimumLocalEnds D discs) : (withCollisionEntries D discs).Broken ![0] 0 :=
  a.2.val

theorem minimumLocalEndToBroken_class (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (a : MinimumLocalEnds D discs) :
    (withCollisionEntries D discs).brokenClass ![0] 0 (minimumLocalEndToBroken D discs a) =
      minimumLocalEndClass D discs a := by
  obtain ⟨t, ht⟩ := a.2.property
  unfold minimumLocalEndToBroken minimumLocalEndClass
  rw [← ht]
  exact toLocalUnaryBroken_class D discs a.1 t

private theorem minimumLocalEndToBroken_injective (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    Injective (minimumLocalEndToBroken D discs) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hB := congrArg ((withCollisionEntries D discs).brokenClass ![0] 0) h
  rw [minimumLocalEndToBroken_class, minimumLocalEndToBroken_class] at hB
  have hij : i = j := trineDiagonalBasis.injective hB
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h)

/-- The local glued pieces are exactly the geometric image in the
chosen operation family's broken fibre. -/
theorem minimumLocalClassPreservingGluing (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    PSS.ClassPreservingGluing (minimumLocalEndClass D discs)
      (fun a : range (minimumLocalEndToBroken D discs) ↦
        (withCollisionEntries D discs).brokenClass ![0] 0 a.val) := by
  refine ⟨Equiv.ofInjective _ (minimumLocalEndToBroken_injective D discs), fun a ↦ ?_⟩
  exact (minimumLocalEndToBroken_class D discs a).symm

@[instance_reducible] private def diagonalUnique {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) : Unique {j : Fin 3 // trineDiagonalBasis j = B} :=
  ⟨⟨i, hi⟩, fun j ↦ Subtype.ext (trineDiagonalBasis.injective (j.property.trans hi.symm))⟩

private def diagonalInteriorHomeomorph {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) : MinimumLocalInterior B ≃ₜ MinimumFibre i := by
  letI := diagonalUnique i hi
  refine ⟨Equiv.uniqueSigma (fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ MinimumFibre j.val),
    ?_, ?_⟩
  · apply continuous_sigma
    intro j
    have hj : j = ⟨i, hi⟩ := Unique.eq_default j
    subst j
    change Continuous (fun a : MinimumFibre i ↦ a)
    exact continuous_id
  · change Continuous (fun a : MinimumFibre i ↦ (⟨⟨i, hi⟩, a⟩ : MinimumLocalInterior B))
    exact continuous_sigmaMk (σ := fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ MinimumFibre j.val)
      (i := ⟨i, hi⟩)

private def diagonalEndEquiv (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    {B : IntegralTrineRelativeSecondHomology} (i : Fin 3) (hi : trineDiagonalBasis i = B) :
    {a : MinimumLocalEnds D discs // minimumLocalEndClass D discs a = B} ≃
      range (toLocalUnaryBroken D discs i) := by
  letI := diagonalUnique i hi
  exact (Equiv.subtypeSigmaEquiv (fun j ↦ range (toLocalUnaryBroken D discs j))
    (fun j ↦ trineDiagonalBasis j = B)).trans (Equiv.uniqueSigma _)

@[instance_reducible] private def pullbackCharts {S : Type} [TopologicalSpace S] (e : S ≃ₜ ClosedPhaseArcs) :
    ChartedSpace (EuclideanHalfSpace 1) S := by
  let c (s : S) := e.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 1) (e s))
  refine ⟨range c, c, ?_, fun s ↦ mem_range_self s⟩
  intro s
  simp [c, mem_chart_source]

private theorem pullbackCharts_boundary {S : Type} [TopologicalSpace S] (e : S ≃ₜ ClosedPhaseArcs) :
    letI := pullbackCharts e
    (𝓡∂ 1).boundary S = e ⁻¹' (𝓡∂ 1).boundary ClosedPhaseArcs := by
  rfl

/-- The fixed minimum unary stratum satisfies the existing classwise
compactification contract with its actual interior topology. -/
theorem minimumLocalBoundaryCompactification (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    PSS.BoundaryCompactification MinimumLocalInterior (minimumLocalEndClass D discs) := by
  intro B
  let E := {a : MinimumLocalEnds D discs // minimumLocalEndClass D discs a = B}
  let S := MinimumLocalInterior B ⊕ E
  by_cases hb : ∃ i : Fin 3, trineDiagonalBasis i = B
  · obtain ⟨i, hi⟩ := hb
    let ei := diagonalInteriorHomeomorph i hi
    let ee := diagonalEndEquiv D discs i hi
    let e : S ≃ ClosedPhaseArcs :=
      (Equiv.sumCongr ei.toEquiv ee).trans (compactChartRealization D discs i)
    let top : TopologicalSpace S := .induced e inferInstance
    let : TopologicalSpace S := top
    let g : S ≃ₜ ClosedPhaseArcs := e.toHomeomorphOfIsInducing ⟨rfl⟩
    let cs := pullbackCharts g
    let : ChartedSpace (EuclideanHalfSpace 1) S := cs
    have he : (g : S → ClosedPhaseArcs) ∘ (Sum.inl : MinimumLocalInterior B → S) =
        embedMinimumFibre i ∘ ei :=
      funext fun q ↦ compactChartRealization_interior D discs i (ei q)
    have hd : DenseRange ((g : S → ClosedPhaseArcs) ∘ (Sum.inl : MinimumLocalInterior B → S)) := by
      rw [he]
      exact (embedMinimumFibre_dense i).comp ei.surjective.denseRange (embedMinimumFibre_open i).continuous
    refine ⟨top, cs, g.symm.compactSpace, g.symm.t2Space, ?_, ?_, ?_⟩
    · apply g.comp_isOpenEmbedding_iff.1
      rw [he]
      exact (embedMinimumFibre_open i).comp ei.isOpenEmbedding
    · simpa only [comp_def, Homeomorph.symm_apply_apply] using
        g.symm.surjective.denseRange.comp hd g.symm.continuous
    · rw [pullbackCharts_boundary g]
      ext u
      cases u with
      | inl q =>
        have hp : g (Sum.inl q) ∈ range (embedMinimumFibre i) := ⟨ei q, (congrFun he q).symm⟩
        rw [embedMinimumFibre_range] at hp
        constructor
        · exact fun h ↦ (hp h).elim
        · rintro ⟨_, h⟩
          cases h
      | inr q =>
        have hp : g (Sum.inr q) =
            ((compactChartBoundaryEquivLocalBroken D discs i).symm (ee q)).val :=
          compactChartRealization_boundary D discs i (ee q)
        refine ⟨fun _ ↦ mem_range_self q, fun _ ↦ ?_⟩
        change g (Sum.inr q) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs
        rw [hp]
        exact ((compactChartBoundaryEquivLocalBroken D discs i).symm (ee q)).property
  · let : IsEmpty (MinimumLocalInterior B) := ⟨fun a ↦ hb ⟨a.1.val, a.1.property⟩⟩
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

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
