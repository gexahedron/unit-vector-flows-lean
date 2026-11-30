module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryLocalBoundaryRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-! The topology and integral end comparison of the selected top slot. -/

public noncomputable section

open Function Set Topology
open scoped Classical Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- The actual normalized top-interior observation in each integral class.
The phase coordinate is homeomorphic to the physical compact-open maps. -/
abbrev TopSelectedInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, TopPhaseFibre i.val

private def topDiagonalInterior {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) : TopSelectedInterior B ≃ₜ TopPhaseFibre i := by
  letI := diagonalUnique i hi
  refine ⟨Equiv.uniqueSigma (fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ TopPhaseFibre j.val), ?_, ?_⟩
  · apply continuous_sigma
    intro j
    have hj : j = ⟨i, hi⟩ := Unique.eq_default j
    subst j
    change Continuous (fun a : TopPhaseFibre i ↦ a)
    exact continuous_id
  · exact continuous_sigmaMk (σ := fun j : {j : Fin 3 // trineDiagonalBasis j = B} ↦ TopPhaseFibre j.val)
      (i := ⟨i, hi⟩)

private def topDiagonalEnds (D : Family) {B : IntegralTrineRelativeSecondHomology} (i : Fin 3)
    (hi : trineDiagonalBasis i = B) :
    {a : TopSelectedPhysicalEnds D // topSelectedPhysicalEndClass D a = B} ≃ TopPhysicalEnd D i := by
  letI := diagonalUnique i hi
  exact (Equiv.subtypeSigmaEquiv (TopPhysicalEnd D) (fun j ↦ trineDiagonalBasis j = B)).trans (Equiv.uniqueSigma _)

/-- The classwise compact phase charts retain the native interior topology
and all literal finite and stable ends. -/
theorem topSelectedBoundaryCompactification (D : Family) :
    PSS.BoundaryCompactification TopSelectedInterior (topSelectedPhysicalEndClass D) := by
  intro B
  let E := {a : TopSelectedPhysicalEnds D // topSelectedPhysicalEndClass D a = B}
  let S := TopSelectedInterior B ⊕ E
  by_cases hb : ∃ i : Fin 3, trineDiagonalBasis i = B
  · obtain ⟨i, hi⟩ := hb
    let ei := topDiagonalInterior i hi
    let ee := topDiagonalEnds D i hi
    let e : S ≃ ClosedPhaseArcs := (Equiv.sumCongr ei.toEquiv ee).trans (topChart D i)
    let top : TopologicalSpace S := .induced e inferInstance
    let : TopologicalSpace S := top
    let g : S ≃ₜ ClosedPhaseArcs := e.toHomeomorphOfIsInducing ⟨rfl⟩
    let cs := chartsBefore g
    let : ChartedSpace (EuclideanHalfSpace 1) S := cs
    let p := (topShiftedPhaseHomeomorph i).trans (minimumFibreHomeomorphPhase i).symm
    have hphase (a : TopSelectedInterior B) : g (.inl a) = (topPhaseHomeomorphChartInterior i (ei a)).val :=
      topChart_interior D i (ei a)
    have hr : (g : S → ClosedPhaseArcs) ∘ (Sum.inl : TopSelectedInterior B → S) =
        embedMinimumFibre i ∘ p ∘ ei := by
      funext a
      rw [comp_apply, hphase]
      rfl
    have hd : DenseRange ((g : S → ClosedPhaseArcs) ∘ (Sum.inl : TopSelectedInterior B → S)) := by
      rw [hr]
      exact (embedMinimumFibre_dense i).comp (p.surjective.comp ei.surjective).denseRange
        (embedMinimumFibre_open i).continuous
    refine ⟨top, cs, g.symm.compactSpace, g.symm.t2Space, ?_, ?_, ?_⟩
    · apply g.comp_isOpenEmbedding_iff.1
      rw [hr]
      exact (embedMinimumFibre_open i).comp (p.isOpenEmbedding.comp ei.isOpenEmbedding)
    · simpa only [comp_def, Homeomorph.symm_apply_apply] using
        g.symm.surjective.denseRange.comp hd g.symm.continuous
    · change (g : S → ClosedPhaseArcs) ⁻¹' (𝓡∂ 1).boundary ClosedPhaseArcs = range (Sum.inr : E → S)
      ext a
      rcases a with a | a
      · change g (.inl a) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs ↔ _
        rw [hphase]
        refine ⟨fun h ↦ ((topPhaseHomeomorphChartInterior i (ei a)).property h).elim, ?_⟩
        rintro ⟨b, h⟩
        cases h
      · have h : g (.inr a) = ((chartEndEquiv D i).symm (ee a)).val := by
          change topChart D i (.inr (ee a)) = _
          simp [topChart]
        change g (.inr a) ∈ (𝓡∂ 1).boundary ClosedPhaseArcs ↔ _
        rw [h]
        exact ⟨fun _ ↦ mem_range_self a, fun _ ↦ ((chartEndEquiv D i).symm (ee a)).property⟩
  · let : IsEmpty (TopSelectedInterior B) := ⟨fun a ↦ hb ⟨a.1.val, a.1.property⟩⟩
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

/-- The top slot has the topology and integral end bijection used by the
paper's class-labelled boundary interface. -/
theorem topSelectedBoundaryInterface (D : Family) :
    PSS.BoundaryCompactification TopSelectedInterior (topSelectedPhysicalEndClass D) ∧
      PSS.ClassPreservingGluing (topSelectedPhysicalEndClass D) ((withTopCollisionPieces D).brokenClass ![3] 3) :=
  ⟨topSelectedBoundaryCompactification D, topSelectedClassPreservingGluing D⟩

theorem topSelectedBrokenBoundary_even (D : Family) :
    PSS.ClasswiseBoundaryEven ((withTopCollisionPieces D).brokenClass ![3] 3) := by
  intro B
  obtain ⟨e, he⟩ := topSelectedClassPreservingGluing D
  have h := PSS.boundaryEven_of_compactification TopSelectedInterior (topSelectedPhysicalEndClass D)
    (topSelectedBoundaryCompactification D) B
  let eB : {a : TopSelectedPhysicalEnds D // topSelectedPhysicalEndClass D a = B} ≃
      {a : (withTopCollisionPieces D).Broken ![3] 3 // (withTopCollisionPieces D).brokenClass ![3] 3 a = B} :=
    e.subtypeEquiv (fun a ↦ by rw [he a])
  rwa [Nat.card_congr eB] at h

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
