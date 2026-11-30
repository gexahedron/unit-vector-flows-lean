module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSectors
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSectors
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization

/-! The two compact physical phase intervals for the new complete flow. -/

public noncomputable section

open Function Set Topology
open scoped Classical ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

abbrev AntipodalTail := trineAdaptiveField_adapted.morseTrajectorySlice
  (trineShearMorsePoint 1) (trineShearMorsePoint 0)

abbrev PhysicalEnds := AntipodalTail ⊕ Bool

private def cutEquiv : AntipodalTrajectory ≃ AntipodalTail where
  toFun a := ⟨a.val, by
    change a.val ∈ trineAdaptiveField_adapted.morseTrajectorySlice (trineShearMorsePoint 1) (trineShearMorsePoint 0)
    rw [cutSlice_eq_legacy]
    exact a.property⟩
  invFun a := ⟨a.val, by
    change a.val ∈ trineShearMorseField_adapted.morseTrajectorySlice (trineShearMorsePoint 1) (trineShearMorsePoint 0)
    rw [← cutSlice_eq_legacy]
    exact a.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def sectorTail (i : Fin 3) : Bool ≃ AntipodalTail :=
  (antipodalSectorTrajectoryEquiv i).trans cutEquiv

theorem sectorTail_point (i : Fin 3) (upper : Bool) :
    (sectorTail i upper).val = (antipodalSectorTrajectory i upper).val := by
  simp [sectorTail, cutEquiv, antipodalSectorTrajectoryEquiv]

private def endTags (i : Fin 3) : Bool × Bool ≃ PhysicalEnds where
  toFun a := if a.2 then .inl (sectorTail i a.1) else .inr a.1
  invFun := Sum.elim (fun a ↦ ((sectorTail i).symm a, true)) (fun b ↦ (b, false))
  left_inv := by rintro ⟨upper, tail⟩; cases tail <;> simp
  right_inv := by intro a; cases a <;> simp

def chartBoundaryEquiv (i : Fin 3) : ((𝓡∂ 1).boundary ClosedPhaseArcs) ≃ PhysicalEnds :=
  closedPhaseEndpointsEquiv.symm.trans (endTags i)

theorem chartBoundaryEquiv_apply (i : Fin 3) (upper tail : Bool) :
    chartBoundaryEquiv i (closedPhaseEndpointsEquiv (upper, tail)) =
      if tail then .inl (sectorTail i upper) else .inr upper := by
  simp [chartBoundaryEquiv, endTags]

private def chartInteriorEquiv (i : Fin 3) : Fibre i ≃ₜ
    (((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ : Set ClosedPhaseArcs) :=
  (fibreHomeomorphMinimum i).trans (minimumFibreHomeomorphChartInterior i)

def compactChart (i : Fin 3) : Fibre i ⊕ PhysicalEnds ≃ ClosedPhaseArcs :=
  ((Equiv.sumComm _ _).trans (Equiv.sumCongr (chartBoundaryEquiv i).symm
    (chartInteriorEquiv i).toEquiv)).trans (Equiv.Set.sumCompl _)

theorem compactChart_interior (i : Fin 3) (a : Fibre i) :
    compactChart i (.inl a) = embedFibre i a := by
  simp [compactChart, chartInteriorEquiv, embedFibre, minimumFibreHomeomorphChartInterior, Homeomorph.setCongr]

theorem compactChart_endpoint (i : Fin 3) (a : PhysicalEnds) :
    compactChart i (.inr a) = ((chartBoundaryEquiv i).symm a).val := by
  simp [compactChart]

/-- The actual midpoint cuts converge to the marked end in this compact phase chart. -/
theorem compactChart_antipodal_tail (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in Filter.atTop, phaseSector (w n) = upper)
    (hlim : Filter.Tendsto (fun n ↦ (w n).val) Filter.atTop (𝓝 (-1 : Circle)))
    (τ : ℕ → ℝ) (hcut : ∀ᶠ n in Filter.atTop,
      trineShearMorseFunction (trineAdaptiveField_adapted.flow (τ n) (Incidence.axialBoundary i (w n).val)) = 1 / 2) :
    Filter.Tendsto (fun n ↦ trineAdaptiveField_adapted.flow (τ n) (Incidence.axialBoundary i (w n).val))
      Filter.atTop (𝓝 (sectorTail i upper).val) := by
  rw [sectorTail_point]
  exact (adaptive_antipodal_cut_points i w upper hsector hlim τ hcut).2

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
