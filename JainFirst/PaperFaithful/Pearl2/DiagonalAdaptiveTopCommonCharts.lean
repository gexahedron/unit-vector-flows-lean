module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonPhaseLimits
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryCompactChart
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact

/-! The compact phase intervals have the literal native cuts as their endpoints. -/

public noncomputable section

open Filter Function Set
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- A closed collar parameter with an inverse on the actual transported
disc-and-ray carrier and on all its ordered physical cuts. -/
def topCommonLiteralChart (D : Family) (i : Fin 3) :
    TopCommonConfiguration i ⊕ TopCommonPhysicalEnd D i ≃ ClosedPhaseArcs :=
  (Equiv.sumCongr (topCommonConfigurationEquiv i) (earlierEnds D i)).trans (topChart D i)

theorem topCommonLiteralChart_interior (D : Family) (i : Fin 3) (s : TopPhaseFibre i) :
    topCommonLiteralChart D i (.inl (topCommonConfiguration i s)) =
      (topPhaseHomeomorphChartInterior i s).val :=
  topChart_interior D i s

theorem topCommonLiteralChart_inverse (D : Family) (i : Fin 3)
    (a : (((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ : Set ClosedPhaseArcs)) :
    (topCommonLiteralChart D i).symm a.val =
      .inl (topCommonConfiguration i ((topPhaseHomeomorphChartInterior i).symm a)) := by
  apply (topCommonLiteralChart D i).injective
  rw [Equiv.apply_symm_apply, topCommonLiteralChart_interior, Homeomorph.apply_symm_apply]

private theorem chartEndEquiv_collision (D : Family) (i : Fin 3) (upper : Bool) :
    chartEndEquiv D i (closedPhaseEndpointsEquiv (upper, false)) =
      .inr ⟨topCollisionTarget i upper, mem_range_self upper⟩ := by
  simp only [chartEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The original two-unary-piece configuration selected by the finite side. -/
def topCommonFiniteEndpoint (D : Family) (i : Fin 3) (upper : Bool) : TopFiniteEnd D i :=
  finiteEndOfTail D i (topFiniteSectorTail i upper)

private theorem chartEndEquiv_finite (D : Family) (i : Fin 3) (upper : Bool) :
    chartEndEquiv D i (closedPhaseEndpointsEquiv (upper, true)) =
      .inl (topCommonFiniteEndpoint D i upper) := by
  simp only [chartEndEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem topChart_end (D : Family) (i : Fin 3) (a : ((𝓡∂ 1).boundary ClosedPhaseArcs)) :
    topChart D i (.inr (chartEndEquiv D i a)) = a.val := by
  simp [topChart]

theorem topCommonLiteralChart_collision (D : Family) (i : Fin 3) (upper : Bool) :
    topCommonLiteralChart D i (.inr (.inr ⟨target i upper, mem_range_self upper⟩)) =
      closedPhaseEnd upper false := by
  have h : (targetTag i).symm ⟨target i upper, mem_range_self upper⟩ = upper :=
    (targetTag i).symm_apply_apply upper
  change topChart D i (.inr (.inr
    ((Equiv.ofInjective _ (topCollisionTarget_injective i)) ((targetTag i).symm ⟨target i upper, _⟩)))) = _
  rw [h]
  change topChart D i (.inr (.inr ⟨topCollisionTarget i upper, mem_range_self upper⟩)) = _
  rw [← chartEndEquiv_collision, topChart_end]
  rfl

theorem topCommonLiteralChart_finite (D : Family) (i : Fin 3) (upper : Bool) :
    topCommonLiteralChart D i (.inr (.inl (topCommonFiniteEndpoint D i upper))) =
      closedPhaseEnd upper true := by
  change topChart D i (.inr (.inl (topCommonFiniteEndpoint D i upper))) = _
  rw [← chartEndEquiv_finite, topChart_end]
  rfl

theorem topCommonChart_collision_limit (D : Family) (i : Fin 3) (s : ℕ → TopPhaseFibre i)
    (upper : Bool) (h : Tendsto (fun n ↦ (s n).val) atTop (if upper then atTop else atBot)) :
    Tendsto (fun n ↦ topCommonLiteralChart D i (.inl (topCommonConfiguration i (s n)))) atTop
      (𝓝 (topCommonLiteralChart D i (.inr (.inr ⟨target i upper, mem_range_self upper⟩)))) := by
  simp_rw [topCommonLiteralChart_interior, topCommonLiteralChart_collision]
  exact topCompactPhase_tendsto_collision i s upper h

theorem topCommonChart_finite_limit (D : Family) (i : Fin 3) (s : ℕ → TopPhaseFibre i)
    (upper : Bool) (hside : ∀ᶠ n in atTop, if upper then axisA i < (s n).val else (s n).val < axisA i)
    (h : Tendsto (fun n ↦ (s n).val) atTop (𝓝 (axisA i))) :
    Tendsto (fun n ↦ topCommonLiteralChart D i (.inl (topCommonConfiguration i (s n)))) atTop
      (𝓝 (topCommonLiteralChart D i (.inr (.inl (topCommonFiniteEndpoint D i upper))))) := by
  simp_rw [topCommonLiteralChart_interior, topCommonLiteralChart_finite]
  exact topCompactPhase_tendsto_finite i s upper hside h

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
