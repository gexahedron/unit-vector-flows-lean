module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassSource
public import JainFirst.Unconditional.Extraction.EnergyArea.SmoothCappedAngular

/-! Specialization of the source comparison to the angular recap arcs. -/

public noncomputable section

open CategoryTheory Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

variable (beginAngle endAngle : Fin (n + 1) → ℝ)

private theorem sideBegin_eq_previousEnd (i : Fin (n + 1)) :
    boundaryArc (angularSideInitialAngle endAngle i) (beginAngle i) 0 =
      boundaryArc (beginAngle ((finRotate (n + 1)).symm i))
        (endAngle ((finRotate (n + 1)).symm i)) 1 := by
  apply Subtype.ext
  rw [boundaryArc_zero, boundaryArc_one]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hrot : (finRotate (n + 1)).symm 0 = Fin.last n :=
      (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    rw [angularSideInitialAngle_zero, hrot]
    rw [show (((endAngle (Fin.last n) - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (endAngle (Fin.last n) : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I by
        push_cast
        ring]
    rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · have hrot : (finRotate (n + 1)).symm j.succ = j.castSucc :=
      (finRotate (n + 1)).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm
    rw [angularSideInitialAngle_succ, hrot]

/-- The angular recap class is the coned class of the expanded map plus the
ambient cap time corrections. The source change carries each closed side to
its corresponding labelled side and each cap in its positive endpoint order. -/
theorem angularConedClass_eq_expanded_add_capTimeCorrection (Q : PolygonExpansion D)
    (A : O → Set M) (label : Fin (n + 1) → O)
    (U : C(closedDisc, M)) (T : ∀ i, C(ChordInterval, A (label i)))
    (hT : ∀ i t, (T i t : M) = U (boundaryInclusion (Q.sideArc i t)))
    (f : C(closedDisc, closedDisc))
    (hside : ∀ i t, f (angularSideArc beginAngle endAngle i t) ∈ Q.sideSet i)
    (ρ : Fin (n + 1) → C(ChordInterval, ChordInterval))
    (hρ₀ : ∀ i, ρ i 0 = 0) (hρ₁ : ∀ i, ρ i 1 = 1)
    (he : ∀ i t, f (angularEndArc beginAngle endAngle i t) = Q.endBoundary i (ρ i t))
    (F : C(closedDisc, M)) (S : ∀ i, C(ChordInterval, A (label i))) (hF : F = U.comp f)
    (hS : ∀ i t, (S i t : M) = F (angularSideArc beginAngle endAngle i t)) :
    angularConedClass beginAngle endAngle A label F S =
      Q.conedClass A label U T +
        ∑ i, capTimeCorrectionClass A (U.comp (Q.endBoundary i)) (ρ i) := by
  let s (i : Fin (n + 1)) := boundaryArc (angularSideInitialAngle endAngle i) (beginAngle i)
  let e (i : Fin (n + 1)) := boundaryArc (beginAngle i) (endAngle i)
  have hc : angularConedClass beginAngle endAngle A label F S = cappedFanClass s e A label F S := by
    rw [angularConedClass_eq_sum, cappedFanClass_eq_ofChains]
  have h₀ (i : Fin (n + 1)) : s i 0 = e ((finRotate (n + 1)).symm i) 1 :=
    sideBegin_eq_previousEnd beginAngle endAngle i
  have h₁ (i : Fin (n + 1)) : s i 1 = e i 0 := by
    apply Subtype.ext
    dsimp only [s, e]
    rw [boundaryArc_one, boundaryArc_zero]
  rw [hc]
  exact Q.cappedFanClass_eq_add_capTimeCorrection A label U T hT s e h₀ h₁ f hside
    ρ hρ₀ hρ₁ he F S hF hS

end JainFirst.Unconditional.Extraction.EnergyArea
