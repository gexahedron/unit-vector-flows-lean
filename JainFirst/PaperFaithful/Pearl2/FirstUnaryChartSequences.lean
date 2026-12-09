module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseArcs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumInterior

/-!
# Phase and sector characterization of compact chart limits

The closed interval charts remember the approach sector. Forgetting
that sector at either pole recovers the physical second mark on the
original normalized disc.
-/

public noncomputable section

open Complex Filter Function Set Topology
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private def closedPhase (p : ClosedPhaseArcs) : Circle :=
  Sum.elim (fun t : ClosedPhaseArc ↦ Circle.exp t.val) (fun t ↦ Circle.exp (-t.val)) p

private theorem closedPhase_continuous : Continuous closedPhase :=
  continuous_sumElim.2 ⟨Circle.exp.continuous.comp continuous_subtype_val,
    Circle.exp.continuous.comp continuous_subtype_val.neg⟩

private def closedPhaseSector (p : ClosedPhaseArcs) : Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false) p

private theorem closedPhaseSector_continuous : Continuous closedPhaseSector :=
  continuous_sumElim.2 ⟨continuous_const, continuous_const⟩

private theorem embed_fromPhase_coordinate (i : Fin 3) (w : MinimumPhase) :
    embedMinimumFibre i (Quotient.mk _ (fromPhase i w)) =
      includePhaseArcs (minimumPhaseHomeomorphArcs w) := by
  have h : (minimumFibreHomeomorphPhase i).symm w =
      Quotient.mk _ (fromPhase i w) := minimumFibreEquivPhase_symm_apply i w
  rw [← h]
  simp [embedMinimumFibre]

private theorem closedPhase_include (a : OpenPhaseArcs) :
    closedPhase (includePhaseArcs a) = (fromArcs a).val := by
  rcases a with ⟨b, t⟩
  cases b <;> rfl

private theorem closedPhase_embed (i : Fin 3) (w : MinimumPhase) :
    closedPhase (embedMinimumFibre i (Quotient.mk _ (fromPhase i w))) = w.val := by
  rw [embed_fromPhase_coordinate, closedPhase_include]
  exact congrArg Subtype.val (toArcs_left_inv w)

private theorem closedPhaseSector_embed (i : Fin 3) (w : MinimumPhase) :
    closedPhaseSector (embedMinimumFibre i (Quotient.mk _ (fromPhase i w))) = phaseSector w := by
  rw [embed_fromPhase]
  cases h : phaseSector w <;> rfl

private theorem closedPhase_end (upper antipodal : Bool) :
    closedPhase (closedPhaseEnd upper antipodal) = (if antipodal then -1 else 1 : Circle) := by
  have hπ : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hnegπ : Circle.exp (-Real.pi) = -1 := by
    rw [Circle.exp_neg, hπ]
    simp
  cases upper <;> cases antipodal
  · change Circle.exp (-0) = 1
    simp
  · exact hnegπ
  · simp [closedPhase, closedPhaseEnd]
  · exact hπ

private theorem closedPhaseSector_end (upper antipodal : Bool) :
    closedPhaseSector (closedPhaseEnd upper antipodal) = upper := by
  cases upper <;> rfl

/-- Convergence to an endpoint of the actual compact chart is equivalent
to approaching its physical pole from the corresponding marked sector. -/
theorem phaseRepresentatives_tendsto_closedEnd_iff (i : Fin 3) (w : ℕ → MinimumPhase)
    (upper antipodal : Bool) :
    Tendsto (fun n ↦ embedMinimumFibre i (Quotient.mk _ (fromPhase i (w n))))
      atTop (𝓝 (closedPhaseEnd upper antipodal)) ↔
      (∀ᶠ n in atTop, phaseSector (w n) = upper) ∧
      Tendsto (fun n ↦ (w n).val) atTop (𝓝 (if antipodal then -1 else 1 : Circle)) := by
  constructor
  · intro h
    have hside := closedPhaseSector_continuous.continuousAt.tendsto.comp h
    have hphase := closedPhase_continuous.continuousAt.tendsto.comp h
    simp only [Function.comp_def, closedPhaseSector_embed, closedPhaseSector_end] at hside
    simp only [Function.comp_def, closedPhase_embed, closedPhase_end] at hphase
    have hsing : ({upper} : Set Bool) ∈ 𝓝 upper :=
      (isOpen_discrete _).mem_nhds (by simp)
    exact ⟨hside.eventually_mem hsing, hphase⟩
  · rintro ⟨hs, hp⟩
    exact phaseRepresentatives_tendsto_closedEnd i w upper antipodal hs hp

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
