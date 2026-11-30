module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopShiftPhase
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopShiftPhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs

/-! The finite and infinite physical phase approaches reach their stated chart endpoints. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryMarkCollision FirstUnaryMorseBoundary HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private theorem closedPhase_tendsto (i : Fin 3) (s : ℕ → TopPhaseFibre i) (upper finite : Bool)
    (hside : ∀ᶠ n in atTop, if upper then axisA i < (s n).val else (s n).val < axisA i)
    (hphase : Tendsto (fun n ↦ sourcePhase ((s n).val - axisA i)) atTop
      (𝓝 (if finite then -1 else 1 : Circle))) :
    Tendsto (fun n ↦ (topPhaseHomeomorphChartInterior i (s n)).val) atTop
      (𝓝 (closedPhaseEnd upper finite)) := by
  let w n := topShiftedPhaseHomeomorph i (s n)
  have hsec : ∀ᶠ n in atTop, phaseSector (w n) = upper := by
    filter_upwards [hside] with n hn
    have h := topShiftedPhase_sector i (s n)
    cases upper
    · exact Bool.eq_false_iff.2 (fun he ↦ (not_lt_of_gt hn) (h.1 he))
    · exact h.2 hn
  have hp : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (if finite then -1 else 1 : Circle)) :=
    hphase.congr (fun n ↦ (shiftedPhase_val i (s n)).symm)
  refine (phaseRepresentatives_tendsto_closedEnd i w upper finite hsec hp).congr fun n ↦ ?_
  change embedMinimumFibre i (Quotient.mk _ (FirstUnaryMorseBoundary.fromPhase i (w n))) =
    embedMinimumFibre i ((minimumFibreHomeomorphPhase i).symm (w n))
  have h : (minimumFibreHomeomorphPhase i).symm (w n) =
      Quotient.mk _ (FirstUnaryMorseBoundary.fromPhase i (w n)) :=
    minimumFibreEquivPhase_symm_apply i (w n)
  rw [h]

/-- The finite side approaches the finite endpoint of its own physical sector. -/
theorem topCompactPhase_tendsto_finite (i : Fin 3) (s : ℕ → TopPhaseFibre i) (upper : Bool)
    (hside : ∀ᶠ n in atTop, if upper then axisA i < (s n).val else (s n).val < axisA i)
    (h : Tendsto (fun n ↦ (s n).val) atTop (𝓝 (axisA i))) :
    Tendsto (fun n ↦ (topPhaseHomeomorphChartInterior i (s n)).val) atTop
      (𝓝 (closedPhaseEnd upper true)) := by
  apply closedPhase_tendsto i s upper true hside
  have h0 : Tendsto (fun n ↦ (s n).val - axisA i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := axisA i))
  have hh := (continuous_topSourcePhase.continuousAt (x := 0)).tendsto.comp h0
  simpa only [comp_def, sourcePhase_zero, ite_true] using hh

/-- Each infinite side approaches the collision endpoint of its own sector. -/
theorem topCompactPhase_tendsto_collision (i : Fin 3) (s : ℕ → TopPhaseFibre i) (upper : Bool)
    (h : Tendsto (fun n ↦ (s n).val) atTop (if upper then atTop else atBot)) :
    Tendsto (fun n ↦ (topPhaseHomeomorphChartInterior i (s n)).val) atTop
      (𝓝 (closedPhaseEnd upper false)) := by
  cases upper
  · have h0 : Tendsto (fun n ↦ (s n).val) atTop atBot := h
    apply closedPhase_tendsto i s false false (h0.eventually (eventually_lt_atBot (axisA i)))
    apply sourcePhase_tendsto_top_collision_left.comp
    apply tendsto_atBot.2
    intro b
    filter_upwards [tendsto_atBot.1 h0 (b + axisA i)] with n hn
    change (s n).val - axisA i ≤ b
    linarith only [hn]
  · have h1 : Tendsto (fun n ↦ (s n).val) atTop atTop := h
    apply closedPhase_tendsto i s true false (h1.eventually (eventually_gt_atTop (axisA i)))
    apply sourcePhase_tendsto_top_collision_right.comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 h1 (b + axisA i)] with n hn
    change b ≤ (s n).val - axisA i
    linarith only [hn]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
