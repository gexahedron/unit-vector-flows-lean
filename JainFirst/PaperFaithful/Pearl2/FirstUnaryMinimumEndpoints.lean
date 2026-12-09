module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseArcs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumInterior
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-!
# The geometric endpoint coordinates of the actual unary interior

The chart angle is the continuous angle distance from the output mark.
The imaginary part distinguishes the two sectors. The actual collision
and escape sequences approach their corresponding manifold endpoints.
-/

public noncomputable section

open Complex Filter Function Set Topology
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false

private local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- The two physical sectors of the second marked evaluation. -/
def phaseSector (w : MinimumPhase) : Bool :=
  (minimumPhaseHomeomorphArcs w).1

theorem phaseSector_eq_true_iff (w : MinimumPhase) :
    phaseSector w = true ↔ 0 < (w.val : ℂ).im := by
  change decide (0 < phaseArg w) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro h
    exact (Complex.arg_nonneg_iff.mp h.le).lt_of_ne' (phase_im_ne_zero w)
  · intro h
    exact (Complex.arg_nonneg_iff.mpr h.le).lt_of_ne' (phase_arg_bounds w).2.2

private def angleDistance (w : Circle) : ℝ := Real.arccos (w : ℂ).re

private theorem angleDistance_eq (w : Circle) : angleDistance w = |(w : ℂ).arg| := by
  have hb : |(w : ℂ).arg| ≤ Real.pi :=
    abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  rw [← Real.arccos_cos (abs_nonneg ((w : ℂ).arg)) hb, Real.cos_abs,
    Complex.cos_arg w.coe_ne_zero, w.norm_coe, div_one]
  rfl

private theorem angleDistance_continuous : Continuous angleDistance :=
  Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)

private def closedSector (upper : Bool) : ClosedPhaseArc → ClosedPhaseArcs :=
  if upper then Sum.inl else Sum.inr

private theorem closedSector_continuous (upper : Bool) : Continuous (closedSector upper) := by
  cases upper
  · exact continuous_inr
  · exact continuous_inl

private def phaseAngle (w : MinimumPhase) : ClosedPhaseArc :=
  includeArc (minimumPhaseHomeomorphArcs w).2

private theorem phaseAngle_val (w : MinimumPhase) :
    (phaseAngle w : ℝ) = angleDistance w.val := (angleDistance_eq w.val).symm

private theorem embed_fromPhase (i : Fin 3) (w : MinimumPhase) :
    embedMinimumFibre i (Quotient.mk _ (fromPhase i w)) =
      closedSector (phaseSector w) (phaseAngle w) := by
  have h : (minimumFibreHomeomorphPhase i).symm w =
      Quotient.mk _ (fromPhase i w) := minimumFibreEquivPhase_symm_apply i w
  rw [← h]
  unfold embedMinimumFibre
  simp only [comp_apply, Homeomorph.apply_symm_apply]
  unfold phaseSector phaseAngle includePhaseArcs
  generalize minimumPhaseHomeomorphArcs w = a
  rcases a with ⟨b, t⟩
  cases b <;> rfl

/-- A sequence of actual normalized representatives reaches the labeled
compact chart endpoint whenever its physical mark reaches the appropriate
pole in the fixed sector. -/
theorem phaseRepresentatives_tendsto_closedEnd (i : Fin 3) (w : ℕ → MinimumPhase)
    (upper antipodal : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hphase : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (if antipodal then -1 else 1 : Circle))) :
    Tendsto (fun n ↦ embedMinimumFibre i (Quotient.mk _ (fromPhase i (w n))))
      atTop (𝓝 (closedPhaseEnd upper antipodal)) := by
  let t : ClosedPhaseArc := if antipodal then ⊤ else ⊥
  have hval : angleDistance (if antipodal then -1 else 1 : Circle) = (t : ℝ) := by
    cases antipodal <;> simp [angleDistance, t]
  have hθ : Tendsto (fun n ↦ phaseAngle (w n)) atTop (𝓝 t) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.2
    simpa only [phaseAngle_val, hval, comp_def] using
      angleDistance_continuous.continuousAt.tendsto.comp hphase
  have h : Tendsto (fun n ↦ closedSector upper (phaseAngle (w n))) atTop
      (𝓝 (closedPhaseEnd upper antipodal)) := by
    have h0 : closedSector upper t = closedPhaseEnd upper antipodal := by cases upper <;> rfl
    simpa only [comp_def, h0] using (closedSector_continuous upper).continuousAt.tendsto.comp hθ
  refine h.congr' (hsector.mono fun n hn ↦ ?_)
  exact ((embed_fromPhase i (w n)).trans (by rw [hn])).symm

private theorem collisionPhase_im (upper : Bool) (n : ℕ) :
    ((collisionPhase upper n).val : ℂ).im =
      (if upper then 1 else -1 : ℝ) * (1 - collisionRadius n ^ 2) /
        (1 + collisionRadius n ^ 2) := by
  rw [collisionPhase_val, collisionGauge_apply, collisionGaugeFormula, Complex.div_im]
  cases upper <;> simp [ghostInputPosition, Complex.normSq_apply, pow_two] <;> ring

theorem collisionPhase_sector (upper : Bool) (n : ℕ) :
    phaseSector (collisionPhase upper n) = upper := by
  have hR : 0 < 1 - collisionRadius n ^ 2 := by
    have hprod := mul_pos (sub_pos.2 (radius_lt n))
      (show 0 < 1 + collisionRadius n by linarith [radius_nonneg n])
    nlinarith
  have hS : 0 < (1 + collisionRadius n ^ 2) := by positivity
  cases upper
  · apply Bool.eq_false_iff.mpr
    intro h
    have him := (phaseSector_eq_true_iff _).mp h
    rw [collisionPhase_im] at him
    simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul] at him
    exact (div_neg_of_neg_of_pos (neg_lt_zero.2 hR) hS).not_gt him
  · rw [phaseSector_eq_true_iff, collisionPhase_im]
    simpa only [ite_true, one_mul] using div_pos hR hS

theorem approachingPhase_sector (right : Bool) (n : ℕ) :
    phaseSector (approachingPhase right n) = !right := by
  have h := Real.sin_pos_of_pos_of_lt_pi (smallAngle_pos n) (smallAngle_lt_pi n)
  change phaseSector (approachingPhase right n) = !right
  cases right
  · rw [Bool.not_false, phaseSector_eq_true_iff]
    change 0 < (approachingMark false n : ℂ).im
    simpa only [approachingMark_im, Bool.false_eq_true, ite_false] using h
  · rw [Bool.not_true]
    apply Bool.eq_false_iff.mpr
    intro hsector
    have him := (phaseSector_eq_true_iff _).mp hsector
    change 0 < (approachingMark true n : ℂ).im at him
    exact (neg_lt_zero.2 h).not_gt (by simpa only [approachingMark_im, ite_true] using him)

theorem collisionSequence_tendsto_closedEnd (i : Fin 3) (upper : Bool) :
    Tendsto (fun n ↦ embedMinimumFibre i (Quotient.mk _ (fromPhase i (collisionPhase upper n))))
      atTop (𝓝 (closedPhaseEnd upper false)) :=
  phaseRepresentatives_tendsto_closedEnd i _ upper false
    (Eventually.of_forall (collisionPhase_sector upper)) (collisionPhase_tendsto upper)

theorem antipodalSequence_tendsto_closedEnd (i : Fin 3) (upper : Bool) :
    Tendsto (fun n ↦ embedMinimumFibre i (Quotient.mk _ (fromPhase i (approachingPhase (!upper) n))))
      atTop (𝓝 (closedPhaseEnd upper true)) :=
  phaseRepresentatives_tendsto_closedEnd i _ upper true
    (Eventually.of_forall fun n ↦ (approachingPhase_sector (!upper) n).trans (Bool.not_not upper))
    (approachingPhase_limit (!upper))

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
