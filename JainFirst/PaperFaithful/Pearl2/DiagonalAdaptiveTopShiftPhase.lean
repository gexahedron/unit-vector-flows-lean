module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopObservation
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteBreak
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryChartRealization
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! The punctured real phase has the two standard open interval charts. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open JainFirst.Floer
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryMarkCollision FirstUnaryMorseBoundary HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private def shiftedPhase (i : Fin 3) (s : TopPhaseFibre i) : MinimumPhase :=
  topGhostPhase (s.val - axisA i)

private theorem shiftedPhase_val (i : Fin 3) (s : TopPhaseFibre i) :
    (shiftedPhase i s).val = sourcePhase (s.val - axisA i) :=
  topGhostPhase_eq _ (sub_ne_zero.mpr s.property)

private theorem sourcePhase_zero : sourcePhase 0 = (-1 : Circle) := by
  apply Circle.ext
  apply Complex.ext <;> norm_num [sourcePhase, phaseValue]

private def shiftedRead (i : Fin 3) (w : MinimumPhase) : ℝ :=
  axisA i + ((w.val : ℂ).im) / (1 - (w.val : ℂ).re)

private theorem shiftedRead_phase (i : Fin 3) (s : TopPhaseFibre i) : shiftedRead i (shiftedPhase i s) = s.val := by
  unfold shiftedRead
  rw [shiftedPhase_val, phase_parameter_recover]
  ring

private theorem continuous_shiftedRead (i : Fin 3) : Continuous (shiftedRead i) := by
  let u : MinimumPhase → ℂ := fun w ↦ w.val
  have hu : Continuous u := continuous_subtype_val.comp continuous_subtype_val
  have hden (w : MinimumPhase) : 1 - (u w).re ≠ 0 := by
    intro he
    have hr : (u w).re = 1 := by linarith only [he]
    have h := TopUnary.circle_square_coordinates w.val
    have hi : (u w).im = 0 := sq_eq_zero_iff.1 (by change (u w).re ^ 2 + (u w).im ^ 2 = 1 at h; nlinarith only [h, hr])
    exact w.property.1 (Circle.ext (Complex.ext hr hi))
  exact continuous_const.add ((Complex.continuous_im.comp hu).div
    (continuous_const.sub (Complex.continuous_re.comp hu)) hden)

/-- The two physical phase sectors are the ordinary punctured-circle charts
after translating the finite Morse break to zero in stereographic coordinates. -/
def topShiftedPhaseHomeomorph (i : Fin 3) : TopPhaseFibre i ≃ₜ MinimumPhase := by
  have hi : Injective (shiftedPhase i) := by
    intro a b h
    apply Subtype.ext
    have he := congrArg (shiftedRead i) h
    rwa [shiftedRead_phase, shiftedRead_phase] at he
  have hs : Surjective (shiftedPhase i) := by
    intro w
    obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val w.property.1
    have hn : r ≠ 0 := by
      rintro rfl
      exact w.property.2 (hr.symm.trans sourcePhase_zero)
    let s : TopPhaseFibre i := ⟨axisA i + r, by intro h; exact hn (by linarith only [h])⟩
    refine ⟨s, Subtype.ext ?_⟩
    rw [shiftedPhase_val]
    have h : s.val - axisA i = r := by change axisA i + r - axisA i = r; ring
    rw [h, hr]
  let e := Equiv.ofBijective (shiftedPhase i) ⟨hi, hs⟩
  refine ⟨e, ?_, ?_⟩
  · apply continuous_induced_rng.2
    exact (continuous_topSourcePhase.comp (continuous_subtype_val.sub continuous_const)).congr
      (fun s ↦ (shiftedPhase_val i s).symm)
  · apply continuous_induced_rng.2
    refine (continuous_shiftedRead i).congr fun w ↦ ?_
    have hw : shiftedPhase i (e.symm w) = w := e.apply_symm_apply w
    exact (congrArg (shiftedRead i) hw).symm.trans (shiftedRead_phase i (e.symm w))

theorem topShiftedPhase_sector (i : Fin 3) (s : TopPhaseFibre i) :
    phaseSector (topShiftedPhaseHomeomorph i s) = true ↔ axisA i < s.val := by
  rw [phaseSector_eq_true_iff]
  change 0 < ((shiftedPhase i s).val : ℂ).im ↔ _
  rw [shiftedPhase_val]
  change 0 < (2 * (s.val - axisA i)) / ((s.val - axisA i) ^ 2 + 1) ↔ _
  rw [lt_div_iff₀ (phaseDen_pos _), zero_mul]
  constructor <;> intro h <;> linarith only [h]

/-- Each class interior is the open part of the two closed compact phase intervals. -/
def topPhaseHomeomorphChartInterior (i : Fin 3) :
    TopPhaseFibre i ≃ₜ (((𝓡∂ 1).boundary ClosedPhaseArcs)ᶜ : Set ClosedPhaseArcs) :=
  (topShiftedPhaseHomeomorph i).trans
    ((minimumFibreHomeomorphPhase i).symm.trans (minimumFibreHomeomorphChartInterior i))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
