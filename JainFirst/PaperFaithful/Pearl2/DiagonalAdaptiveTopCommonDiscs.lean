module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRotation
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNullaryContinuation
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.J0TriangleRotations

/-! The transported actual holomorphic top discs retain their stabilized source phases. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary HighUnary MiddleUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "H" => trineHomeomorphSO3

/-- Normalizing the unique interior diagonal point at zero and the input
mark at one gives the real coordinate s on the stabilized source. -/
def topCommonPhaseCut (i : Fin 3) (s : ℝ) : ℝ := Real.smoothTransition ((s - axisA i) ^ 2 - 1)

theorem topCommonPhaseCut_smooth (i : Fin 3) : ContDiff ℝ ∞ (topCommonPhaseCut i) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem topCommonPhaseCut_near_break (i : Fin 3) (s : ℝ) (h : (s - axisA i) ^ 2 ≤ 1) :
    topCommonPhaseCut i s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)

theorem topCommonPhaseCut_far (i : Fin 3) (s : ℝ) (h : 2 ≤ (s - axisA i) ^ 2) :
    topCommonPhaseCut i s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

theorem topCommonPhaseCut_tendsto_plateau (i : Fin 3) (upper : Bool) :
    ∀ᶠ s : ℝ in (if upper then atTop else atBot), topCommonPhaseCut i s = 1 := by
  cases upper
  · filter_upwards [eventually_le_atBot (axisA i - 2)] with s hs
    apply topCommonPhaseCut_far
    have h := mul_nonneg (show 0 ≤ axisA i - s - 2 by linarith only [hs])
      (show 0 ≤ axisA i - s + 2 by linarith only [hs])
    nlinarith only [h]
  · filter_upwards [eventually_ge_atTop (axisA i + 2)] with s hs
    apply topCommonPhaseCut_far
    have h := mul_nonneg (show 0 ≤ s - axisA i - 2 by linarith only [hs])
      (show 0 ≤ s - axisA i + 2 by linarith only [hs])
    nlinarith only [h]

def topCommonMarkedBase (i : Fin 3) (s : ℝ) : TrineLevel :=
  topCommonTrineEquiv (topCommonPhaseCut i s) p₃

theorem topCommonMarkedBase_near_break (i : Fin 3) (s : ℝ) (h : (s - axisA i) ^ 2 ≤ 1) :
    topCommonMarkedBase i s = p₃ := by
  rw [topCommonMarkedBase, topCommonPhaseCut_near_break i s h, topCommonTrineEquiv_left le_rfl, Equiv.refl_apply]

theorem topCommonMarkedBase_at_plateau {i : Fin 3} {s : ℝ} (h : topCommonPhaseCut i s = 1) :
    topCommonMarkedBase i s = Incidence.axialBasePoint := by
  rw [topCommonMarkedBase, h, topCommonTrineEquiv_endpoint, trineShearMorsePoint_zero]

def topCommonSecondMark (s : ℝ) : TriangleSecondMark := phaseMark s

/-- The actual J0 disc with its input first and its output second. The
physical source is still normalized at the unique interior diagonal point. -/
def topCommonMarkedDisc (i : Fin 3) (s : ℝ) :
    MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) :=
  triangleTwoMarkedDisc i (topCommonMarkedBase i s) (topCommonSecondMark s)

def topCommonMarkedOrbit (i : Fin 3) (s : ℝ) :
    TriangleTwoMarkedFibre i (topCommonMarkedBase i s) :=
  triangleTwoMarkedOrbit i (topCommonMarkedBase i s) (topCommonSecondMark s)

theorem topCommonMarkedOrbit_input (i : Fin 3) (s : ℝ) :
    DiscModuli.eval 0 (topCommonMarkedOrbit i s).val = topCommonMarkedBase i s :=
  (topCommonMarkedOrbit i s).property

private theorem basedBoundary_transport (i : Fin 3) (a : ℝ) (q : TrineLevel) (w : Circle) :
    basedBoundary i (topCommonTrineEquiv a q) w =
      topCommonTrineEquiv a (basedBoundary i q w) := by
  apply trineHomeomorphSO3.injective
  rw [basedBoundary_frame]
  change H (trineHomeomorphSO3.symm (topCommonFrame a * H q)) * H (Incidence.axialBoundary i w) =
    H (trineHomeomorphSO3.symm (topCommonFrame a * H (basedBoundary i q w)))
  rw [trineHomeomorphSO3.apply_symm_apply, trineHomeomorphSO3.apply_symm_apply,
    basedBoundary_frame, mul_assoc]

theorem topCommonMarkedOrbit_output (i : Fin 3) (s : ℝ) :
    DiscModuli.eval 1 (topCommonMarkedOrbit i s).val =
      topCommonTrineEquiv (topCommonPhaseCut i s) ((upperOrbit i s).eval 0) := by
  have h := secondEvaluation_eq_based i (topCommonMarkedBase i s) (topCommonMarkedOrbit i s)
  rw [topCommonMarkedOrbit, triangleTwoMarkedFibreEquiv_orbit] at h
  have hs : (topCommonSecondMark s).val = sourcePhase s := rfl
  rw [hs] at h
  change DiscModuli.eval 1 (triangleTwoMarkedOrbit i (topCommonMarkedBase i s) (topCommonSecondMark s)).val = _
  rw [h, upperOrbit_output_phase, topCommonMarkedBase, basedBoundary_transport]

/-- The normalized source mark read from the actual quotient is unchanged. -/
theorem topCommonMarkedOrbit_phase (i : Fin 3) (s : ℝ) :
    triangleTwoMarkedFibreEquiv i (topCommonMarkedBase i s) (topCommonMarkedOrbit i s) = topCommonSecondMark s :=
  triangleTwoMarkedFibreEquiv_orbit i _ _

theorem topCommonMarkedDisc_at_plateau (i : Fin 3) (s : ℝ) (h : topCommonPhaseCut i s = 1) :
    topCommonMarkedDisc i s = triangleTwoMarkedDisc i Incidence.axialBasePoint (topCommonSecondMark s) := by
  rw [topCommonMarkedDisc, topCommonMarkedBase_at_plateau h]

theorem topCommonMarkedDisc_near_break (i : Fin 3) (s : ℝ) (h : (s - axisA i) ^ 2 ≤ 1) :
    topCommonMarkedDisc i s = triangleTwoMarkedDisc i p₃ (topCommonSecondMark s) := by
  rw [topCommonMarkedDisc, topCommonMarkedBase_near_break i s h]

/-- Continuity of the entire actual normalized closed-disc maps through
the interpolation, with no arbitrary representatives off the source. -/
theorem topCommonMarkedDisc_closed_continuous (i : Fin 3) :
    Continuous (fun a : ℝ × closedDisc ↦ (topCommonMarkedDisc i a.1).map.val a.2) := by
  have hbase : Continuous (topCommonMarkedBase i) := by
    apply (topCommonTrineEquiv_smooth.continuous.comp
      ((topCommonPhaseCut_smooth i).continuous.prodMk continuous_const))
  let g := basedRotation i ∘ topCommonMarkedBase i
  have hg : Continuous g := (continuous_basedRotation i).comp hbase
  let u := (triangleReferenceMarkedDisc i).map.val.closedMap
  let load : ℝ × closedDisc → TriangleRotationGroup × TrineProduct := fun a ↦ (g a.1, u a.2)
  have hl : Continuous load := (hg.comp continuous_fst).prodMk (u.continuous.comp continuous_snd)
  refine (continuous_triangleProjectiveRotation.comp hl).congr fun a ↦ ?_
  change triangleProjectiveRotation (g a.1) ((triangleReferenceMarkedDisc i).map.val a.2) = _
  rw [triangleReferenceMarkedDisc_apply]
  exact (triangleRotatedReference_apply i (g a.1) a.2).symm.trans
    ((normalizedDisc_eqOn_based i (topCommonMarkedBase i a.1) a.2.property).symm)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
