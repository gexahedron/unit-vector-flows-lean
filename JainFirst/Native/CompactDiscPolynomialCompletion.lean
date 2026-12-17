module

public import JainFirst.Native.CompactDiscPolynomialWeak
public import JainFirst.Native.CompactDiscTrineRange
import all JainFirst.Native.CompactDiscTrineRange
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscSobolev
import all JainFirst.DiscSplit
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse

/-!
# Polynomial solvability identifies the minimal triangle-disc completion

Scalar polynomial solutions are assembled in the split rotating frame and
pulled back through the fixed inverse polynomial shear. They have globally
smooth representatives in the original coordinates and therefore belong to
the native compact-disc completion. Their right-hand sides are dense in the
actual `Lp` space. Closedness of the native range, proved from the explicit
weak inverse and the smooth kernel, then gives the full native/weak comparison.
No approximation preserving a moving real boundary condition is assumed.
-/

public noncomputable section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal Topology ContDiff

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- Three scalar polynomial right-hand sides, in the actual vector-valued disc space. -/
def trineSplitPolynomialLp (Q : Fin 3 → MvPolynomial Bool ℂ) : DiscLp (Fin 3 → ℂ) q :=
  (lpCoordinatesEquiv (p := q) (ι := Fin 3)).symm (fun i ↦ discPolynomialLp q (Q i))

/-- The finite product of the scalar polynomial dense sets is still dense. -/
theorem trineSplitPolynomialLp_denseRange :
    DenseRange (trineSplitPolynomialLp (q := q)) := by
  have hp : DenseRange (fun Q : Fin 3 → MvPolynomial Bool ℂ ↦
      fun i ↦ discPolynomialLp q (Q i)) :=
    DenseRange.piMap fun _ ↦ discPolynomialLp_denseRange (q : ℝ≥0∞) ENNReal.coe_ne_top
  exact (lpCoordinatesEquiv (p := q) (ι := Fin 3)).symm.surjective.denseRange.comp hp
    (lpCoordinatesEquiv (p := q) (ι := Fin 3)).symm.continuous

/-- The split equation has globally smooth representatives for all polynomial data. -/
theorem trineSplit_polynomial_smooth_solution (Q : Fin 3 → MvPolynomial Bool ℂ) :
    ∃ u : TrineSplitDomain hq,
      splitBoundaryDbarL hq triangleTwists u = trineSplitPolynomialLp Q ∧
      ∃ ξ : ℂ → (Fin 3 → ℂ), ContDiff ℝ ∞ ξ ∧
        ∀ z : closedBall (0 : ℂ) 1, representativeL hq u.val z = ξ z := by
  choose u hu ξ hξ hr using fun i : Fin 3 ↦
    rotating_polynomial_smooth_solution hq (triangleTwists i)
      (neg_one_le_triangleTwists i) (Q i)
  let v : TrineSplitDomain hq := (domainCoordinatesEquiv hq triangleTwists).symm u
  refine ⟨v, ?_, (fun z i ↦ ξ i z), contDiff_pi.2 hξ, ?_⟩
  · apply (lpCoordinatesEquiv (p := q) (ι := Fin 3)).injective
    have h := DFunLike.congr_fun (splitCoordinates_commute hq triangleTwists) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
    rw [h]
    change splitRotatingDbarL hq triangleTwists
      ((domainCoordinatesEquiv hq triangleTwists)
        ((domainCoordinatesEquiv hq triangleTwists).symm u)) =
      (lpCoordinatesEquiv (p := q) (ι := Fin 3))
        ((lpCoordinatesEquiv (p := q) (ι := Fin 3)).symm _)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact funext hu
  · intro z
    funext i
    rw [← split_representative]
    change representativeL hq
      (((domainCoordinatesEquiv hq triangleTwists)
        ((domainCoordinatesEquiv hq triangleTwists).symm u)) i).val z = ξ i z
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hr i z

variable (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)

/-- The dense polynomial data in the original, unsplit triangle coordinates. -/
def trinePolynomialLp (Q : Fin 3 → MvPolynomial Bool ℂ) :
    DiscLp TrineComplexCoordinates q :=
  (trineMarkedRangeFrame (q := q) P).symm (trineSplitPolynomialLp Q)

/-- The fixed range-frame equivalence transports the ordinary dense set. -/
theorem trinePolynomialLp_denseRange : DenseRange (trinePolynomialLp (q := q) P) :=
  (trineMarkedRangeFrame (q := q) P).symm.surjective.denseRange.comp
    trineSplitPolynomialLp_denseRange (trineMarkedRangeFrame (q := q) P).symm.continuous

/-- Inverse polynomial shear preserves the global smooth representative of each
explicitly solved polynomial datum. -/
theorem trine_polynomial_smooth_solution (Q : Fin 3 → MvPolynomial Bool ℂ) :
    ∃ u : TrineMarkedDomain hq P,
      boundaryDbarL hq id (triangleTangentPlanesOf P) u = trinePolynomialLp P Q ∧
      ∃ ξ : ℂ → TrineComplexCoordinates, ContDiff ℝ ∞ ξ ∧
        (∀ z : closedBall (0 : ℂ) 1, representativeL hq u.val z = ξ z) ∧
        valueL u.val =ᵐ[discMeasure] ξ := by
  obtain ⟨v, hv, y, hy, hr⟩ := trineSplit_polynomial_smooth_solution hq Q
  let u : TrineMarkedDomain hq P := (trineMarkedDomainFrame hq P).symm v
  let ξ (z : ℂ) := P (triangleShearInv z (y z))
  have hξ : ContDiff ℝ ∞ ξ := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ P
      (triangleShearInvConst (y z) + z ^ 2 • triangleShearInvQuad (y z)))
    exact (P.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (((triangleShearInvConst.restrictScalars ℝ).contDiff.comp hy).add
        ((contDiff_id.pow 2).smul ((triangleShearInvQuad.restrictScalars ℝ).contDiff.comp hy)))
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hq u.val z = ξ z := by
    have hf := trineMarkedFrame_value hq P u z
    change representativeL hq
      ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm v)).val z = _ at hf
    rw [ContinuousLinearEquiv.apply_symm_apply, hr z] at hf
    have hi := congrArg (fun y ↦ P (triangleShearInv z y)) hf
    have hleft := DFunLike.congr_fun (triangleShearInv_comp_triangleShear z)
      (P.symm (representativeL hq u.val z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hleft
    rw [hleft, P.apply_symm_apply] at hi
    exact hi.symm
  refine ⟨u, ?_, ξ, hξ, hrep, ?_⟩
  · apply (trineMarkedRangeFrame (q := q) P).injective
    rw [← trineMarkedDbar_transport]
    change splitBoundaryDbarL hq triangleTwists
      ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm v)) =
      (trineMarkedRangeFrame (q := q) P)
        ((trineMarkedRangeFrame (q := q) P).symm (trineSplitPolynomialLp Q))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  · filter_upwards [representativeL_ae hq u.val, ae_restrict_mem disc.isOpen.measurableSet]
      with z hz hzd
    exact (hz hzd).symm.trans (hrep ⟨z, ball_subset_closedBall hzd⟩)

variable (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf P w)

/-- Every member of the dense polynomial set is solved in the literal native space. -/
theorem compactTrineDbarL_polynomial_solvable (Q : Fin 3 → MvPolynomial Bool ℂ) :
    ∃ x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes,
      compactTrineDbarL hq P planes hplanes x = trinePolynomialLp P Q := by
  obtain ⟨u, hu, ξ, hξ, hr, hv⟩ := trine_polynomial_smooth_solution hq P Q
  have hm : compactDiscRawJetL u.val ∈ CompactDiscW1p (p := (q : ℝ≥0∞)) planes := by
    apply compactDiscRawJetL_mem_of_smooth_representative planes u.val ξ isOpen_univ
      (subset_univ _) hξ.contDiffOn _ hv
    intro z hz
    let w : Circle := ⟨z, hz⟩
    have hb := (mem_boundarySubmodule hq id (triangleTangentPlanesOf P)).1 u.property w
    change representativeL hq u.val (circleInclusion w) ∈ triangleTangentPlanesOf P w at hb
    rw [hr (circleInclusion w)] at hb
    exact (hplanes w).symm ▸ hb
  let x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes := ⟨compactDiscRawJetL u.val, hm⟩
  have hx : compactTrineWeakL hq P planes hplanes x = u :=
    Subtype.ext (compactDiscWeakL_compactDiscRawJetL planes u.val hm)
  refine ⟨x, ?_⟩
  change boundaryDbarL hq id (triangleTangentPlanesOf P)
    (compactTrineWeakL hq P planes hplanes x) = _
  rw [hx, hu]

/-- The native normalized triangle-disc operator is onto its actual `Lp` target. -/
theorem compactTrineDbarL_surjective : Surjective (compactTrineDbarL hq P planes hplanes) := by
  have hd : Dense (range (compactTrineDbarL hq P planes hplanes)) :=
    (trinePolynomialLp_denseRange (q := q) P).mono (by
      rintro _ ⟨Q, rfl⟩
      exact compactTrineDbarL_polynomial_solvable hq P planes hplanes Q)
  intro f
  have hf : f ∈ closure (range (compactTrineDbarL hq P planes hplanes)) := hd f
  rw [(isClosed_range_compactTrineDbarL hq P planes hplanes).closure_eq] at hf
  exact hf

/-- The original native compact-disc completion is the complete weak boundary
space for the explicit minimal triangle-disc planes. -/
theorem compactTrineWeakL_surjective : Surjective (compactTrineWeakL hq P planes hplanes) :=
  compactTrineWeakL_surjective_of_dbar_surjective hq P planes hplanes
    (compactTrineDbarL_surjective hq P planes hplanes)

end JainFirst.NativeInterface.V2
