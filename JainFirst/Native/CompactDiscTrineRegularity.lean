module

public import JainFirst.Native.CompactDiscPolynomialCompletion
public import JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscTrineRange
import all JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.Native.BlockG2MarkedDisc
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all TauCeti.Analysis.Fredholm.Criteria
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Regularity of the original native compact-disc operator

Polynomial solvability and density identify the native and weak source spaces.
The original Cartesian residual is therefore onto. Its kernel has dimension
five; removing the two actual marked source directions gives a Fredholm
operator of index three whose kernel evaluation is onto the marked tangent
plane. These are assertions about the original raw-jet completion and its
actual residual, rather than a replacement source space.

The nonlinear tubular realization and the marked-disc quotient chart remain
separate geometric constructions.
-/

public noncomputable section

open Complex Function MeasureTheory Module Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
  (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)
  (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf P w)

include hq hplanes

/-- Every field in the weak triangle domain has its complete Cartesian jet in
the original closure of smooth native fields. -/
theorem compactDiscRawJetL_mem_of_trine (u : TrineMarkedDomain hq P) :
    compactDiscRawJetL u.val ∈ CompactDiscW1p (p := (q : ℝ≥0∞)) planes := by
  apply (mem_range_compactDiscWeakL_iff planes u.val).1
  obtain ⟨x, hx⟩ := compactTrineWeakL_surjective hq P planes hplanes u
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The bounded inverse of the native readout is the literal Cartesian jet
writer, now with membership in the original native completion proved. -/
def compactTrineNativeL : TrineMarkedDomain hq P →L[ℝ]
    CompactDiscW1p (p := (q : ℝ≥0∞)) planes :=
  (compactDiscRawJetL.comp (boundarySubmodule hq id (triangleTangentPlanesOf P)).subtypeL).codRestrict _
    (compactDiscRawJetL_mem_of_trine hq P planes hplanes)

@[simp] theorem compactTrineNativeL_weakL
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactTrineNativeL hq P planes hplanes (compactTrineWeakL hq P planes hplanes x) = x := by
  apply Subtype.ext
  exact compactDiscRawJetL_compactDiscWeakL planes x

@[simp] theorem compactTrineWeakL_nativeL (u : TrineMarkedDomain hq P) :
    compactTrineWeakL hq P planes hplanes (compactTrineNativeL hq P planes hplanes u) = u := by
  apply Subtype.ext
  exact compactDiscWeakL_compactDiscRawJetL planes u.val
    (compactDiscRawJetL_mem_of_trine hq P planes hplanes u)

/-- The original compact-disc completion and the weak moving-boundary domain
are continuously linearly equivalent, with their actual inherited norms. -/
def compactTrineWeakEquiv : CompactDiscW1p (p := (q : ℝ≥0∞)) planes ≃L[ℝ]
    TrineMarkedDomain hq P :=
  ContinuousLinearEquiv.equivOfInverse (compactTrineWeakL hq P planes hplanes)
    (compactTrineNativeL hq P planes hplanes)
    (compactTrineNativeL_weakL hq P planes hplanes)
    (compactTrineWeakL_nativeL hq P planes hplanes)

/-- The actual native Cartesian residual is onto its original area-measure target. -/
theorem compactTrineResidual_surjective :
    Surjective (compactDiscResidualL (p := (q : ℝ≥0∞)) planes) := by
  intro f
  obtain ⟨x, hx⟩ := compactTrineDbarL_surjective hq P planes hplanes
    ((-2 * I : ℂ)⁻¹ • compactDiscLpRead f)
  refine ⟨x, ?_⟩
  apply compactDiscLpRead_injective
  rw [compactTrineDbarL_residual hq P planes hplanes, hx, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero (show (-2 : ℂ) ≠ 0 by norm_num) I_ne_zero), one_smul]

/-- The original native compact-disc operator is Fredholm. -/
theorem compactTrineResidual_isFredholm :
    (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).IsFredholm := by
  have hclosed : IsClosed (CompactDiscW1p (p := (q : ℝ≥0∞)) planes :
      Set (Lp (TrineComplexCoordinates × TrineComplexCoordinates × TrineComplexCoordinates)
        q (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (CompactDiscW1p (p := (q : ℝ≥0∞)) planes) := hclosed.completeSpace_coe
  let := finiteDimensional_compactTrineKernel hq P planes hplanes
  exact ContinuousLinearMap.IsFredholm.of_surjective
    (compactTrineResidual_surjective hq P planes hplanes)

/-- The Fredholm index in the original native source and target is five. -/
theorem compactTrineResidual_index :
    (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).index = 5 := by
  rw [ContinuousLinearMap.index_of_surjective _ (compactTrineResidual_surjective hq P planes hplanes),
    finrank_compactTrineKernel hq P planes hplanes]
  norm_num

/-- The actual Cartesian residual restricted to the bounded marked source slice. -/
def compactTrineSlicedResidualL : (compactTrineSlice P hq planes hplanes).ker →L[ℝ]
    Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc) :=
  (compactDiscResidualL planes).comp (compactTrineSlice P hq planes hplanes).ker.subtypeL

/-- Marked boundary evaluation on the same literal native source slice. -/
def compactTrineSlicedEvaluation : (compactTrineSlice P hq planes hplanes).ker →L[ℝ] TrineSplitPlane :=
  (compactTrineEvaluation P hq planes hplanes).comp (compactTrineSlice P hq planes hplanes).ker.subtypeL

/-- The native sliced operator is Fredholm and onto, and its actual marked
boundary evaluation is onto on its kernel. -/
theorem compactTrineSliced_singleEvaluation :
    JainFirst.NativeInterface.SingleEvaluationAcceptance
      (B := (compactTrineSlice P hq planes hplanes).ker)
      (F := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc))
      (V := TrineSplitPlane)
      (compactTrineSlicedResidualL hq P planes hplanes)
      (compactTrineSlicedEvaluation hq P planes hplanes) := by
  apply twoSlice_singleEvaluation (compactDiscResidualL planes)
    (compactTrineEvaluation P hq planes hplanes) (compactTrineSlice P hq planes hplanes)
    (compactTrineResidual_isFredholm hq P planes hplanes)
    (compactTrineSlice_surjective P hq planes hplanes)
    (compactTrineResidual_surjective hq P planes hplanes) _
    (compactTrineSlice_recovery P hq planes hplanes)
  intro a
  obtain ⟨x, hxD, hxe⟩ := compactTrineSlice_kernel_evaluation P hq planes hplanes a
  exact ⟨x.val, hxD, hxe⟩

/-- The native source slice removes exactly two dimensions from the Fredholm index. -/
theorem compactTrineSlicedResidual_index :
    ContinuousLinearMap.index (𝕜 := ℝ)
      (E := (compactTrineSlice P hq planes hplanes).ker)
      (F := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc))
      (compactTrineSlicedResidualL hq P planes hplanes) = 3 := by
  have h := twoSlice_index (compactDiscResidualL planes) (compactTrineSlice P hq planes hplanes)
    (compactTrineResidual_isFredholm hq P planes hplanes)
    (compactTrineSlice_surjective P hq planes hplanes)
  rw [compactTrineResidual_index hq P planes hplanes] at h
  exact h

/-- The actual native equation and marked evaluation on the source slice
have a bounded two-sided inverse in the original raw-jet norms. -/
theorem compactTrineSliced_inverse :
    ∃ Q : (Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc) ×
        TrineSplitPlane) →L[ℝ] (compactTrineSlice P hq planes hplanes).ker,
      ((compactTrineSlicedResidualL hq P planes hplanes).prod
        (compactTrineSlicedEvaluation hq P planes hplanes)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      Q.comp ((compactTrineSlicedResidualL hq P planes hplanes).prod
        (compactTrineSlicedEvaluation hq P planes hplanes)) = ContinuousLinearMap.id ℝ _ := by
  have hA := compactTrineSliced_singleEvaluation hq P planes hplanes
  apply JainFirst.Native.BlockG3.equationEvaluation_inverse
    (B := (compactTrineSlice P hq planes hplanes).ker)
    (F := Lp TrineComplexCoordinates q (surfaceMeasure compactDiscNorm Floer.openDisc))
    (P := TrineSplitPlane)
    (compactTrineSlicedResidualL hq P planes hplanes) (compactTrineSlicedEvaluation hq P planes hplanes)
    hA.1 hA.2.1 hA.2.2
  have hF := splitPlaneRealCoordinates.finrank_eq
  rw [Module.finrank_fin_fun] at hF
  simpa [hF] using compactTrineSlicedResidual_index hq P planes hplanes

end JainFirst.NativeInterface.V2
