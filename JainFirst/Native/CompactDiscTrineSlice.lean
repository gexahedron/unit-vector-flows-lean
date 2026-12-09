module

public import JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.BlockG2MarkedDisc
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.TrineAffineDisc
import all JainFirst.DiscSobolev
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The two marked source directions in the native triangle-disc completion

The two vector fields fixing the boundary point `1` are pushed through the
actual affine triangle-disc map. Their Cartesian first jets belong to the
original native completion. Centre evaluation gives a bounded slice, and a
bounded projection onto the slice preserves the equation and the marked
boundary evaluation. These assertions concern the original native source
space; no identification with the whole weak boundary space is assumed.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Module Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open JainFirst.PaperFaithful.Pearl2
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

section RawJet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a smooth representative the reverse writer gives its literal value
and Cartesian derivative slots in the original compact-disc norm. -/
theorem compactDiscRawJetL_ae_surfaceJet (u : DiscW1p E p) (ξ : ℂ → E)
    (hξ : ContDiff ℝ 1 ξ) (hu : valueL u =ᵐ[discMeasure] ξ) :
    compactDiscRawJetL u =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc ξ := by
  obtain ⟨v, hv, hd⟩ := exists_of_contDiff (p := p) hξ
  have huv : u = v := valueL_injective (Lp.ext (hu.trans hv.symm))
  rw [huv]
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  have hw := (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
    (compactDiscRawJetL_ae v)
  filter_upwards [hw, hv, hd, ae_restrict_mem disc.isOpen.measurableSet] with z hz hv hd hzd
  have hn : Floer.closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall
  rw [hz, hv, hd]
  simp [surfaceJet, compactDiscNorm, fderivWithin_of_mem_nhds hn]

end RawJet

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)

/-- The actual affine coordinate map of the minimal triangle disc. -/
def compactTrineChartLineL : ℂ →L[ℂ] TrineComplexCoordinates :=
  P.toContinuousLinearMap.comp
    ((0 : ℂ →L[ℂ] ℂ).prod
      ((trineDiscScale • ContinuousLinearMap.id ℂ ℂ).prod
        ((-trineDiscScale) • ContinuousLinearMap.id ℂ ℂ)))

@[simp] theorem compactTrineChartLineL_apply (z : ℂ) :
    compactTrineChartLineL P z = P (0, trineDiscScale * z, -(trineDiscScale * z)) := by
  simp [compactTrineChartLineL]

/-- The two marked source fields, pushed through the literal affine disc map. -/
def compactTrineSourceField (j : Fin 2) (z : ℂ) : TrineComplexCoordinates :=
  compactTrineChartLineL P (I * markedOrbitPolynomial j z)

/-- The first field is the differential of the disc applied to `1-z²`. -/
theorem compactTrineSourceField_zero (z : ℂ) :
    compactTrineSourceField P 0 z =
      fderiv ℝ (compactTrineChartLineL P) z (1 - z ^ 2) := by
  have hd : fderiv ℝ (compactTrineChartLineL P) z =
      (compactTrineChartLineL P).restrictScalars ℝ :=
    ((compactTrineChartLineL P).restrictScalars ℝ).fderiv
  rw [hd]
  change compactTrineChartLineL P (I * (-I * (1 - z ^ 2))) =
    compactTrineChartLineL P (1 - z ^ 2)
  congr 1
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- The second field is the differential of the disc applied to `i(1-z)²`. -/
theorem compactTrineSourceField_one (z : ℂ) :
    compactTrineSourceField P 1 z =
      fderiv ℝ (compactTrineChartLineL P) z (I * (1 - z) ^ 2) := by
  have hd : fderiv ℝ (compactTrineChartLineL P) z =
      (compactTrineChartLineL P).restrictScalars ℝ :=
    ((compactTrineChartLineL P).restrictScalars ℝ).fderiv
  rw [hd]
  rfl

private theorem contDiff_compactTrineSourceField (j : Fin 2) :
    ContDiff ℝ ∞ (compactTrineSourceField P j) := by
  exact ((compactTrineChartLineL P).restrictScalars ℝ).contDiff.comp
    (contDiff_const.mul ((markedOrbit_holomorphic j).contDiff.restrict_scalars ℝ))

private def trineSourceScale : ℝ := 2 / Real.sqrt 3

private theorem trineSourceScale_ne_zero : trineSourceScale ≠ 0 :=
  div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 (by norm_num))

private theorem coe_trineSourceScale : (trineSourceScale : ℂ) = 2 * trineDiscScale := by
  simp [trineSourceScale, trineDiscScale, div_eq_mul_inv]

private theorem compactTrineSourceField_frame (j : Fin 2) (z : ℂ) :
    triangleShear z (P.symm (compactTrineSourceField P j z)) =
      trineSourceScale • Pi.single (2 : Fin 3) (markedOrbitPolynomial j z) := by
  rw [compactTrineSourceField, compactTrineChartLineL_apply, P.symm_apply_apply,
    triangleShear_apply]
  funext k
  fin_cases k <;> simp [Complex.real_smul, coe_trineSourceScale]
  ring_nf
  simp [I_sq]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

private theorem representative_splitOrbit (j : Fin 2) (z : closedBall (0 : ℂ) 1) :
    representativeL hq (splitOrbit hq j).val z =
      Pi.single (2 : Fin 3) (markedOrbitPolynomial j z) := by
  funext k
  rw [← split_representative, splitOrbit_coordinates]
  by_cases hk : k = 2
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact representative_markedOrbit hq j z
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    simp

private def trineWeakSourceOrbit (j : Fin 2) : TrineMarkedDomain hq P :=
  (trineMarkedDomainFrame hq P).symm (trineSourceScale • splitOrbit hq j)

private theorem trineWeakSourceOrbit_kernel (j : Fin 2) :
    boundaryDbarL hq id (triangleTangentPlanesOf P) (trineWeakSourceOrbit P hq j) = 0 := by
  apply (trineMarkedRangeFrame (q := q) P).injective
  rw [map_zero, ← trineMarkedDbar_transport]
  change splitBoundaryDbarL hq triangleTwists
    ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm _)) = 0
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, splitOrbit_Dbar, smul_zero]

private theorem representative_trineWeakSourceOrbit (j : Fin 2)
    (z : closedBall (0 : ℂ) 1) :
    representativeL hq (trineWeakSourceOrbit P hq j).val z = compactTrineSourceField P j z := by
  apply P.symm.injective
  apply (triangleShearEquiv z).injective
  change triangleShear z (P.symm (representativeL hq (trineWeakSourceOrbit P hq j).val z)) = _
  rw [← trineMarkedFrame_value]
  change representativeL hq
    ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm _)).val z = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change representativeL hq (trineSourceScale • (splitOrbit hq j).val) z = _
  rw [map_smul, ContinuousMap.smul_apply, representative_splitOrbit,
    triangleShearEquiv_apply, compactTrineSourceField_frame]

private theorem valueL_trineWeakSourceOrbit (j : Fin 2) :
    valueL (trineWeakSourceOrbit P hq j).val =ᵐ[discMeasure] compactTrineSourceField P j := by
  filter_upwards [representativeL_ae hq (trineWeakSourceOrbit P hq j).val,
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hzd
  exact (hz hzd).symm.trans (representative_trineWeakSourceOrbit P hq j
    ⟨z, ball_subset_closedBall hzd⟩)

variable (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf P w)

/-- The actual marked source orbit direction as an element of the original
native compact-disc completion, with no change of source-space definition. -/
def compactTrineSourceOrbit (j : Fin 2) : CompactDiscW1p (p := (q : ℝ≥0∞)) planes :=
  ⟨compactDiscRawJetL (trineWeakSourceOrbit P hq j).val,
    compactDiscRawJetL_mem_of_trine_kernel hq P planes hplanes
      (trineWeakSourceOrbit P hq j) (trineWeakSourceOrbit_kernel P hq j)⟩

private theorem compactTrineWeakL_sourceOrbit (j : Fin 2) :
    compactTrineWeakL hq P planes hplanes (compactTrineSourceOrbit P hq planes hplanes j) =
      trineWeakSourceOrbit P hq j := by
  apply Subtype.ext
  exact compactDiscWeakL_compactDiscRawJetL planes _ _

/-- The native source vector is represented by the Cartesian jet of the
actual pushed-forward source field, including both derivative slots. -/
theorem compactTrineSourceOrbit_raw (j : Fin 2) :
    ((compactTrineSourceOrbit P hq planes hplanes j).val : ℂ →
        TrineComplexCoordinates × TrineComplexCoordinates × TrineComplexCoordinates) =ᵐ[
          surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc (compactTrineSourceField P j) :=
  compactDiscRawJetL_ae_surfaceJet _ _
    ((contDiff_compactTrineSourceField P j).of_le (by simp))
    (valueL_trineWeakSourceOrbit P hq j)

/-- Both literal native source directions solve the actual Cartesian residual. -/
@[simp] theorem compactDiscResidualL_sourceOrbit (j : Fin 2) :
    compactDiscResidualL planes (compactTrineSourceOrbit P hq planes hplanes j) = 0 := by
  apply (compactDiscResidualL_eq_zero_iff planes _).2
  have h := congrArg Subtype.val (compactTrineWeakL_sourceOrbit P hq planes hplanes j)
  change dbarL ((compactTrineWeakL hq P planes hplanes _).val) = 0
  rw [h]
  exact trineWeakSourceOrbit_kernel P hq j

/-- The bounded native readout of the marked boundary value in the split
coordinates of its actual tangent plane. -/
def compactTrineEvaluation : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ] TrineSplitPlane :=
  (ContinuousLinearMap.fst ℝ TrineSplitPlane (ℝ × ℝ)).comp
    ((trineMarkedReadout hq P).comp (compactTrineWeakL hq P planes hplanes))

/-- Centre contact evaluation, normalized on the actual unscaled source
fields of the affine triangle disc, is a bounded two-coordinate slice. -/
def compactTrineSlice : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ] ℝ × ℝ :=
  trineSourceScale⁻¹ • (ContinuousLinearMap.snd ℝ TrineSplitPlane (ℝ × ℝ)).comp
    ((trineMarkedReadout hq P).comp (compactTrineWeakL hq P planes hplanes))

/-- The native marked readout is the literal boundary value, expressed by the
invertible shear in the tangent plane at `1`. -/
theorem compactTrineEvaluation_value
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    (compactTrineEvaluation P hq planes hplanes x).val =
      triangleShear 1 (P.symm (representativeL hq (compactDiscWeakL planes x) (circleInclusion 1))) :=
  trineMarkedReadout_boundary hq P (compactTrineWeakL hq P planes hplanes x)

/-- The source slice reads the actual normal diagonal coordinate at the centre. -/
theorem compactTrineSlice_contact
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    let y := P.symm (representativeL hq (compactDiscWeakL planes x) ⟨0, by simp⟩)
    let d := -I * (y.2.1 - y.2.2)
    compactTrineSlice P hq planes hplanes x = (2 / Real.sqrt 3)⁻¹ • (-d.im, d.re) := by
  change trineSourceScale⁻¹ •
    (trineMarkedReadout hq P (compactTrineWeakL hq P planes hplanes x)).2 = _
  rw [trineMarkedReadout_contact]
  rfl

private theorem trineMarkedReadout_sourceOrbit (j : Fin 2) :
    trineMarkedReadout hq P (trineWeakSourceOrbit P hq j) =
      (0, trineSourceScale • markedModelSlice hq (markedOrbit hq j)) := by
  change trineSplitMarkedReadout hq
    ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  apply Prod.ext
  · change trineSourceScale • boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1
      (splitOrbit hq j) = 0
    rw [splitOrbit_boundary, smul_zero]
  · change trineSourceScale • splitContactCoordinates hq (splitOrbit hq j) = _
    rw [splitContact_on_orbit]

/-- Both actual native source fields fix the marked boundary evaluation. -/
@[simp] theorem compactTrineEvaluation_sourceOrbit (j : Fin 2) :
    compactTrineEvaluation P hq planes hplanes (compactTrineSourceOrbit P hq planes hplanes j) = 0 := by
  change (trineMarkedReadout hq P
    (compactTrineWeakL hq P planes hplanes (compactTrineSourceOrbit P hq planes hplanes j))).1 = 0
  rw [compactTrineWeakL_sourceOrbit, trineMarkedReadout_sourceOrbit]

private theorem compactTrineSlice_sourceOrbit (j : Fin 2) :
    compactTrineSlice P hq planes hplanes (compactTrineSourceOrbit P hq planes hplanes j) =
      markedModelSlice hq (markedOrbit hq j) := by
  change trineSourceScale⁻¹ • (trineMarkedReadout hq P
    (compactTrineWeakL hq P planes hplanes (compactTrineSourceOrbit P hq planes hplanes j))).2 = _
  rw [compactTrineWeakL_sourceOrbit, trineMarkedReadout_sourceOrbit, smul_smul,
    inv_mul_cancel₀ trineSourceScale_ne_zero, one_smul]

@[simp] theorem compactTrineSlice_sourceOrbit_zero :
    compactTrineSlice P hq planes hplanes (compactTrineSourceOrbit P hq planes hplanes 0) = (1, 0) := by
  rw [compactTrineSlice_sourceOrbit, markedModelSlice_orbit_zero]

@[simp] theorem compactTrineSlice_sourceOrbit_one :
    compactTrineSlice P hq planes hplanes (compactTrineSourceOrbit P hq planes hplanes 1) = (0, 1) := by
  rw [compactTrineSlice_sourceOrbit, markedModelSlice_orbit_one]

/-- The literal native source slice is onto its two real normalization coordinates. -/
theorem compactTrineSlice_surjective : Surjective (compactTrineSlice P hq planes hplanes) := by
  rintro ⟨a, b⟩
  refine ⟨a • compactTrineSourceOrbit P hq planes hplanes 0 +
    b • compactTrineSourceOrbit P hq planes hplanes 1, ?_⟩
  simp

/-- The native marked-source slice has codimension exactly two. -/
theorem compactTrineSlice_codimension :
    finrank ℝ (CompactDiscW1p (p := (q : ℝ≥0∞)) planes ⧸
      (compactTrineSlice P hq planes hplanes).ker) = 2 := by
  calc
    _ = finrank ℝ (ℝ × ℝ) :=
      ((compactTrineSlice P hq planes hplanes).toLinearMap.quotKerEquivOfSurjective
        (compactTrineSlice_surjective P hq planes hplanes)).finrank_eq
    _ = 2 := by simp

/-- Subtracting the two native orbit fields imposes the slice and preserves
both the Cartesian equation and the marked boundary value. -/
theorem compactTrineSlice_recovery (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    ∃ y : (compactTrineSlice P hq planes hplanes).ker,
      compactDiscResidualL planes y.val = compactDiscResidualL planes x ∧
      compactTrineEvaluation P hq planes hplanes y.val = compactTrineEvaluation P hq planes hplanes x := by
  refine ⟨⟨x - (compactTrineSlice P hq planes hplanes x).1 • compactTrineSourceOrbit P hq planes hplanes 0 -
    (compactTrineSlice P hq planes hplanes x).2 • compactTrineSourceOrbit P hq planes hplanes 1, ?_⟩, ?_, ?_⟩
  · change compactTrineSlice P hq planes hplanes (_ - _) = 0
    simp only [map_sub, map_smul, compactTrineSlice_sourceOrbit_zero, compactTrineSlice_sourceOrbit_one]
    generalize compactTrineSlice P hq planes hplanes x = y
    rcases y with ⟨a, b⟩
    ext <;> simp
  · simp
  · simp

/-- The two actual native source fields give a bounded right inverse to the slice. -/
def compactTrineOrbitL : (ℝ × ℝ) →L[ℝ] CompactDiscW1p (p := (q : ℝ≥0∞)) planes :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (compactTrineSourceOrbit P hq planes hplanes 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (compactTrineSourceOrbit P hq planes hplanes 1)

@[simp] theorem compactTrineSlice_orbitL (a : ℝ × ℝ) :
    compactTrineSlice P hq planes hplanes (compactTrineOrbitL P hq planes hplanes a) = a := by
  rcases a with ⟨a, b⟩
  simp [compactTrineOrbitL]

/-- The explicit bounded projection onto the original native marked-source slice. -/
def compactTrineSliceProjection : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ]
    (compactTrineSlice P hq planes hplanes).ker :=
  (ContinuousLinearMap.id ℝ _ -
    (compactTrineOrbitL P hq planes hplanes).comp (compactTrineSlice P hq planes hplanes)).codRestrict _
      fun x ↦ by
        change compactTrineSlice P hq planes hplanes
          (x - compactTrineOrbitL P hq planes hplanes (compactTrineSlice P hq planes hplanes x)) = 0
        rw [map_sub, compactTrineSlice_orbitL, sub_self]

/-- The bounded projection fixes every field already in the slice. -/
@[simp] theorem compactTrineSliceProjection_of_mem
    (x : (compactTrineSlice P hq planes hplanes).ker) :
    compactTrineSliceProjection P hq planes hplanes x.val = x := by
  apply Subtype.ext
  change x.val - compactTrineOrbitL P hq planes hplanes
    (compactTrineSlice P hq planes hplanes x.val) = x.val
  have hx : compactTrineSlice P hq planes hplanes x.val = 0 := x.property
  rw [hx, map_zero, sub_zero]

/-- Projecting to the source slice does not change the actual Cartesian residual. -/
@[simp] theorem compactTrineSliceProjection_residual
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactDiscResidualL planes (compactTrineSliceProjection P hq planes hplanes x).val =
      compactDiscResidualL planes x := by
  change compactDiscResidualL planes
    (x - compactTrineOrbitL P hq planes hplanes (compactTrineSlice P hq planes hplanes x)) = _
  simp [compactTrineOrbitL]

/-- Projecting to the source slice does not change the marked boundary value. -/
@[simp] theorem compactTrineSliceProjection_evaluation
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactTrineEvaluation P hq planes hplanes
        (compactTrineSliceProjection P hq planes hplanes x).val =
      compactTrineEvaluation P hq planes hplanes x := by
  change compactTrineEvaluation P hq planes hplanes
    (x - compactTrineOrbitL P hq planes hplanes (compactTrineSlice P hq planes hplanes x)) = _
  simp [compactTrineOrbitL]

private theorem trineMarkedReadout_kernel_surjective :
    Surjective ((trineMarkedReadout hq P).domRestrict
      (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker) := by
  intro a
  obtain ⟨x, hxD, hxR⟩ := trineSplitMarked_kernel_evaluation hq a
  let y : TrineMarkedDomain hq P := (trineMarkedDomainFrame hq P).symm x
  have hy : boundaryDbarL hq id (triangleTangentPlanesOf P) y = 0 := by
    apply (trineMarkedRangeFrame (q := q) P).injective
    rw [map_zero, ← trineMarkedDbar_transport]
    change splitBoundaryDbarL hq triangleTwists
      ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm x)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hxD
  refine ⟨⟨y, hy⟩, ?_⟩
  change trineSplitMarkedReadout hq
    ((trineMarkedDomainFrame hq P) ((trineMarkedDomainFrame hq P).symm x)) = a
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hxR

/-- Boundary evaluation and centre contact coordinates parametrize the entire
five-dimensional kernel of the actual native Cartesian residual. -/
def compactTrineKernelReadout : (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker →ₗ[ℝ]
    TrineSplitPlane × (ℝ × ℝ) :=
  ((trineMarkedReadout hq P).domRestrict
    (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker).toLinearMap.comp
      (compactTrineKernelRead hq P planes hplanes)

theorem compactTrineKernelReadout_bijective :
    Bijective (compactTrineKernelReadout P hq planes hplanes) := by
  have hsurj : Surjective (compactTrineKernelReadout P hq planes hplanes) :=
    (trineMarkedReadout_kernel_surjective P hq).comp
      (compactTrineKernelRead_bijective hq P planes hplanes).2
  let : FiniteDimensional ℝ (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker :=
    finiteDimensional_compactTrineKernel hq P planes hplanes
  have htarget : finrank ℝ (TrineSplitPlane × (ℝ × ℝ)) = 5 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      splitPlaneRealCoordinates.finrank_eq, Module.finrank_fin_fun]
  have heq : finrank ℝ (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker =
      finrank ℝ (TrineSplitPlane × (ℝ × ℝ)) :=
    (finrank_compactTrineKernel hq P planes hplanes).trans htarget.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V := (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker)
    (V₂ := TrineSplitPlane × (ℝ × ℝ)) heq
    (f := compactTrineKernelReadout P hq planes hplanes)).2 hsurj, hsurj⟩

/-- Every marked tangent value is attained by a native kernel element satisfying
the actual two-coordinate source normalization. -/
theorem compactTrineSlice_kernel_evaluation (a : TrineSplitPlane) :
    ∃ x : (compactTrineSlice P hq planes hplanes).ker,
      compactDiscResidualL planes x.val = 0 ∧
      compactTrineEvaluation P hq planes hplanes x.val = a := by
  obtain ⟨u, hu⟩ := (compactTrineKernelReadout_bijective P hq planes hplanes).2 (a, 0)
  have hs : compactTrineSlice P hq planes hplanes u.val = 0 := by
    change trineSourceScale⁻¹ • (compactTrineKernelReadout P hq planes hplanes u).2 = 0
    rw [hu, smul_zero]
  refine ⟨⟨u.val, hs⟩, u.property, ?_⟩
  exact congrArg Prod.fst hu

private theorem compactTrineSlice_contact_zero
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
    (hx : compactTrineSlice P hq planes hplanes x = 0) :
    (trineMarkedReadout hq P (compactTrineWeakL hq P planes hplanes x)).2 = 0 := by
  change trineSourceScale⁻¹ •
    (trineMarkedReadout hq P (compactTrineWeakL hq P planes hplanes x)).2 = 0 at hx
  exact (smul_eq_zero.mp hx).resolve_left (inv_ne_zero trineSourceScale_ne_zero)

/-- The native sliced kernel field with a prescribed marked value is unique. -/
theorem compactTrineSlice_kernel_evaluation_unique (a : TrineSplitPlane) :
    ∃! x : (compactTrineSlice P hq planes hplanes).ker,
      compactDiscResidualL planes x.val = 0 ∧
      compactTrineEvaluation P hq planes hplanes x.val = a := by
  obtain ⟨x, hxD, hxe⟩ := compactTrineSlice_kernel_evaluation P hq planes hplanes a
  refine ⟨x, ⟨hxD, hxe⟩, fun y hy ↦ ?_⟩
  apply Subtype.ext
  have he : compactTrineKernelReadout P hq planes hplanes ⟨y.val, hy.1⟩ =
      compactTrineKernelReadout P hq planes hplanes ⟨x.val, hxD⟩ := by
    apply Prod.ext
    · exact hy.2.trans hxe.symm
    · exact (compactTrineSlice_contact_zero P hq planes hplanes y.val y.property).trans
        (compactTrineSlice_contact_zero P hq planes hplanes x.val x.property).symm
  exact congrArg (fun u : (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker ↦ u.val)
    ((compactTrineKernelReadout_bijective P hq planes hplanes).1 he)

/-- The original native kernel with the two marked source directions removed. -/
def compactTrineSlicedKernel : Submodule ℝ (CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :=
  (compactDiscResidualL planes).ker ⊓ (compactTrineSlice P hq planes hplanes).ker

/-- The bounded marked evaluation restricted to the actual native sliced kernel. -/
def compactTrineSlicedKernelEvaluation : compactTrineSlicedKernel P hq planes hplanes →L[ℝ]
    TrineSplitPlane :=
  (compactTrineEvaluation P hq planes hplanes).domRestrict (compactTrineSlicedKernel P hq planes hplanes)

theorem compactTrineSlicedKernelEvaluation_bijective :
    Bijective (compactTrineSlicedKernelEvaluation P hq planes hplanes) := by
  constructor
  · intro x y he
    let x' : (compactTrineSlice P hq planes hplanes).ker := ⟨x.val, x.property.2⟩
    let y' : (compactTrineSlice P hq planes hplanes).ker := ⟨y.val, y.property.2⟩
    have hx : compactDiscResidualL planes x'.val = 0 ∧
        compactTrineEvaluation P hq planes hplanes x'.val =
          compactTrineEvaluation P hq planes hplanes x.val := ⟨x.property.1, rfl⟩
    have hy : compactDiscResidualL planes y'.val = 0 ∧
        compactTrineEvaluation P hq planes hplanes y'.val =
          compactTrineEvaluation P hq planes hplanes x.val := ⟨y.property.1, he.symm⟩
    have hxy := (compactTrineSlice_kernel_evaluation_unique P hq planes hplanes
      (compactTrineEvaluation P hq planes hplanes x.val)).unique hx hy
    apply Subtype.ext
    exact congrArg (fun z : (compactTrineSlice P hq planes hplanes).ker ↦ z.val) hxy
  · intro a
    obtain ⟨x, hxD, hxe⟩ := compactTrineSlice_kernel_evaluation P hq planes hplanes a
    exact ⟨⟨x.val, hxD, x.property⟩, hxe⟩

/-- Marked boundary evaluation identifies the native sliced kernel with the
three-dimensional tangent plane of the boundary condition. -/
def compactTrineSlicedKernelEquiv : compactTrineSlicedKernel P hq planes hplanes ≃ₗ[ℝ]
    TrineSplitPlane :=
  LinearEquiv.ofBijective (compactTrineSlicedKernelEvaluation P hq planes hplanes).toLinearMap
    (compactTrineSlicedKernelEvaluation_bijective P hq planes hplanes)

/-- Removing the two actual source directions leaves a native kernel of real dimension three. -/
theorem finrank_compactTrineSlicedKernel :
    finrank ℝ (compactTrineSlicedKernel P hq planes hplanes) = 3 := by
  rw [(compactTrineSlicedKernelEquiv P hq planes hplanes).finrank_eq,
    splitPlaneRealCoordinates.finrank_eq, Module.finrank_fin_fun]

end JainFirst.NativeInterface.V2
