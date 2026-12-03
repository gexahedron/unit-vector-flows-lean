module

public import JainFirst.Native.CompactDiscWeakCompletion
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscSobolev
import all JainFirst.DiscRotatingLine
import all JainFirst.DiscSplit
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The minimal triangle-disc kernel in the native compact-disc completion

The weak kernel in the split frame consists of conjugate-reciprocal
polynomials. The inverse holomorphic shear therefore gives a smooth
representative of every kernel element in the original triangle coordinates.
The compact-disc cutoff construction puts its literal Cartesian jet in the
native completion. Thus the native and weak kernels agree, without a density
theorem for arbitrary fields satisfying the moving boundary condition.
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

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- The entire weak rotating kernel has polynomial representatives, including
its values at the boundary. -/
theorem rotating_kernel_polynomial (k : ℤ) (u : RotatingW1p hq k)
    (hu : rotatingDbarL hq k u = 0) :
    ∃ P : Polynomial ℂ, ∀ z : closedBall (0 : ℂ) 1,
      representativeL hq u.val z = P.eval (z : ℂ) := by
  let x : (rotatingDbarL hq k).ker := ⟨u, hu⟩
  let g := rotatingDbarKernelEquiv hq k x
  let Q := (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel k).symm g
  refine ⟨Q.val, fun z ↦ ?_⟩
  exact (eval_conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel_symm_apply g z).symm

/-- In the split triangle frame every weak kernel element is represented by
three actual polynomials. -/
theorem trineSplit_kernel_polynomial (u : TrineSplitDomain hq)
    (hu : splitBoundaryDbarL hq triangleTwists u = 0) :
    ∃ P : Fin 3 → Polynomial ℂ, ∀ z : closedBall (0 : ℂ) 1,
      representativeL hq u.val z = fun i ↦ (P i).eval (z : ℂ) := by
  have hz (i : Fin 3) : rotatingDbarL hq (triangleTwists i)
      (domainCoordinatesEquiv hq triangleTwists u i) = 0 := by
    have h := DFunLike.congr_fun (splitCoordinates_commute hq triangleTwists) u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hu, map_zero] at h
    exact (congrFun h i).symm
  choose P hP using fun i ↦ rotating_kernel_polynomial hq (triangleTwists i)
    (domainCoordinatesEquiv hq triangleTwists u i) (hz i)
  refine ⟨P, fun z ↦ funext fun i ↦ ?_⟩
  exact (split_representative hq u z i).symm.trans (hP i z)

variable (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)

/-- Every weak kernel element in the actual triangle coordinates has a smooth
representative on the whole coordinate plane. -/
theorem trine_kernel_smooth_representative (u : TrineMarkedDomain hq P)
    (hu : boundaryDbarL hq id (triangleTangentPlanesOf P) u = 0) :
    ∃ ξ : ℂ → TrineComplexCoordinates, ContDiff ℝ ∞ ξ ∧
      (∀ z : closedBall (0 : ℂ) 1, representativeL hq u.val z = ξ z) ∧
      valueL u.val =ᵐ[discMeasure] ξ := by
  let v := trineMarkedDomainFrame hq P u
  have hv : splitBoundaryDbarL hq triangleTwists v = 0 := by
    rw [trineMarkedDbar_transport, hu, map_zero]
  obtain ⟨Q, hQ⟩ := trineSplit_kernel_polynomial hq v hv
  let y (z : ℂ) : Fin 3 → ℂ := fun i ↦ (Q i).eval z
  let ξ (z : ℂ) := P (triangleShearInv z (y z))
  have hy : ContDiff ℝ ∞ y := contDiff_pi.2 fun i ↦
    ((Q i).differentiable.contDiff).restrict_scalars ℝ
  have hξ : ContDiff ℝ ∞ ξ := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ P
      (triangleShearInvConst (y z) + z ^ 2 • triangleShearInvQuad (y z)))
    exact (P.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (((triangleShearInvConst.restrictScalars ℝ).contDiff.comp hy).add
        ((contDiff_id.pow 2).smul ((triangleShearInvQuad.restrictScalars ℝ).contDiff.comp hy)))
  have hr (z : closedBall (0 : ℂ) 1) : representativeL hq u.val z = ξ z := by
    have hf := trineMarkedFrame_value hq P u z
    rw [hQ z] at hf
    have hi := congrArg (fun y ↦ P (triangleShearInv z y)) hf
    have hleft := DFunLike.congr_fun (triangleShearInv_comp_triangleShear z)
      (P.symm (representativeL hq u.val z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hleft
    rw [hleft, P.apply_symm_apply] at hi
    exact hi.symm
  refine ⟨ξ, hξ, hr, ?_⟩
  filter_upwards [representativeL_ae hq u.val, ae_restrict_mem disc.isOpen.measurableSet]
    with z hz hzd
  exact (hz hzd).symm.trans (hr ⟨z, ball_subset_closedBall hzd⟩)

variable (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf P w)

include hq hplanes

/-- The native compact-disc readout with precisely the tangent planes of the
minimal triangle disc, after the fixed coordinate change `P`. -/
def compactTrineWeakL : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ]
    TrineMarkedDomain hq P :=
  (compactDiscWeakL planes).codRestrict _ fun u ↦ by
    have h := compactDiscWeakL_mem_boundarySubmodule planes hq u
    apply (mem_boundarySubmodule hq id (triangleTangentPlanesOf P)).2
    intro w
    rw [← hplanes w]
    exact (mem_boundarySubmodule hq id (fun z : Circle ↦ planes z)).1 h w

/-- No native value or derivative slot is lost in the triangle readout. -/
theorem compactTrineWeakL_injective : Injective (compactTrineWeakL hq P planes hplanes) := by
  intro u v huv
  exact compactDiscWeakL_injective planes (congrArg Subtype.val huv)

/-- The polynomial kernel classification, rather than a rough boundary-density
assumption, puts every weak triangle kernel element in the native completion. -/
theorem compactDiscRawJetL_mem_of_trine_kernel (u : TrineMarkedDomain hq P)
    (hu : boundaryDbarL hq id (triangleTangentPlanesOf P) u = 0) :
    compactDiscRawJetL u.val ∈ CompactDiscW1p (p := (q : ℝ≥0∞)) planes := by
  obtain ⟨ξ, hξ, hr, hv⟩ := trine_kernel_smooth_representative hq P u hu
  apply compactDiscRawJetL_mem_of_smooth_representative planes u.val ξ isOpen_univ
    (subset_univ _) hξ.contDiffOn _ hv
  intro z hz
  let w : Circle := ⟨z, hz⟩
  have hb := (mem_boundarySubmodule hq id (triangleTangentPlanesOf P)).1 u.property w
  change representativeL hq u.val (circleInclusion w) ∈ triangleTangentPlanesOf P w at hb
  rw [hr (circleInclusion w)] at hb
  exact (hplanes w).symm ▸ hb

/-- The native residual kernel maps to the actual weak triangle kernel. -/
def compactTrineKernelRead : (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker →ₗ[ℝ]
    (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker :=
  (((compactTrineWeakL hq P planes hplanes).toLinearMap).comp
    (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker.subtype).codRestrict _ fun u ↦
      (compactDiscResidualL_eq_zero_iff planes u.val).1 u.property

/-- The two kernels agree even without identifying the full source spaces. -/
theorem compactTrineKernelRead_bijective : Bijective (compactTrineKernelRead hq P planes hplanes) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    exact compactTrineWeakL_injective hq P planes hplanes (congrArg Subtype.val huv)
  · intro u
    have hm := compactDiscRawJetL_mem_of_trine_kernel hq P planes hplanes u.val u.property
    let x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes := ⟨compactDiscRawJetL u.val.val, hm⟩
    have hx : compactDiscWeakL planes x = u.val.val :=
      compactDiscWeakL_compactDiscRawJetL planes u.val.val hm
    have hzero : compactDiscResidualL planes x = 0 := by
      apply (compactDiscResidualL_eq_zero_iff planes x).2
      rw [hx]
      exact u.property
    refine ⟨⟨x, hzero⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx

/-- Exact linear identification of the original native residual kernel with
the weak kernel in the product chart. -/
def compactTrineKernelEquiv : (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker ≃ₗ[ℝ]
    (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker :=
  LinearEquiv.ofBijective (compactTrineKernelRead hq P planes hplanes)
    (compactTrineKernelRead_bijective hq P planes hplanes)

/-- The actual native compact-disc residual has a finite-dimensional kernel. -/
theorem finiteDimensional_compactTrineKernel :
    FiniteDimensional ℝ (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker := by
  let : FiniteDimensional ℝ (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker :=
    (triangleDiscDbarLOf_isFredholm_index_surjective hq P).1.finite_ker
  exact LinearEquiv.finiteDimensional
    (V := (boundaryDbarL hq id (triangleTangentPlanesOf P)).ker)
    (V₂ := (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker)
    (compactTrineKernelEquiv hq P planes hplanes).symm

/-- The actual native kernel has real dimension five. -/
theorem finrank_compactTrineKernel :
    finrank ℝ (compactDiscResidualL (p := (q : ℝ≥0∞)) planes).ker = 5 := by
  rw [(compactTrineKernelEquiv hq P planes hplanes).finrank_eq]
  obtain ⟨_, hi, hs⟩ := triangleDiscDbarLOf_isFredholm_index_surjective hq P
  exact ((boundaryDbarL hq id (triangleTangentPlanesOf P)).finrank_ker_eq_iff_index_eq hs).2 hi

end JainFirst.NativeInterface.V2
