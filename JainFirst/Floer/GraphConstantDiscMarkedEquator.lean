module

public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.Floer.GraphActiveDiscRegularity
public import JainFirst.Floer.RoundDiscProductEquatorRealChart
public import JainFirst.Floer.GraphConstantDiscEvaluationKernel
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.GraphConstantDiscEvaluationKernel
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# The actual constant equator section with its marked support chart

The existing canonical equator source, nonlinear physical map, residual,
region and represented core are retained. The kernel's actual real
marked coordinate gives the original equator chart, and every zero is
that same constant physical sphere map on the whole closed disc.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "P" => roundDiscEquatorNativePlanes 0
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "e" => roundDiscEquatorModelLinear

/-- The actual native real tangent line, in its original physical model. -/
def graphConstantDiscEquatorTangentEquiv : P ≃L[ℝ] ℝ := by
  let read : P →L[ℝ] ℝ := Complex.reCLM.comp
    ((e).toContinuousLinearMap.comp (P).subtypeL)
  let write : ℝ →L[ℝ] P :=
    ((e).symm.toContinuousLinearMap.comp Complex.ofRealCLM).codRestrict P (by
      intro c
      change e ((e).symm (c : ℂ)) ∈ roundDiscConstantPlanes 0
      rw [(e).apply_symm_apply, roundDiscConstantPlanes_mem]
      exact Complex.ofReal_im c)
  refine ContinuousLinearEquiv.equivOfInverse read write ?_ ?_
  · intro c
    apply Subtype.ext
    apply (e).injective
    change e ((e).symm (((e c.val).re : ℝ) : ℂ)) = e c.val
    rw [(e).apply_symm_apply]
    apply Complex.ext
    · exact Complex.ofReal_re _
    · have hc := c.property
      change e c.val ∈ roundDiscConstantPlanes 0 at hc
      exact (Complex.ofReal_im _).trans ((roundDiscConstantPlanes_mem 0 _).1 hc).symm
  · intro c
    change (e ((e).symm (c : ℂ))).re = c
    rw [(e).apply_symm_apply]
    exact Complex.ofReal_re c

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "D" => roundDiscEquatorNativeResidual (q := q)
local notation "G" => roundDiscEquatorNativeEquiv (q := q)

/-- The actual equator derivative kernel, evaluated into the same original
physical tangent plane used by its completed raw source. -/
def graphConstantDiscEquatorKernelEquiv (hq : 2 < q) : (D).ker ≃L[ℝ] P :=
  (roundDiscEquatorNativeKernelEquiv hq).trans graphConstantDiscEquatorTangentEquiv.symm

/-- Every original equator kernel vector is its literal constant raw jet. -/
theorem graphConstantDiscEquatorKernel_raw (hq : 2 < q) (x : (D).ker) :
    (x.val.val : ℂ → F × F × F) =ᵐ[μ]
      jet (fun _ ↦ (graphConstantDiscEquatorKernelEquiv hq x).val) := by
  let y : (compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes).ker :=
    ⟨G x.val, (roundDiscEquatorNativeResidual_zero_iff x.val).1 x.property⟩
  have hs := scalarKernel_raw hq y
  have hy : roundDiscConstantKernelEquiv hq y = roundDiscEquatorNativeKernelEquiv hq x := rfl
  have hg : (G x.val).val =ᵐ[μ]
      fun z ↦ compactDiscRawSlotMap (e).toContinuousLinearMap (x.val.val z) := by
    have hv : (G x.val).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val.val :=
      realCompactDiscJetEquiv_val _ _ x.val
    rw [hv]
    exact compactDiscRawSlotMapLp_ae _ _
  have he : e (graphConstantDiscEquatorKernelEquiv hq x).val =
      (roundDiscEquatorNativeKernelEquiv hq x : ℂ) := by
    change e ((e).symm _) = _
    exact (e).apply_symm_apply _
  filter_upwards [hs, hg] with z hs hg
  have h := hg.symm.trans hs
  rw [hy] at h
  have h₀ : (x.val.val z).1 = (graphConstantDiscEquatorKernelEquiv hq x).val := by
    apply (e).injective
    rw [he]
    exact congrArg Prod.fst h
  have h₁ : (x.val.val z).2.1 = 0 := by
    apply (e).injective
    rw [(e).map_zero]
    exact congrArg (fun t : ℂ × ℂ × ℂ ↦ t.2.1) h
  have h₂ : (x.val.val z).2.2 = 0 := by
    apply (e).injective
    rw [(e).map_zero]
    exact congrArg (fun t : ℂ × ℂ × ℂ ↦ t.2.2) h
  simp only [surfaceJet, compactDiscNorm, one_smul, fderivWithin_const_apply, zero_apply]
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

/-- The original canonical equator section with its exact completed-zero
chart to the original equator support, at every phase. -/
def graphConstantEquatorDiscMarkedSection (hq : 2 < q) (a : Circle) :
    GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P TiltedTorus.sphereStructure
      (roundDiscSphereEquatorPoint a).val roundDiscSphereEquator 1 := by
  let b := graphCliffordFactorRegularSection hq false a false
  let d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) (fun _ ↦ P)
      TiltedTorus.sphereStructure (fun _ ↦ (roundDiscSphereEquatorPoint a).val)
      roundDiscSphereEquator 1 := {
    U := b.U, core := b.core, map := b.map, frame := b.frame, residual := b.residual,
    open_U := b.open_U, zero_core := b.zero_core, core_subset := b.core_subset,
    core_dense := b.core_dense, map_zero := roundDiscEquatorNativeMap_zero hq a,
    tube := b.tube, boundary := b.boundary, core_smooth := b.core_smooth,
    residual_smooth := b.residual_smooth, residual_zero := b.residual_zero,
    residual_physical := b.residual_physical, linearization := b.linearization,
    hasFDerivAt_zero := b.hasFDerivAt_zero, fredholm := b.fredholm,
    surjective := b.surjective, index_eq := b.index_eq }
  let C₀ := (roundDiscEquatorNativeKernelEquiv hq).toHomeomorph.toOpenPartialHomeomorph.trans
    (roundDiscEquatorRealChart a)
  let Ω : Set (D).ker := Subtype.val ⁻¹' d.U
  have hΩ : IsOpen Ω := d.open_U.preimage continuous_subtype_val
  let C := C₀.restrOpen Ω hΩ
  have hCsrc : C.source = {x : (D).ker | x.val ∈ d.U} := by
    ext x
    change ((x ∈ Set.univ ∧ roundDiscEquatorNativeKernelEquiv hq x ∈ Set.univ) ∧ x ∈ Ω) ↔ _
    simp only [mem_univ, true_and]
    rfl
  refine {
    toGraphDiscRegularSection := d
    kernelEvaluation := graphConstantDiscEquatorKernelEquiv hq
    kernelEvaluation_raw := graphConstantDiscEquatorKernel_raw hq
    zeroChart := C
    zeroChart_source := hCsrc
    zeroChart_at_zero := ?_
    zeroChart_physical := ?_ }
  · change ((roundDiscEquatorRealChart a) (roundDiscEquatorNativeKernelEquiv hq 0)).val = _
    rw [(roundDiscEquatorNativeKernelEquiv hq).map_zero, roundDiscEquatorRealChart_zero]
  · intro x hx z hz
    change roundDiscEquatorNativeMap hq a x.val z =
      (roundDiscEquatorRealChart a (roundDiscEquatorNativeKernelEquiv hq x)).val
    rw [roundDiscEquatorNativeMap, dite_eq_left hz]
    change (roundDiscEquatorCoordinate a).symm
      (e (roundDiscEquatorNativeValue hq x.val ⟨z, hz⟩)) = _
    rw [roundDiscEquatorNativeKernel_value hq x ⟨z, hz⟩]
    rfl

/-- The selected marked section retains the original canonical physical
map on every completed source, before restricting to its zero space. -/
theorem graphConstantEquatorDiscMarkedSection_map (hq : 2 < q) (a : Circle) :
    HEq (graphConstantEquatorDiscMarkedSection hq a).map (roundDiscEquatorNativeMap hq a) := HEq.rfl

/-- The original canonical nonlinear residual is retained literally. -/
theorem graphConstantEquatorDiscMarkedSection_residual (hq : 2 < q) (a : Circle) :
    HEq (graphConstantEquatorDiscMarkedSection hq a).residual
      (fun x ↦ roundDiscEquatorNativeResidual (q := q) x) := HEq.rfl

/-- The actual full derivative is the original canonical equator operator. -/
theorem graphConstantEquatorDiscMarkedSection_linearization (hq : 2 < q) (a : Circle) :
    HEq (graphConstantEquatorDiscMarkedSection hq a).linearization
      (roundDiscEquatorNativeResidual (q := q)) := HEq.rfl

/-- The marked construction keeps the original equator source neighbourhood. -/
theorem graphConstantEquatorDiscMarkedSection_region (hq : 2 < q) (a : Circle) :
    HEq (graphConstantEquatorDiscMarkedSection hq a).U (roundDiscEquatorNativeRegion hq) := HEq.rfl

/-- The marked construction keeps the original represented smooth core. -/
theorem graphConstantEquatorDiscMarkedSection_core (hq : 2 < q) (a : Circle) :
    HEq (graphConstantEquatorDiscMarkedSection hq a).core (roundDiscEquatorNativeCore hq) := HEq.rfl

/-- Every point of the original equator support admits the actual
constant marked section, without supplying a chosen phase. -/
theorem exists_graphConstantEquatorDiscMarkedSection (hq : 2 < q)
    (p : roundDiscSphereEquator) :
    Nonempty (GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P
      TiltedTorus.sphereStructure p.val roundDiscSphereEquator 1) := by
  obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint p
  rw [← ha]
  exact ⟨graphConstantEquatorDiscMarkedSection hq a⟩

end JainFirst.NativeInterface.V2
