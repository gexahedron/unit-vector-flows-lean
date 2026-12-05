module

public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
public import JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionSphere
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.DiscSobolev

/-!
# Intrinsic first-mark evaluation for both physical hemispheres

The actual native trace includes the Cayley factor one half.  The outer
hemisphere changes its sign because the physical reciprocal rotation
inverts the boundary circle.  The derivative is taken on the retained
centre slice, and its kernel preimages come from the actual scalar CR
kernel on that slice.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

local instance graphActiveHemisphereIntrinsicEvaluationSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "L" => roundDiscEquatorModelLinear
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- The reciprocal physical rotation reverses the real Cayley coordinate. -/
theorem graphHemisphereCircleCurve_inv (a : Circle) (r : ℝ) :
    (roundDiscEquatorCircleCurve a⁻¹ r)⁻¹ = roundDiscEquatorCircleCurve a (-r) := by
  apply Subtype.ext
  change (((a⁻¹ : Circle) : ℂ) * (I - (r : ℂ)) / ((r : ℂ) + I))⁻¹ =
    (a : ℂ) * (I - ((-r : ℝ) : ℂ)) / (((-r : ℝ) : ℂ) + I)
  simp only [Circle.coe_inv, Complex.ofReal_neg, div_eq_mul_inv, mul_inv, inv_inv]
  rw [show -(r : ℂ) + I = I - (r : ℂ) by ring]
  ring

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "σ" hq => GraphDiscSliceNormalization.slice (graphActiveHemisphereDiscNormalization hq)
local notation "D" => roundTorusMovingHemisphereDiscNativeResidual (q := q)
local notation "b₁" => (⟨1, by simp⟩ : closedDisc)

/-- Literal real boundary readout, before the physical hemisphere sign. -/
def graphHemisphereNativeMarkedRead (hq : 2 < q) : W →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (Complex.reCLM.comp ((L).toContinuousLinearMap.comp
    ((ContinuousMap.evalCLM ℝ b₁).comp (roundTorusMovingHemisphereDiscNativeValue hq))))

theorem graphHemisphereNativeMarkedRead_lift (hq : 2 < q) (a : Circle) (x : W) :
    (roundDiscSphereEquatorPoint
      (roundDiscEquatorCircleCurve a (graphHemisphereNativeMarkedRead hq x))).val =
        roundTorusMovingHemisphereDiscNativeMap hq a x 1 := by
  obtain ⟨r, hr, hm⟩ := roundTorusMovingHemisphereDiscNativeMap_real_boundary hq a x (1 : Circle)
  have hr' : L (roundTorusMovingHemisphereDiscNativeValue hq x b₁) = (r : ℂ) := by
    simpa only [circleInclusion, Circle.coe_one, one_mul] using hr
  have he : graphHemisphereNativeMarkedRead hq x = r / 2 := by
    change (1 / 2 : ℝ) * (L (roundTorusMovingHemisphereDiscNativeValue hq x b₁)).re = r / 2
    rw [hr', Complex.ofReal_re]
    ring
  rw [he, roundDiscEquatorCircleCurve_embed]
  simpa only [Circle.coe_one, mul_one] using hm.symm

/-- Surjectivity uses the actual normalized scalar kernel, transported
through the original raw-slot equivalence to the real native source. -/
theorem graphHemisphereNativeMarkedRead_kernel_onto (hq : 2 < q) (r : ℝ) :
    ∃ x : (σ hq).ker, D x.val = 0 ∧ graphHemisphereNativeMarkedRead hq x.val = r := by
  obtain ⟨w, hw, he⟩ := (roundTorusMovingHemisphereDiscScalarSliced_regular hq).2.2.2 (2 * r)
  have hx : (G).symm w.val ∈ (σ hq).ker := by
    change roundTorusMovingHemisphereDiscScalarSlice hq (G ((G).symm w.val)) = 0
    rw [(G).apply_symm_apply]
    exact w.property
  refine ⟨⟨(G).symm w.val, hx⟩, ?_, ?_⟩
  · change (roundDiscEquatorTargetEquiv (q := q)).symm
      (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes
        (G ((G).symm w.val))) = 0
    rw [(G).apply_symm_apply]
    change (roundDiscEquatorTargetEquiv (q := q)).symm
      (roundTorusMovingHemisphereDiscScalarSlicedResidual hq w) = 0
    rw [hw, map_zero]
  · change (1 / 2 : ℝ) *
      (L (roundTorusMovingHemisphereDiscNativeValue hq ((G).symm w.val) b₁)).re = r
    rw [roundTorusMovingHemisphereDiscNativeValue_complex, (G).apply_symm_apply]
    change (1 / 2 : ℝ) * roundTorusMovingHemisphereDiscScalarSlicedEvaluation hq w = r
    rw [he]
    ring

/-- Both original hemispheres admit the literal circle-valued first-mark
lift, with full rank on the same section's normalized CR kernel. -/
def graphCliffordActiveNativeEvaluation (hq : 2 < q) (k : Bool) (a : Circle) :
    let d := graphCliffordActivePhysicalSlicedSection hq k a
    GraphDiscNativeEvaluation (X := d.normalization.slice.ker) (𝓡 1) (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
      (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL) := by
  let d := graphCliffordActivePhysicalSlicedSection hq k a
  let R₀ : (σ hq).ker →L[ℝ] ℝ :=
    (graphHemisphereNativeMarkedRead hq).comp (σ hq).ker.subtypeL
  let R : (σ hq).ker →L[ℝ] ℝ := if k then -R₀ else R₀
  let χ := extChartAt (𝓡 1) a
  let c := roundDiscEquatorCircleCurve a
  let U := (c ∘ R) ⁻¹' χ.source
  have hR : ∀ r : ℝ, ∃ x : (σ hq).ker, D x.val = 0 ∧ R x = r := by
    intro r
    cases k
    · exact graphHemisphereNativeMarkedRead_kernel_onto hq r
    · obtain ⟨x, hx, he⟩ := graphHemisphereNativeMarkedRead_kernel_onto hq (-r)
      exact ⟨x, hx, by change -graphHemisphereNativeMarkedRead hq x.val = r; rw [he, neg_neg]⟩
  have hU : IsOpen U := (isOpen_extChartAt_source a).preimage
    ((contMDiff_roundDiscEquatorCircleCurve a).continuous.comp R.continuous)
  have h0 : (0 : (σ hq).ker) ∈ U := by
    change c (R 0) ∈ χ.source
    rw [R.map_zero]
    simpa only [c, roundDiscEquatorCircleCurve_zero] using mem_extChartAt_source a
  have hread (x : (σ hq).ker) : (roundDiscSphereEquatorPoint (c (R x))).val = d.map x.val 1 := by
    cases k
    · exact graphHemisphereNativeMarkedRead_lift hq a x.val
    · change (roundDiscSphereEquatorPoint
        (roundDiscEquatorCircleCurve a (-graphHemisphereNativeMarkedRead hq x.val))).val =
        TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation
          (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ x.val 1)
      rw [← graphHemisphereNativeMarkedRead_lift hq a⁻¹ x.val,
        roundTorusMovingHemisphereDiscReciprocal_circle, graphHemisphereCircleCurve_inv]
  let B := Classical.choose (exists_roundDiscEquatorCircleCurve_extChart_derivative a)
  have hB := Classical.choose_spec (exists_roundDiscEquatorCircleCurve_extChart_derivative a)
  let eval : (σ hq).ker → V := fun x ↦ χ (c (R x)) - χ a
  have he : HasFDerivAt eval (B.toContinuousLinearMap.comp R) 0 := by
    have hB' : HasFDerivAt (fun r : ℝ ↦ χ (c r) - χ a) B.toContinuousLinearMap (R 0) := by
      simpa only [R.map_zero] using hB
    exact hB'.comp 0 R.hasFDerivAt
  let e : GraphDiscNativeEvaluation (X := d.normalization.slice.ker) (𝓡 1)
      (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val) Set.univ
      (fun x : (σ hq).ker ↦ fun z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL) := {
    region := U, open_region := hU, zero_mem := h0,
    region_subset := fun _ _ ↦ Set.mem_univ _, centre := a,
    centre_map := by simpa only [R.map_zero, c, roundDiscEquatorCircleCurve_zero] using hread 0,
    evaluation := eval,
    evaluation_zero := by
      change χ (c (R 0)) - χ a = 0
      simp only [R.map_zero, c, roundDiscEquatorCircleCurve_zero, sub_self],
    lift := fun x hx ↦ ⟨c (R x), hread x, hx, rfl⟩,
    derivative := B.toContinuousLinearMap.comp R, hasFDerivAt_zero := he,
    kernel_onto := fun v ↦ by
      obtain ⟨x, hx, hv⟩ := hR (B.symm v)
      exact ⟨x, hx, by change B (R x) = v; rw [hv, B.apply_symm_apply]⟩ }
  exact e.restrictBase (Subtype.val ⁻¹' d.U)
    (d.open_U.preimage continuous_subtype_val) (d.core_subset d.zero_core)

end JainFirst.NativeInterface.V2
