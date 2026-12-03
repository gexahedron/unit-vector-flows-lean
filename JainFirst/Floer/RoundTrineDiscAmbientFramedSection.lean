module

public import JainFirst.Floer.RoundTrineDiscNativeResidual
public import JainFirst.Floer.RoundTrineDiscPhysicalCartesian
public import JainFirst.Floer.RoundDiscClassicalJetReadback
public import JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.Floer.RoundTrineDiscNativeResidual
import all JainFirst.Floer.RoundTrineDiscFramedResidual
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.DiscLinearization

/-!
# Literal physical section and exact weak zero set

Read the framed nonlinear residual in its original native real
target. On each represented smooth physical map, it is the actual
manifold Cauchy–Riemann section. Invertibility of the same constructed
moving fibre frame identifies its nonlinear zeros with the original
completed weak equation.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 3600000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem roundTrineDiscAmbientResidual_ae_eq_frameAction (hq : 2 < q) (i : Fin 3)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscAmbientGraph (q := q) i) :
    let u := (e (roundTrineDiscAmbientWeakEquiv hq i x)).val
    roundTrineDiscAmbientResidual hq i e x =ᵐ[μ]
      fun z ↦ roundTrineAmbientLinear.symm (roundTrineFrameAction hq i u ((-2 * I : ℂ) • dbarL u) z) := by
  let L := roundTrineAmbientLinear
  let u := (e (roundTrineDiscAmbientWeakEquiv hq i x)).val
  let f := roundTrineDiscFramedResidual hq i u
  change L.symm.toContinuousLinearMap.compLpL q μ (compactDiscLpWrite f) =ᵐ[μ] _
  exact (L.symm.toContinuousLinearMap.coeFn_compLpL (compactDiscLpWrite f)).trans
    ((compactDiscLpWrite_ae f).mono (fun _ hz ↦ congrArg L.symm hz))

/-- The nonlinear residual computes the exact physical off-shell residual
of any actual smooth graph state in the finite native tube. -/
theorem roundTrineDiscAmbientResidual_ae_eq_physical (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (x : RoundTrineDiscAmbientGraph (q := q) i) (map : ℂ → TrineProduct)
    (frame : ∀ z, TangentSpace triangleModel (map z) ≃L[ℝ] T)
    (hC : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ map closedDisc)
    (hread : ∀ z : K, map z ∈ (trineRotatedAffineChart i g).source ∧
      trineRotatedAffineChart i g (map z) =
        representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z)
    (hframe : ∀ z : K, ∀ v, roundTrineAmbientLinear (frame z v) =
      fiberDerivative (roundTrineDiscFlattening i)
        (z, representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z -
          triangleDiscCoordinates i z)
        (mfderiv triangleModel 𝓘(ℝ, V) (trineRotatedAffineChart i g) (map z) v)) :
    roundTrineDiscAmbientResidual hq i e x =ᵐ[μ] fun z ↦
      frame z (mfderivWithin 𝓘(ℝ, ℂ) triangleModel map closedDisc z
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm I) -
        triangleProductStructure (map z) (mfderivWithin 𝓘(ℝ, ℂ) triangleModel map closedDisc z
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm 1))) := by
  let ψ := trineRotatedAffineChart i g
  let u := (e (roundTrineDiscAmbientWeakEquiv hq i x)).val
  have hψC : ContDiffOn ℝ ∞ (ψ ∘ map) closedDisc :=
    (ψ.contMDiffOn.comp hC (fun z hz ↦ (hread ⟨z, hz⟩).1)).contDiffOn
  have hu := derivativeL_eq_of_smooth_representative hq u (ψ ∘ map)
    (hψC.of_le (by simp)) (fun z ↦ (hread z).2.symm)
  have hμ : μ = discMeasure := compactDiscNorm_measure
  have h' := roundTrineDiscAmbientResidual_ae_eq_frameAction hq i e x
  have hAbs : μ ≪ discMeasure := Measure.absolutelyContinuous_of_le (le_of_eq hμ)
  have hzD : ∀ᵐ z ∂μ, z ∈ disc :=
    (ae_restrict_mem disc.isOpen.measurableSet).filter_mono hAbs.ae_le
  filter_upwards [h', (roundTrineDiscFramedResidual_ae hq i u).filter_mono hAbs.ae_le,
    hu.filter_mono hAbs.ae_le, hzD] with z hA hB hD hz
  let w : K := ⟨z, ball_subset_closedBall hz⟩
  let D := mfderivWithin 𝓘(ℝ, ℂ) triangleModel map closedDisc z
  let k := tangentSpaceCastModel 𝓘(ℝ, ℂ) z
  let P := D (k.symm I) - triangleProductStructure (map z) (D (k.symm 1))
  let L := roundTrineAmbientLinear
  apply L.injective
  change L (roundTrineDiscAmbientResidual hq i e x z) = L (frame z P)
  change roundTrineDiscAmbientResidual hq i e x z = L.symm (roundTrineDiscFramedResidual hq i u z) at hA
  rw [hA, L.apply_symm_apply, hB w.property, hD, hframe w P]
  exact congrArg (fiberDerivative (roundTrineDiscFlattening i) _)
    (roundTrineDiscPhysicalCartesianInChart i g map hC z hz (hread w).1).symm

/-- On the actual invertible fibre neighbourhood the smoothly framed
equation has exactly the same zeros as the actual weak graph equation. -/
theorem roundTrineDiscAmbientResidual_eq_zero_iff_weak (hq : 2 < q) (i : Fin 3)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscAmbientGraph (q := q) i)
    (hInv : ∀ z : K, Injective (fiberDerivative (roundTrineDiscFlattening i)
      (z, representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z -
        triangleDiscCoordinates i z))) :
    roundTrineDiscAmbientResidual hq i e x = 0 ↔
      triangleDiscNonlinearDbar hq i e (roundTrineDiscAmbientWeakEquiv hq i x) = 0 := by
  let u := (e (roundTrineDiscAmbientWeakEquiv hq i x)).val
  let L := roundTrineAmbientLinear
  let c : ℂ := -2 * I
  let f : DiscLp V q := c • dbarL u
  have hμ : μ = discMeasure := compactDiscNorm_measure
  change roundTrineDiscAmbientResidual hq i e x = 0 ↔ dbarL u = 0
  constructor
  · intro h
    have h' := roundTrineDiscAmbientResidual_ae_eq_frameAction hq i e x
    rw [h] at h'
    have hAbs : discMeasure ≪ μ := Measure.absolutelyContinuous_of_le (le_of_eq hμ.symm)
    have hzeroT := (Lp.coeFn_zero T (q : ℝ≥0∞) μ).filter_mono hAbs.ae_le
    have hF : f = 0 := by
      apply Lp.ext
      filter_upwards [h'.filter_mono hAbs.ae_le, hzeroT,
        applyFieldL_ae (q : ℝ≥0∞) (roundTrineFrameField hq i u) f,
        Lp.coeFn_zero V (q : ℝ≥0∞) discMeasure, ae_restrict_mem disc.isOpen.measurableSet]
        with z hz ht hf hzero hzD
      let w : K := ⟨z, ball_subset_closedBall hzD⟩
      change ((0 : Lp T q μ) : ℂ → T) z = L.symm (roundTrineFrameAction hq i u f z) at hz
      have ha : roundTrineFrameAction hq i u f z = 0 := by
        apply L.symm.injective
        rw [← hz, ht, L.symm.map_zero]
        rfl
      rw [roundTrineFrameAction, hf, extendField, dite_eq_left w.property,
        roundTrineFrameField_apply] at ha
      rw [hzero]
      exact hInv w (ha.trans (map_zero _).symm)
    exact (smul_eq_zero.1 hF).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  · intro h
    change roundTrineAmbientTargetL (compactDiscLpWrite (roundTrineFrameAction hq i u f)) = 0
    simp [f, h]

end JainFirst.NativeInterface.V2
