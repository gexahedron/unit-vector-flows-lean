module

public import JainFirst.Floer.RoundTrineDiscAmbientSlice
public import JainFirst.Floer.RoundTrineDiscPhysicalCartesian
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.NativeInterface.V2.Decorated
import all JainFirst.Native.CompactDiscTrineSlice

/-!
# The original physical marked automorphism derivatives

The affine coordinate formula for the actual round disc transports the
two fixing-the-mark vector fields through its actual manifold derivative.
At the round zero the moved frame is exactly the coordinate derivative,
so the original native orbit vectors represent these physical fields,
including both Cartesian raw jet slots.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 2800000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private theorem roundTrineMarkedClosedDisc_uniqueDiff : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

private theorem roundTrineReference_withinDerivative (i : Fin 3) (g : TriangleRotationGroup)
    (u : ℂ → TrineProduct) (hu : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ u closedDisc)
    (hmodel : ∀ z, u z = triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)))
    (z : ℂ) (hz : z ∈ closedDisc) (v : ℂ) :
    let ψ := trineRotatedAffineChart i g
    mfderiv triangleModel 𝓘(ℝ, V) ψ (u z)
      (mfderivWithin 𝓘(ℝ, ℂ) triangleModel u closedDisc z
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm v)) =
      fderiv ℝ (compactTrineChartLineL (triangleFactorRotation i)) z v := by
  let ψ := trineRotatedAffineChart i g
  let L := compactTrineChartLineL (triangleFactorRotation i)
  have he : ψ ∘ u = L := by
    funext w
    exact (congrArg ψ (hmodel w)).trans ((trineRotatedAffineChart_rotatedModel i g w).trans
      (compactTrineChartLineL_apply (triangleFactorRotation i) w).symm)
  have hS : u z ∈ ψ.source := by rw [hmodel]; exact rotatedModel_mem_trineRotatedAffineChart i g z
  have hψ := ψ.mdifferentiableAt (by simp) hS
  have hu' := (hu z hz).mdifferentiableWithinAt (by simp)
  have hDiff := roundTrineMarkedClosedDisc_uniqueDiff z hz
  have hK := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hDiff
  have h := mvfderiv_comp_mfderivWithin z hψ hu' hK
  rw [mvfderivWithin_eq_fderivWithin] at h
  have h' := DFunLike.congr_fun h ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm v)
  change fderivWithin ℝ (ψ ∘ u) closedDisc z
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z) ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm v)) = _ at h'
  have hL : DifferentiableAt ℝ (L : ℂ → V) z := (L.restrictScalars ℝ).differentiableAt
  have hh := fderivWithin_eq_fderiv hDiff hL
  rw [ContinuousLinearEquiv.apply_symm_apply, he, hh] at h'
  exact h'.symm

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The two conformal source fields fixing the first marked point. -/
@[expose] def roundTrineMarkedOrbitSource (j : Fin 2) (z : ℂ) : ℂ :=
  ![1 - z ^ 2, I * (1 - z) ^ 2] j

/-- Each native reference orbit vector is the raw jet of the actual
physical pushed-forward conformal vector field fixing the mark at one. -/
theorem roundTrineDiscAmbientOrbit_raw_physical (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (u : ℂ → TrineProduct) (hu : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ u closedDisc)
    (hmodel : ∀ z, u z = triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)))
    (frame : ∀ z, TangentSpace triangleModel (u z) ≃L[ℝ] T)
    (hframe : ∀ z ∈ closedDisc, ∀ v, roundTrineAmbientLinear (frame z v) =
      mfderiv triangleModel 𝓘(ℝ, V) (trineRotatedAffineChart i g) (u z) v) (j : Fin 2) :
    ((roundTrineDiscAmbientOrbit hq i j).val : ℂ → T × T × T) =ᵐ[μ]
      surfaceJet compactDiscNorm closedDisc (fun z ↦ frame z
        (mfderivWithin 𝓘(ℝ, ℂ) triangleModel u closedDisc z
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (roundTrineMarkedOrbitSource j z)))) := by
  let L := roundTrineAmbientLinear
  let f := L.symm ∘ compactTrineSourceField (triangleFactorRotation i) j
  let v (z : ℂ) := frame z (mfderivWithin 𝓘(ℝ, ℂ) triangleModel u closedDisc z
    ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (roundTrineMarkedOrbitSource j z)))
  have hEq : EqOn f v closedDisc := by
    intro z hz
    apply L.injective
    change L (L.symm (compactTrineSourceField (triangleFactorRotation i) j z)) = L (v z)
    dsimp only [v]
    rw [L.apply_symm_apply, hframe z hz,
      roundTrineReference_withinDerivative i g u hu hmodel z hz]
    fin_cases j
    · exact compactTrineSourceField_zero (triangleFactorRotation i) z
    · exact compactTrineSourceField_one (triangleFactorRotation i) z
  have hZ : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [roundTrineDiscAmbientOrbit_raw hq i j, hZ] with z h hz
  have hz' := ball_subset_closedBall hz
  have hD := fderivWithin_congr' (𝕜 := ℝ) hEq hz'
  change (roundTrineDiscAmbientOrbit hq i j).val z = surfaceJet compactDiscNorm closedDisc v z
  rw [h]
  change surfaceJet compactDiscNorm closedDisc f z = surfaceJet compactDiscNorm closedDisc v z
  simp only [surfaceJet, hEq hz', hD]

end JainFirst.NativeInterface.V2
