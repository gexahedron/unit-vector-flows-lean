module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceOffset
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceTargetMetric
public import JainFirst.Unconditional.DiscResidual.Pointwise
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! Quantitative original L4 target bound for the actual completed ordinary
minimal-disc faces at their existing center and exponential weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage DiscResidual

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 45000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := Fibre) 4

local notation "C₀[" a "," node "," hε "]" => ordinaryDiscFaceCore a node hε

/-- The original weighted L4 offset, in every genuine completed centre
frame at this same face, has the real geometric sqrt(ε) residual cost.
The comparison is uniform before the actual attachment coordinate, scale,
transport and positive weight. This includes both nonempty and base stages;
it neither changes the chart nor asserts an inverse. -/
theorem exists_ordinary_disc_face_original_target_error
    (a : OrdinaryFaceFibre G φ P s x upper) :
    ∃ K ≥ (0 : ℝ), ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → ∀ {readAxes : Dart E → Vec3}
        {T : StripProductTransport
          (MixedStageCompatibleCoreMap.straightened C₀[a,node,hε] readAxes)}
        (C : CoefficientSection G φ readAxes C₀[a,node,hε] T (P.data s) δ)
        (e : Y),
        (e : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ * |z.1|) •
          mixedStageCompatibleCoreSpatialZerothResidual G φ readAxes C₀[a,node,hε]
            (P.data s).complexStructure (C.background z, 0)) →
        ‖C.equation e 0‖ ≤ K * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  obtain ⟨B, hB, hFrame⟩ := exists_sphere_product_model_norm_le_original_tame
    (Dart E) (P.data s)
  obtain ⟨C₁, hC₁, hResidual⟩ := exists_residualNorm_le_profile
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (fibreDisc a) (ordinaryFibreDisc_physicalHolomorphic a)
  refine ⟨(B * C₁) * profileLpConst, mul_nonneg (mul_nonneg hB.le hC₁) profileLpConst_pos.le, ?_⟩
  intro node ε hε hε₁ δ hδ readAxes T C e he
  have hBound : ∀ᵐ z ∂μ,
      ‖e z‖ ≤ (B * C₁) * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) := by
    filter_upwards [he, Floer.openStrip_ae] with z hez hz
    rw [hez, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      C.centreResidual_norm hz, ordinaryDiscFaceCore_map]
    have hp :
        ‖(show Fibre from stripResidual (P.data s) (ordinaryPreglue a node hε) z)‖ ≤
          B * residualNorm (P.data s) (ordinaryPreglue a node hε) z :=
      hFrame z.2 (Ioo_subset_Icc_self hz) (stripMap (ordinaryPreglue a node hε) z)
        (stripResidual (P.data s) (ordinaryPreglue a node hε) z)
    have hProfile : residualNorm (P.data s) (ordinaryPreglue a node hε) z ≤
        C₁ * profile ε (sideCoordinate upper node z) := hResidual node ε hε hε₁ z hz
    calc
      _ ≤ Real.exp (δ * |z.1|) *
          (B * residualNorm (P.data s) (ordinaryPreglue a node hε) z) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
      _ ≤ Real.exp (δ * |z.1|) * (B * (C₁ * profile ε (sideCoordinate upper node z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProfile hB.le) (Real.exp_nonneg _)
      _ = _ := by ring
  obtain ⟨e', he', hNorm⟩ := exists_stripLp_of_le_weighted_profile upper node
    (Lp.memLp e).aestronglyMeasurable (mul_nonneg hB.le hC₁) hδ hε hε₁ hBound
  have hEq : e' = e := Lp.ext he'
  rw [C.equation_zero, ← hEq]
  exact hNorm

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_disc_face_original_target_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_disc_face_original_target_error

end JainFirst.Unconditional.DiscNonlinear
