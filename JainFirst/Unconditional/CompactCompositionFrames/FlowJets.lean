module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.Flow
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! The compact interval and a fixed ambient ball give one derivative bound for applying either direction of the selected flow. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


theorem exists_lift_bound {Q : ℝ × (D → Vec3) → D → Vec3} (hQ : ContDiff ℝ ∞ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Point → (D → Vec3)) (z : Point), z ∈ S₀ → ‖Y z‖ ≤ 1 →
      DifferentiableWithinAt ℝ Y S₀ z →
      ‖fderivWithin ℝ (fun w ↦ Q (w.2, Y w)) S₀ z‖ ≤
        C * (1 + ‖fderivWithin ℝ Y S₀ z‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound_of_compact hQ
    (isCompact_Icc.prod (isCompact_closedBall (0 : D → Vec3) 1))
  refine ⟨C, hC0, fun Y z hz hY hdY ↦ ?_⟩
  let LY := fderivWithin ℝ Y S₀ z
  have hF : HasFDerivWithinAt (fun w : Point ↦ (w.2, Y w))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod LY) S₀ z :=
    hasFDerivAt_snd.hasFDerivWithinAt.prodMk hdY.hasFDerivWithinAt
  have hmem : ((z.2, Y z) : ℝ × (D → Vec3)) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : D → Vec3) 1 :=
    ⟨hz, mem_closedBall_zero_iff.mpr hY⟩
  have hG := (hQ.differentiable (by simp) (z.2, Y z)).hasFDerivAt
  have hcomp := hG.comp_hasFDerivWithinAt z hF
  change HasFDerivWithinAt (fun w ↦ Q (w.2, Y w)) _ S₀ z at hcomp
  rw [hcomp.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _ hmem) ?_
    (norm_nonneg _) hC0)
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have := norm_nonneg LY
  exact max_le (by linarith) (by linarith)

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : ChordFlowCoordinates P L₀ L₁ γ V}
  (F : AmbientFlow C)

include F in
theorem AmbientFlow.exists_straight_bound (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) {B : ℝ}
    (hB : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap m z)) S₀ z‖ ≤ B) :
    ∃ B' : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (C.straight m z)) S₀ z‖ ≤ B' := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_lift_bound F.back_smooth
  refine ⟨Cq * (1 + B), fun z hz ↦ ?_⟩
  have hd : DifferentiableWithinAt ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap m z)) S₀ z :=
    (((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
      |>.differentiableOn (by simp)) z hz
  have hEq : EqOn (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (C.straight m z))
      (fun w ↦ F.backward
        (w.2, cobordismFixedBoundary_sphereProductInclusion D (stripMap m w))) S₀ :=
    fun w hw ↦ (F.read_back w.2 hw _).symm
  rw [fderivWithin_congr' hEq hz]
  refine (hCq (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z)) z hz
    (norm_sphereIncl_le _) hd).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [hB z hz]) hCq0

include F in
/-- **Unstraightening bound.** One constant `C` such that for every compactified map the ambient
derivative is at most `C (1 + ‖ambient derivative of the straightened map‖)`. -/
theorem AmbientFlow.exists_unstraight_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (m : C(Square, D → UnitSphere)) (z : Point), z ∈ S₀ →
      DifferentiableWithinAt ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
        (C.straight m z)) S₀ z →
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z))
        S₀ z‖ ≤ C₀ * (1 + ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
          (C.straight m z)) S₀ z‖) := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_lift_bound F.smooth
  refine ⟨Cq, hCq0, fun m z hz hd ↦ ?_⟩
  have hEq : EqOn (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z))
      (fun w ↦ F.forward
        (w.2, cobordismFixedBoundary_sphereProductInclusion D (C.straight m w))) S₀ :=
    fun w hw ↦ by
      change incl (stripMap m w) = F.forward (w.2,incl (C.straight m w))
      rw [F.read w.2 hw, ChordFlowCoordinates.straight, C.flow_back]
  rw [fderivWithin_congr' hEq hz]
  exact hCq (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (C.straight m z)) z hz
    (norm_sphereIncl_le _) hd

end JainFirst.Unconditional.CompactCompositionFrames
