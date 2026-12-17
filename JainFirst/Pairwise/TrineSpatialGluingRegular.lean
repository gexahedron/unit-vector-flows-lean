module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearNewton
public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# Uniform derivative estimates for the actual nonlinear splice

The quadratic estimate controls the derivative at every sufficiently small
completed state, including the terms involving the weak derivative of that
state. The bound is in the original weighted source and target norms and is
uniform in the physical neck length.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

namespace JainFirst.StripGluing.Nonlinear

private theorem norm_fderiv_sub_le_of_quadratic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {D : E →L[ℝ] F} {K r : ℝ} (hK : 0 ≤ K)
    (hQuadratic : ∀ y ∈ closedBall (0 : E) r, ∀ z ∈ closedBall (0 : E) r,
      ‖remainder f D y - remainder f D z‖ ≤ K * (‖y‖ + ‖z‖) * ‖y-z‖)
    {x : E} (hx : x ∈ ball (0 : E) r) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x - D‖ ≤ 2*K*‖x‖ := by
  have hDeriv : HasFDerivAt (remainder f D) (fderiv ℝ f x - D) x :=
    (hf.hasFDerivAt.sub_const (f 0)).sub D.hasFDerivAt
  apply le_of_forall_pos_le_add
  intro ε hε
  apply hDeriv.le_of_lip' (by positivity)
  have hLimit : Tendsto (fun y : E ↦ K*(‖y‖+‖x‖)) (𝓝 x)
      (𝓝 (K*(‖x‖+‖x‖))) :=
    (continuous_const.mul (continuous_norm.add continuous_const)).tendsto x
  have hNear : ∀ᶠ y : E in 𝓝 x, K*(‖y‖+‖x‖) < 2*K*‖x‖+ε :=
    hLimit.eventually (gt_mem_nhds (by nlinarith))
  filter_upwards [isOpen_ball.mem_nhds hx, hNear] with y hy hBound
  exact (hQuadratic y (ball_subset_closedBall hy) x (ball_subset_closedBall hx)).trans
    (mul_le_mul_of_nonneg_right hBound.le (norm_nonneg _))

end JainFirst.StripGluing.Nonlinear

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

local notation "S" => T.spatialSection background U hU G F hG hF
local notation "D" => T.spatialLinearization background U hU G F hG hF

/-- The restored physical offset has zero derivative at every completed
state in the actual chart region. -/
theorem spatialOffsetSection_fderiv_eq
    (hbackground : background ∈ boundedCompositionDomain U)
    (e : Y) {x : W} (hx : x ∈ T.region) :
    fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF e) x = fderiv ℝ S x := by
  have hSmooth := (T.spatialSection_smooth background U hU G F hG hF hbackground).contDiffAt
    (T.region_isOpen.mem_nhds hx)
  exact ((hSmooth.differentiableAt (by simp)).hasFDerivAt.const_add e).fderiv

/-- The actual derivative at a noncentral state is quantitatively close
to the native central operator. This follows from the nonlinear remainder
estimate and does not replace the derivative by frozen coefficients. -/
theorem norm_spatialSection_fderiv_sub_le
    (hbackground : background ∈ boundedCompositionDomain U) {r C K : ℝ}
    (hReg : closedBall (0 : W) r ⊆ T.region) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hLipschitz : ∀ z : Point, ∀ u v : E,
      u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z,u)-G (background z,v)‖ ≤ K*‖u-v‖ ∧
      ‖fiberHadamardFactor F (background z,u)-fiberHadamardFactor F (background z,v)‖ ≤ K*‖u-v‖)
    {x : W} (hx : x ∈ ball (0 : W) r) :
    ‖fderiv ℝ S x-D‖ ≤ (4*K*C)*‖x‖ := by
  have hSmooth := (T.spatialSection_smooth background U hU G F hG hF hbackground).contDiffAt
    (T.region_isOpen.mem_nhds (hReg (ball_subset_closedBall hx)))
  have hBound := norm_fderiv_sub_le_of_quadratic (by positivity : 0 ≤ 2*K*C)
    (fun y hy z hz ↦ T.norm_spatialRemainder_sub_le background U hU G F hG hF
      hbackground hReg hC hK hValue hLipschitz y z hy hz)
    hx (hSmooth.differentiableAt (by simp))
  exact hBound.trans_eq (by ring)

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.StripGluing

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Whole" => TrineGluingWholeFeatures
local notation "PairFeatures" => (TrineSpatialFeatures × TrineSpatialFeatures × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre) (eL eR : Fibre ≃L[ℝ] Fibre)
  (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
  (A : TrineGluingWholeCoefficientData L R ψ eL eR N)
  (r : ℝ) (W : Set PairFeatures) (rChart : ℝ)

local notation "G" => trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
local notation "wholeBackground" => trineSpatialGluingWholeBackground u v T S L.background R.background
local notation "tracePlanes" => chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate
  ψ L.tube R.tube eL eR B
local notation "Source" => (fun ℓ : ℝ ↦ StripW1p δ (tracePlanes ℓ) 4)
local notation "Target" => StripLp (E := Fibre) 4
local notation "Packet" => TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart

/-- One source radius controls the genuine derivative for every physical
neck and every produced nonlinear tube. Every central right inverse with
the prescribed uniform bound remains an approximate inverse throughout
this ball, with defect at most one half. -/
theorem exists_trineGluing_uniform_derivativeBounds
    (hδ : 0 ≤ δ) (hr : 0 < r) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ), 4*M*(2*A.bound*C)*ρ ≤ 1 ∧
      ∀ (ℓ : ℝ) (Z : Packet ℓ),
        closedBall (0 : Source ℓ) ρ ⊆ Z.tube.region ∧
        ∀ x ∈ ball (0 : Source ℓ) ρ,
          ‖fderiv ℝ (Z.tube.spatialSection (wholeBackground ℓ) A.domain A.domain_isOpen
              G F Z.principal_smooth Z.residual_smooth) x -
            Z.tube.spatialLinearization (wholeBackground ℓ) A.domain A.domain_isOpen
              G F Z.principal_smooth Z.residual_smooth‖ ≤ (4*A.bound*C)*‖x‖ ∧
          ∀ Q : Target →L[ℝ] Source ℓ,
            (Z.tube.spatialLinearization (wholeBackground ℓ) A.domain A.domain_isOpen
              G F Z.principal_smooth Z.residual_smooth).comp Q = ContinuousLinearMap.id ℝ Target →
            ‖Q‖ ≤ M →
            ‖(fderiv ℝ (Z.tube.spatialSection (wholeBackground ℓ) A.domain A.domain_isOpen
              G F Z.principal_smooth Z.residual_smooth) x).comp Q -
              ContinuousLinearMap.id ℝ Target‖ ≤ 1/2 := by
  obtain ⟨C,hC,ρ,hρ,hSmall,hBounds⟩ :=
    exists_trineGluing_uniform_newtonBounds L R ψ B eL eR N A r W rChart hδ hr M hM
  refine ⟨C,hC,ρ,hρ,hSmall,fun ℓ Z ↦ ?_⟩
  obtain ⟨hValue,hRegion,hLip⟩ := hBounds ℓ Z
  refine ⟨hRegion,fun x hx ↦ ?_⟩
  have hDerivative := Z.tube.norm_spatialSection_fderiv_sub_le
    (wholeBackground ℓ) A.domain A.domain_isOpen G F Z.principal_smooth Z.residual_smooth
    Z.background_mem hRegion hC.le A.bound_nonneg hValue hLip hx
  refine ⟨hDerivative,fun Q hQ hNorm ↦ ?_⟩
  let D₀ := Z.tube.spatialLinearization (wholeBackground ℓ) A.domain A.domain_isOpen
    G F Z.principal_smooth Z.residual_smooth
  let Dₓ := fderiv ℝ (Z.tube.spatialSection (wholeBackground ℓ) A.domain A.domain_isOpen
    G F Z.principal_smooth Z.residual_smooth) x
  have hIdentity : Dₓ.comp Q - ContinuousLinearMap.id ℝ Target = (Dₓ-D₀).comp Q := by
    rw [ContinuousLinearMap.sub_comp, hQ]
  change ‖Dₓ.comp Q - ContinuousLinearMap.id ℝ Target‖ ≤ _
  rw [hIdentity]
  have hxNorm : ‖x‖ ≤ ρ := (mem_ball_zero_iff.mp hx).le
  have hCoefficient : 0 ≤ 4*A.bound*C :=
    mul_nonneg (mul_nonneg (by norm_num) A.bound_nonneg) hC.le
  calc
    ‖(Dₓ-D₀).comp Q‖ ≤ ‖Dₓ-D₀‖*‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((4*A.bound*C)*‖x‖)*M :=
      mul_le_mul hDerivative hNorm (norm_nonneg Q) (mul_nonneg hCoefficient (norm_nonneg x))
    _ ≤ ((4*A.bound*C)*ρ)*M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxNorm hCoefficient) hM
    _ = (4*M*(2*A.bound*C)*ρ)/2 := by ring
    _ ≤ 1/2 := div_le_div_of_nonneg_right hSmall (by norm_num)

end JainFirst.Pairwise.TrineAmbient
