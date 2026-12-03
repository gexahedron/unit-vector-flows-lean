module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.Floer.V4.PairExistence.SpatialStripNewtonCorrection

/-!
# Uniform native Newton bounds for the actual trine splice

The original weighted Sobolev value estimate gives one completed source
ball for every moving trace space in the family. Together with the produced
whole-strip coefficient bound, this gives a Newton radius chosen before the
neck, the physical tube, the right inverse, and the residual.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Whole" => TrineGluingWholeFeatures
local notation "PairFeatures" => (TrineSpatialFeatures × TrineSpatialFeatures × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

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

/-- The value-reader bound, genuine nonlinear source ball, fibre
Lipschitz estimate, and scalar Newton smallness are all uniform in the
physical neck. No Morrey constant or nonlinear source radius is assumed. -/
theorem exists_trineGluing_uniform_newtonBounds
    (hδ : 0 ≤ δ) (hr : 0 < r) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ), 4*M*(2*A.bound*C)*ρ ≤ 1 ∧
      ∀ (ℓ : ℝ) (Z : Packet ℓ),
        ‖Z.tube.fullBoundedValue‖ ≤ C ∧
        closedBall (0 : Source ℓ) ρ ⊆ Z.tube.region ∧
        ∀ z : Point, ∀ x y : Fibre,
          x ∈ ball 0 Z.tube.radius → y ∈ ball 0 Z.tube.radius →
          ‖G (wholeBackground ℓ z,x)-G (wholeBackground ℓ z,y)‖ ≤ A.bound*‖x-y‖ ∧
          ‖fiberHadamardFactor F (wholeBackground ℓ z,x)-fiberHadamardFactor F (wholeBackground ℓ z,y)‖ ≤ A.bound*‖x-y‖ := by
  obtain ⟨C,hC,hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (I := I₃) (M := P) δ hδ
  let k := 4*M*(2*A.bound*C)
  have hk : 0 ≤ k := by
    dsimp only [k]
    exact mul_nonneg (mul_nonneg (by norm_num) hM)
      (mul_nonneg (mul_nonneg (by norm_num) A.bound_nonneg) hC.le)
  let ρ := min (r/(2*C)) (1/(1+k))
  have hρ : 0 < ρ := lt_min (div_pos hr (mul_pos (by norm_num) hC))
    (div_pos zero_lt_one (by linarith only [hk]))
  have hSmall : k*ρ ≤ 1 := by
    calc
      k*ρ ≤ k*(1/(1+k)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk
      _ = k/(1+k) := by ring
      _ ≤ 1 := (div_le_one (by linarith only [hk])).mpr (by linarith)
  refine ⟨C,hC,ρ,hρ,hSmall,fun ℓ Z ↦ ?_⟩
  have hV := hValue (tracePlanes ℓ) Z.tube
  refine ⟨hV,?_,?_⟩
  · intro x hx
    rw [Z.tube.region_eq_fullBoundedValue_preimage,mem_preimage,mem_ball_zero_iff]
    have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
    calc
      ‖Z.tube.fullBoundedValue x‖ ≤ ‖Z.tube.fullBoundedValue‖*‖x‖ :=
        Z.tube.fullBoundedValue.le_opNorm x
      _ ≤ C*‖x‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ ≤ C*ρ := mul_le_mul_of_nonneg_left hx' hC.le
      _ ≤ C*(r/(2*C)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
      _ = r/2 := by field_simp
      _ < Z.tube.radius := by rw [Z.radius_eq]; exact half_lt_self hr
  · intro z x y hx hy
    exact A.fibre_lipschitz _ (Z.background_compact (subset_closure (mem_range_self z))) x y
      (ball_subset_ball Z.radius_cap hx) (ball_subset_ball Z.radius_cap hy)

/-- A uniformly bounded inverse of the actual spatial derivative solves
the restored equation on the original moving-trace completion. Every
nonlinear bound used here was produced from the physical component charts.
The correction is unique in the actual inverse range on the fixed ball. -/
theorem exists_trineGluing_nativeNewton_radius
    (hδ : 0 ≤ δ) (hr : 0 < r) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ρ > (0 : ℝ), ∀ (ℓ : ℝ) (Z : Packet ℓ)
      (Q : Target →L[ℝ] Source ℓ),
      (Z.tube.spatialLinearization (wholeBackground ℓ) A.domain A.domain_isOpen G F
        Z.principal_smooth Z.residual_smooth).comp Q = ContinuousLinearMap.id ℝ Target →
      ‖Q‖ ≤ M → ∀ e : Target,
      (e : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ*|z.1|) • F (wholeBackground ℓ z,0)) →
      M*‖e‖ ≤ ρ/2 →
      ∃ x ∈ closedBall (0 : Source ℓ) ρ,
        x ∈ Z.tube.region ∧ x ∈ Q.range ∧
        Z.tube.spatialOffsetSection (wholeBackground ℓ) A.domain A.domain_isOpen G F
          Z.principal_smooth Z.residual_smooth e x = 0 ∧
        ‖x‖ ≤ 2*M*‖e‖ ∧
        (∀ y ∈ closedBall (0 : Source ℓ) ρ, y ∈ Q.range →
          Z.tube.spatialOffsetSection (wholeBackground ℓ) A.domain A.domain_isOpen G F
            Z.principal_smooth Z.residual_smooth e y = 0 → y = x) ∧
        IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
          (fun z w ↦ G (wholeBackground ℓ (z.re,z.im),w))
          (fun z w ↦ -F (wholeBackground ℓ (z.re,z.im),w))
          (fun z ↦ Z.tube.fullBoundedValue x (z.re,z.im)) := by
  obtain ⟨C,hC,ρ,hρ,hSmall,hBounds⟩ :=
    exists_trineGluing_uniform_newtonBounds L R ψ B eL eR N A r W rChart hδ hr M hM
  refine ⟨ρ,hρ,fun ℓ Z Q hQ hNorm e he hDefect ↦ ?_⟩
  obtain ⟨hValue,hRegion,hLip⟩ := hBounds ℓ Z
  obtain ⟨x,hx,hRange,hZero,hEstimate,hUnique,hWeak⟩ :=
    Z.tube.exists_spatialOffsetSection_zero_in_nativeSlice
      (wholeBackground ℓ) A.domain A.domain_isOpen G F Z.principal_smooth Z.residual_smooth
      e he hδ Z.background_mem Q hQ hρ.le hM hC.le A.bound_nonneg
      hNorm hValue hRegion hLip hSmall hDefect
  exact ⟨x,hx,hRegion hx,hRange,hZero,hEstimate,hUnique,hWeak⟩

end JainFirst.Pairwise.TrineAmbient
