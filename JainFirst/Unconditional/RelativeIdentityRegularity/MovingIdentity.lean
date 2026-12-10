module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SameTube
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving

/-!
# Identity-state attachment for the actual moving relative section

This consumes the physical readback supplied by `moving_section_realizes` on
the retained reference tube. The relative datum and inverse moving frame are
identified at neck zero for every relative Hilbert parameter. Both moving
directions are included. The geometric parameter derivative is not substituted
for the state derivative.

The final theorem deliberately retains the same-reference-tube interface.
Construction of a joint section on that supplied tube is a predecessor task;
an independently selected chart cannot be passed without an actual comparison.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {D : Type} [Fintype D]
local notation "TargetOf(" d ")" => CobordismFixedBoundaryAmbient (d → UnitSphere)
local notation "ModelOf(" d ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel d))
local notation "FibreOf(" d ")" => ((ℂ × (R² × R²)) × (d → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {form : SmoothTwoForm ModelOf(D) TargetOf(D)} {A : StripData form}
  {O K : Set TargetOf(D)}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(D)}
  (S : SpatialStripTube ModelOf(D) (M := TargetOf(D)) δ planes)

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := FibreOf(D)) 4

variable (Ψ : StripW1p δ planes 4 × Parameter →
    StripLp (E := ((ℂ × (R² × R²)) × (D → R²))) 4)
  (hReadout : ∀ b ∈ S.core, ∀ p ∈ movingNeckNeighborhood 0,
    (Ψ (b,p) : Point → FibreOf(D)) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • (relativeMovingTube W forward S 0 p.1).frame b z
        (continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
          ((relativeMovingTube W forward S 0 p.1).map b) z))

include hReadout

/-- The original moving-family readback at neck zero is exactly the
identity residual in the retained reference frame, at every relative c. -/
theorem moving_identity_readout (c : HilbertParameters × HilbertParameters)
    {b : State} (hb : b ∈ S.core) :
    (Ψ (b,(0,c)) : Point → FibreOf(D)) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z) := by
  have hp : (0,c) ∈ movingNeckNeighborhood 0 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds (0,c))
  filter_upwards [hReadout b hb (0,c) hp,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hFormula hz
  rw [hFormula, translatedData_zero, relativeMovingTube_map_reference,
    relative_frame_reference W forward S 0 (S.core_subset_region hb) (Ioo_subset_Icc_self hz)]

/-- The actual moving identity slice has the original certified state
derivative whenever the supplied section is built on that same tube. All
choices of the original relative parameter and both directions are retained. -/
theorem moving_identity_stateDerivative
    (hContinuous : ContinuousOn Ψ (S.region ×ˢ (univ : Set Parameter)))
    (f : State → Range) {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hUS : U ⊆ S.region) (hf : ContinuousOn f U)
    (hOrdinary : ∀ b ∈ S.core ∩ U, (f b : Point → FibreOf(D)) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (c : HilbertParameters × HilbertParameters) :
    fderiv ℝ (fun b : State ↦ Ψ (b,(0,c))) 0 = fderiv ℝ f 0 := by
  apply fderiv_eq_of_identity_readout A S f (fun b ↦ Ψ (b,(0,c))) hU h0 hUS hf
  · exact hContinuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb ↦ ⟨hUS hb,mem_univ _⟩)
  · exact hOrdinary
  · intro b hb
    exact moving_identity_readout W forward Kplus Kminus bplus bminus S Ψ hReadout c hb.1

/-- Surjectivity is transferred by exact operator equality and requires
no additional Fredholm, regularity or index hypothesis for the joint section. -/
theorem moving_identity_stateDerivative_surjective
    (hContinuous : ContinuousOn Ψ (S.region ×ˢ (univ : Set Parameter)))
    (f : State → Range) {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hUS : U ⊆ S.region) (hf : ContinuousOn f U)
    (hOrdinary : ∀ b ∈ S.core ∩ U, (f b : Point → FibreOf(D)) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    {L : State →L[ℝ] Range} (hL : HasFDerivAt f L 0) (hOnto : Surjective L)
    (c : HilbertParameters × HilbertParameters) :
    Surjective (fderiv ℝ (fun b : State ↦ Ψ (b,(0,c))) 0) := by
  rw [moving_identity_stateDerivative W forward Kplus Kminus bplus bminus S Ψ hReadout
    hContinuous f hU h0 hUS hf hOrdinary c, hL.fderiv]
  exact hOnto

end JainFirst.Unconditional.RelativeIdentityRegularity
