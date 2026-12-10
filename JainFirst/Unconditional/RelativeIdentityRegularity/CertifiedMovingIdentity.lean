module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving
public import JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity

/-!
# The actual moving identity slice retains the certified operator

This combines the physical moving-family readback with the canonical radius
restriction of the original cylindrical certificate.  The completed section is
supplied on that same reference tube; its construction is a separate theorem.
Every relative Hilbert parameter is retained, and the conclusion is literal
equality with the original certificate's state linearization.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeRelativeContinuationMoving.Readout
  Unconditional.ContinuationData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {A : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame
    (cobordismFixedBoundary_fullAmbientInclusion D) u.map}
  (T : CobordismFixedBoundaryCompactTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
  {δ : ℝ}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := Fibre) 4

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)
  (C : CobordismFixedBoundarySpatialSectionData A T δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))
  (Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)))
  (Ψ : StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁) 4 ×
    Parameter → StripLp (E := ((ℂ × (R² × R²)) × (D → R²))) 4)
  (hContinuous : ContinuousOn Ψ (Q.restrictedTube.region ×ˢ (univ : Set Parameter)))
  (hReadout : ∀ b ∈ Q.restrictedTube.core, ∀ p ∈ movingNeckNeighborhood 0,
    (Ψ (b,p) : Point → ((ℂ × (R² × R²)) × (D → R²))) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (relativeMovingTube W forward Q.restrictedTube 0 p.1).frame b z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p.1 p.2)
          ((relativeMovingTube W forward Q.restrictedTube 0 p.1).map b) z))

include hContinuous hReadout

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The state derivative of the actual completed moving family at neck
zero is exactly the original cylindrical operator, for every retained
relative Hilbert parameter and either boundary direction. -/
theorem certifiedMovingIdentity_stateDerivative
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (c : HilbertParameters × HilbertParameters) :
    fderiv ℝ (fun b : State ↦ Ψ (b,(0,c))) 0 = C.linearization := by
  apply identitySlice_fderiv_eq_certifiedLinearization_on_shrink u T h₀ h₁ hZero C
    Q.radius Q.radius_pos Q.radius_le_original Ψ (0,c)
  · exact hContinuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb ↦ ⟨hb,mem_univ _⟩)
  · intro b hb
    exact moving_identity_readout W forward Kplus Kminus bplus bminus
      Q.restrictedTube Ψ hReadout c hb

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- All-strip cylindrical regularity supplies onto-ness of this actual
identity state derivative with no target Fredholm or index premise. -/
theorem certifiedMovingIdentity_stateDerivative_surjective
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hOnto : Surjective C.linearization)
    (c : HilbertParameters × HilbertParameters) :
    Surjective (fderiv ℝ (fun b : State ↦ Ψ (b,(0,c))) 0) := by
  rw [certifiedMovingIdentity_stateDerivative u T h₀ h₁ W forward Kplus Kminus
    bplus bminus C Q Ψ hContinuous hReadout hZero c]
  exact hOnto

end JainFirst.Unconditional.RelativeIdentityRegularity
