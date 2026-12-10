module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction

/-!
# Constructed identity-face regularity on the selected certified chart

The actual joint section is constructed by the accepted nonlinear-section
analysis and its identity derivative is identified with the original regular
cylindrical operator. The record retains the single function, all physical
readouts, finite-coefficient provenance and joint derivative.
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
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {form : SmoothTwoForm Model Target} {A : StripData form}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame incl u.map}
  (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
  {δ : ℝ}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := Fibre) 4

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {O K : Set Target}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)
  (c₀ : HilbertParameters × HilbertParameters)

local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

/-- One constructed completed homotopy section on the deterministic
restriction of the original certified cylindrical chart. Every derivative
and native readout concerns this literal sectionMap. -/
structure RegularIdentityMovingSection where
  sectionMap : State × Parameter → Range
  smooth : ContDiffOn ℝ ∞ sectionMap
    (Q.restrictedTube.region ×ˢ (univ : Set Parameter))
  physical : ∀ b ∈ Q.restrictedTube.core, ∀ p ∈ movingNeckNeighborhood 0,
    (sectionMap (b,p) : Point → Fibre) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (relativeMovingTube W forward Q.restrictedTube 0 p.1).frame b z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p.1 p.2)
          ((relativeMovingTube W forward Q.restrictedTube 0 p.1).map b) z)
  zero : sectionMap (0,(0,c₀)) = 0
  state_derivative : ∀ c : HilbertParameters × HilbertParameters,
    fderiv ℝ (fun b : State ↦ sectionMap (b,(0,c))) 0 = C.linearization
  state_surjective : ∀ c : HilbertParameters × HilbertParameters,
    Surjective (fderiv ℝ (fun b : State ↦ sectionMap (b,(0,c))) 0)
  joint_derivative : ∃ B : Parameter →L[ℝ] Range,
    HasFDerivAt sectionMap (C.linearization.coprod B) ((0 : State),(0,c₀))
  coefficients : ∃
    (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
    (F : Parameter × (Jet × Fibre) → Fibre)
    (hG : ContDiffOn ℝ ∞ G
      (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)))
    (hF : ContDiffOn ℝ ∞ F
      (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius))),
    sectionMap = Q.restrictedTube.spatialRelativeSection Q.background Q.backgroundDomain
      Q.backgroundDomain_open (0,c₀) G F hG hF (|(0 : ℝ)| + 3)

/-- Construct a regular actual moving identity section from the same
original cylindrical certificate. No target regularity is assumed. -/
theorem exists_regularIdentityMovingSection
    (hω : form.IsNondegenerate)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hOnto : Surjective C.linearization) :
    Nonempty (RegularIdentityMovingSection u T h₀ h₁ C Q W forward
      Kplus Kminus bplus bminus c₀) := by
  obtain ⟨Ψ,hSmooth,hPhysical,hΨzero,⟨L,B,hSlice,hJoint⟩,hCoefficients⟩ :=
    exists_identityMovingSection Kplus Kminus bplus bminus u.toContinuation
      W forward C Q hω c₀
  have hDerivative (c : HilbertParameters × HilbertParameters) :
      fderiv ℝ (fun b : State ↦ Ψ (b,(0,c))) 0 = C.linearization :=
    certifiedMovingIdentity_stateDerivative u T h₀ h₁ W forward Kplus Kminus
      bplus bminus C Q Ψ hSmooth.continuousOn hPhysical hZero c
  have hL : L = C.linearization := hSlice.fderiv.symm.trans (hDerivative c₀)
  refine ⟨{
    sectionMap := Ψ
    smooth := hSmooth
    physical := hPhysical
    zero := hΨzero
    state_derivative := hDerivative
    state_surjective := ?_
    joint_derivative := ⟨B,?_⟩
    coefficients := hCoefficients
  }⟩
  · intro c
    rw [hDerivative c]
    exact hOnto
  · simpa only [hL] using hJoint

/-- The same certified tube admits an actual regular identity section for
every original comparison pair and either moving direction. The finite
reference is chosen from this C and is retained by the section record. -/
def ConstructedIdentityFaceRegularity : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (W : NativeCylindricalTestWindow hR)
    (forward : Bool) (O K : Set Target)
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters)
    (c₀ : HilbertParameters × HilbertParameters),
    ∃ Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)),
      Nonempty (RegularIdentityMovingSection u T h₀ h₁ C Q W forward
        Kplus Kminus bplus bminus c₀)

/-- All of the joint-section data is produced from the fixed ordinary
certificate; the conclusion contains no geometric producer hypothesis. -/
theorem constructedIdentityFaceRegularity_of_surjective
    (hω : form.IsNondegenerate)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hOnto : Surjective C.linearization) :
    ConstructedIdentityFaceRegularity u T h₀ h₁ C := by
  intro R hR W forward O K Kplus Kminus bplus bminus c₀
  obtain ⟨Q⟩ := exists_certifiedIdentityReference C
  exact ⟨Q,exists_regularIdentityMovingSection u T h₀ h₁ C Q W forward
    Kplus Kminus bplus bminus c₀ hω hZero hOnto⟩

end JainFirst.Unconditional.RelativeIdentityRegularity
