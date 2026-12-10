module

public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients
import all JainFirst.Floer.ContinuationCore

/-!
# Constructing the actual joint section on the certified identity reference

One pair of finite coefficients is constructed from the prescribed reference,
and one completed relative section is then defined by the accepted spatial
section constructor.  Its joint smoothness, physical moving readback, zero,
and state-plus-parameter derivative are outputs of the main native analysis.

The original identity solution, ordered complete endpoint paths, comparison
members, and growing weight are retained.  No surjectivity, Fredholmness,
new regular datum, or independently selected tube is assumed.  The returned
coefficient provenance identifies the same completed section throughout.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeRelativeContinuationMoving.Readout
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option maxRecDepth 4096

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {form : SmoothTwoForm Model Target} {A : StripData form}
  {O K : Set Target}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)
  {lower upper : ChordInterval → Set Target}
  {input output : C(ChordInterval, Target)}
  (u : ContinuationStrip (ContinuationData.ofStripData A) lower upper input output)

/-- Read the same identity solution at the original zero-neck relative
parameter.  Its map, full endpoints, boundary conditions and energy are
unchanged; only the equal datum is rewritten. -/
def identitySolution_at_relativeParameter (c : HilbertParameters × HilbertParameters) :
    ContinuationStrip (translatedData Kplus Kminus bplus bminus 0 c)
      lower upper input output where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz := by
    simpa only [translatedData_zero] using u.equation z hz
  finiteEnergy := by
    simpa only [translatedData_zero] using u.finiteEnergy

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {Fr : CobordismFixedBoundaryAmbientFrame incl u.map}
  {T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map Fr.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)))

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := Fibre) 4

local instance : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) :=
  ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Feature) :=
  ContinuousLinearMap.finiteDimensional
local instance : ProperSpace Jet := FiniteDimensional.proper ℝ Jet

-- These are the existing submodule and product normed-space instances.
local instance : NormedSpace ℝ State :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)
local instance : NormedSpace ℝ (State × Parameter) := Prod.normedSpace

/-- Construct the actual relative joint section on the prescribed identity
reference.  Its last field retains the literal finite coefficients and the
spatial-section constructor, so the returned function is never replaced by
an unrelated smooth extension. -/
theorem exists_identityMovingSection
    (hω : form.IsNondegenerate) (c₀ : HilbertParameters × HilbertParameters) :
    ∃ Ψ : State × Parameter → Range,
      ContDiffOn ℝ ∞ Ψ (Q.restrictedTube.region ×ˢ (univ : Set Parameter)) ∧
      (∀ b ∈ Q.restrictedTube.core, ∀ p ∈ movingNeckNeighborhood 0,
        (Ψ (b, p) : Point → Fibre) =ᵐ[ν] fun z ↦
          Real.exp (δ * |z.1|) •
            (relativeMovingTube W forward Q.restrictedTube 0 p.1).frame b z
              (continuationNativeResidual
                (translatedData Kplus Kminus bplus bminus p.1 p.2)
                ((relativeMovingTube W forward Q.restrictedTube 0 p.1).map b) z)) ∧
      Ψ (0, (0, c₀)) = 0 ∧
      (∃ (L : State →L[ℝ] Range) (B : Parameter →L[ℝ] Range),
        HasFDerivAt (fun b : State ↦ Ψ (b, (0, c₀))) L 0 ∧
        HasFDerivAt Ψ (L.coprod B) ((0 : State), (0, c₀))) ∧
      (∃ (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
        (F : Parameter × (Jet × Fibre) → Fibre)
        (hG : ContDiffOn ℝ ∞ G
          (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)))
        (hF : ContDiffOn ℝ ∞ F
          (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius))),
        Ψ = Q.restrictedTube.spatialRelativeSection Q.background Q.backgroundDomain
          Q.backgroundDomain_open (0, c₀) G F hG hF (|(0 : ℝ)| + 3)) := by
  obtain ⟨G, F, hG, hF, hGnative, hFnative⟩ :=
    exists_identityMovingCoefficients W forward Kplus Kminus bplus bminus C Q hω
  let S := Q.restrictedTube
  let p₀ : Parameter := (0, c₀)
  let u' := identitySolution_at_relativeParameter Kplus Kminus bplus bminus u c₀
  have hMap : S.map 0 = u'.map := Q.restrictedTube_map_zero
  let Ψ : State × Parameter → Range :=
    S.spatialRelativeSection Q.background Q.backgroundDomain Q.backgroundDomain_open
      p₀ G F hG hF (|(0 : ℝ)| + 3)
  obtain ⟨hSmooth, hSlice, hReadout, _, _⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus S p₀ u' hMap
      Q.background Q.backgroundDomain Q.backgroundDomain_open G F hG hF
      Q.background_mem hGnative hFnative
  obtain ⟨hZero, B, hJoint, _⟩ :=
    moving_section_jointAtCenter W forward Kplus Kminus bplus bminus S p₀ u' hMap
      Q.background Q.backgroundDomain Q.backgroundDomain_open G F hG hF
      Q.background_mem hGnative hFnative
  refine ⟨Ψ, hSmooth, ?_, hZero, ⟨_, B, hSlice, hJoint⟩, G, F, hG, hF, rfl⟩
  intro b hb p hp
  exact (hReadout b hb p hp).2

end JainFirst.Unconditional.RelativeIdentityRegularity
