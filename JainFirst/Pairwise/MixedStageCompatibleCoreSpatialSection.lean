module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# The actual completed nonlinear section of a proper-stage mixed strip

Every full state uses the original compact map as its centre even for nonround structures, and the
weighted residual of the actual mixed datum on the smooth dense core.
The true finite geometric coefficients identify its native derivative
on the exact Sobolev completion, for arbitrary actual centre strips.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G A stage} (u : Strip A i o)

local notation "C" => MixedStageCompatibleCoreMap.ofStrip G u

variable (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane stage
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- Full native realizability of the actual spatial chart at the
given true finite-feature background and the selected weight. -/
@[expose] def MixedStageCompatibleCoreSpatialSectionOn
    (δ : ℝ) (background : Point →ᵇ Jets) : Prop :=
  let planes := mixedStageCompatibleCoreSpatialPlanes G φ axes C T
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes C (A).complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes C (A).complexStructure
  ∃ S : SpatialStripTube Iₛ (M := P) δ planes,
    ∃ U : Set Jets, ∃ hU : IsOpen U,
    ∃ hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius),
    ∃ hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius),
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes C T ∧
      S.map 0 = u.map ∧
      (∀ (b : StripW1p δ planes 4) (t : ChordInterval),
        S.map b (chordStart, t) = u.map (chordStart, t) ∧
        S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
      let c : StripSectionChart (I := Iₛ) (M := P) A i o 4 δ :=
        S.spatialSectionChart background U hU g f hG hF A i o
      c.SectionRealized A i o B₀ B₁ ∧
      HasFDerivAt c.sectionMap (S.spatialLinearization background U hU g f hG hF) 0

/-- Realize the complete geometric section at the actual solution. The
bounded background records the genuine first derivatives of the central
feature map, and the residual identity is verified on the full core. -/
theorem exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w =
      mixedStageCompatibleCoreSpatialJetAt G axes C T w)
    (hCompact : closure (range background) ⊆
      Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G axes C T)) :
    MixedStageCompatibleCoreSpatialSectionOn G φ axes u T δ background := by
  have hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes) :=
    mixedStageCompatibleCore_chordVectorField axes hH
  let Gp := mixedStageCompatibleCoreSpatialPrincipal G φ axes C (A).complexStructure
  let Fp := mixedStageCompatibleCoreSpatialZerothResidual G φ axes C (A).complexStructure
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes C T
  obtain ⟨S, hRad, hTube, hmap, hEnd, hPlanes, hNorm⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ axes C T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes C :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes C (A).complexStructure).mono hDomain
  have hF := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes C (A).complexStructure).mono hDomain
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (mixedStageCompatibleCoreSpatialFeatureMap G axes C T w, x) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes C :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Gp (background w, x) = S.pairPrincipalInFrame A w x := by
    intro w hw x hx
    have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hw
    rw [hJet w hw']
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes C T S hTube A w hw' x hx (hC w x hx)
  have hPF : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Fp (background w, x) = S.pairZerothResidualInFrame A w x := by
    intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes C T S hTube A hHeight w hw x hx (hC w x hx)
  refine ⟨S, U, hU, hG, hF, hB, hTube, hmap, hEnd, ?_, ?_⟩
  · apply S.spatialSectionChart_realized_of_pairCoefficients A u hmap background U hU
      Gp Fp hG hF hB hPG hPF B₀ B₁
      (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support stage) hδ
    · intro b hb s a
      simpa [mixedStageBoundaryBrane] using hPlanes b (S.core_subset_region hb) false s a
    · intro b hb s a
      simpa [mixedStageBoundaryBrane] using hPlanes b (S.core_subset_region hb) true s a
    · exact hNorm
  · exact S.spatialSection_hasFDerivAt_zero background U hU Gp Fp hG hF hB

end JainFirst.Pairwise
