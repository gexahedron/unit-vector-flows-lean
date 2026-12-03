module

public import JainFirst.Pairwise.MixedStageSpatialCoefficientIdentification
public import JainFirst.Pairwise.MixedStageSpatialFeatureTail
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# The actual completed nonlinear section of a proper-stage mixed strip

Every full state uses the original compact map as its centre, and the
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
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane stage
local notation "σ" => sphereProductForm D
local notation "A" => mixedStageRoundData axes
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- Full native realizability of the actual spatial chart at the
given true finite-feature background and the selected weight. -/
@[expose] def MixedStageSpatialSectionOn
    (δ : ℝ) (background : Point →ᵇ Jets) : Prop :=
  let planes := mixedStageSpatialPlanes G φ axes u T
  let g := mixedStageSpatialPrincipal G φ axes u (A).complexStructure
  let f := mixedStageSpatialZerothResidual G φ axes u (A).complexStructure
  ∃ S : SpatialStripTube Iₛ (M := P) δ planes,
    ∃ U : Set Jets, ∃ hU : IsOpen U,
    ∃ hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius),
    ∃ hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius),
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = mixedStageSpatialCompactTube G φ axes u T ∧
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
theorem exists_mixedStage_spatialSectionChart_of_jetBackground
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w =
      mixedStageSpatialJetAt G axes u T w)
    (hCompact : closure (range background) ⊆
      Prod.fst ⁻¹' range (mixedStageSpatialFeatures G axes u T)) :
    MixedStageSpatialSectionOn G φ axes u T δ background := by
  have hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes) := rfl
  let Gp := mixedStageSpatialPrincipal G φ axes u (A).complexStructure
  let Fp := mixedStageSpatialZerothResidual G φ axes u (A).complexStructure
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_mixedStageSpatialCoefficientDomain G φ axes u T
  obtain ⟨S, hRad, hTube, hmap, hEnd, hPlanes, hNorm⟩ :=
    exists_mixedStage_spatialStripTube G φ axes u T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageSpatialCoefficientDomain G φ axes u :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_mixedStageSpatialPrincipal G φ axes u (A).complexStructure).mono hDomain
  have hF := (contDiffOn_mixedStageSpatialZerothResidual G φ axes u (A).complexStructure).mono hDomain
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (mixedStageSpatialFeatureMap G axes u T w, x) ∈ mixedStageSpatialCoefficientDomain G φ axes u :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Gp (background w, x) = S.pairPrincipalInFrame A w x := by
    intro w hw x hx
    have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hw
    rw [hJet w hw']
    exact mixedStageSpatialPrincipal_eq_pair G φ axes u T S hTube A w hw' x hx (hC w x hx)
  have hPF : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Fp (background w, x) = S.pairZerothResidualInFrame A w x := by
    intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact mixedStageSpatialZerothResidual_eq_pair G φ axes u T S hTube A hHeight w hw x hx (hC w x hx)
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


/-- The selected height datum's genuine strip and actual transverse ends
produce the completed nonlinear section and its actual derivative. The
constructed transport, exact background and literal centre are retained. -/
theorem exists_mixedStage_fullSection
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : StripProductTransport (chordFlowStraightenedMap hω u),
      (∀ d, SphereStripCertifiedTails
        (stripSphereCoordinate (chordFlowStraightenedMap hω u) d) (T.coords d).matrix) ∧
      ∃ b : Point →ᵇ Jets,
        (∀ w ∈ closedStrip, b w = mixedStageSpatialJetAt G axes u T w) ∧
        MixedStageSpatialSectionOn G φ axes u T δ b := by
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified _
    (chordFlowStraightenedMap_smooth hω u)
  obtain ⟨b, _, hCompact, hJet⟩ := exists_mixedStageSpatialJetBackground_of_strip
    G axes u T φ hnd hCert (subset_univ _)
  exact ⟨T, hCert, b, hJet,
    exists_mixedStage_spatialSectionChart_of_jetBackground G φ axes u T δ hδ b hJet hCompact⟩

/-- One actual finite transverse height selection works on all literal
intermediate stages and all actual finite-energy centre strips. -/
theorem exists_mixedStage_allFullSections :
    ∃ a : D → Vec3, let Q := mixedStageRoundData a
      ∀ (stage : Finset E) (i o : mixedStageChord G Q stage) (u : Strip Q i o)
        (δ : ℝ), 0 < δ →
        ∃ T : StripProductTransport (chordFlowStraightenedMap hω u),
          ∃ b : Point →ᵇ Jets, MixedStageSpatialSectionOn G φ a u T δ b := by
  obtain ⟨a, hnd, _⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData D)
  refine ⟨a, fun stage _ _ u δ hδ ↦ ?_⟩
  obtain ⟨T, _, b, _, hSection⟩ := exists_mixedStage_fullSection G φ a u (hnd stage) δ hδ
  exact ⟨T, b, hSection⟩

end JainFirst.Pairwise
