module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual full-state sections for moving graph strips

The exact finite geometric coefficients realize the native section
on the real weighted strip completion. The background carries the
centrally selected physical features and their two bounded derivatives.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "L" Z => V2.decoratedLabels G Z
local notation "σ" => sphereProductForm D

/-- Full native realizability of the actual spatial chart at the
given true finite-feature background and the selected weight. -/
@[expose] def RoundGraphSpatialSectionOn
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    {input output : HamiltonianChord (I := Iₛ) (M := P) A (L X) (L Y)}
    (v : Floer.Strip (I := Iₛ) (M := P) A (L₀ := L X) (L₁ := L Y) input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v)))
    (δ : ℝ) (background : Point →ᵇ Jets) : Prop :=
  let v₀ := HeightGraphStripMap.ofStrip G X Y (P₀ := A) v
  let planes := roundGraphSpatialPlanes G φ v₀ T
  let g := roundGraphSpatialPrincipal G φ v₀ A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ v₀ A.complexStructure
  ∃ S : SpatialStripTube Iₛ (M := P) δ planes,
    ∃ U : Set Jets, ∃ hU : IsOpen U,
    ∃ hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius),
    ∃ hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius),
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = roundGraphSpatialCompactTube G φ v₀ T ∧
      S.map 0 = v.map ∧
      (∀ (b : StripW1p δ planes 4) (t : ChordInterval),
        S.map b (chordStart, t) = v.map (chordStart, t) ∧
        S.map b (chordFinish, t) = v.map (chordFinish, t)) ∧
      let c : StripSectionChart (I := Iₛ) (M := P) A input output 4 δ :=
        S.spatialSectionChart background U hU g f hG hF A input output
      c.SectionRealized A input output (B X) (B Y) ∧
      HasFDerivAt c.sectionMap (S.spatialLinearization background U hU g f hG hF) 0

/-- Realize the complete geometric section at the actual solution. The
bounded background records the genuine first derivatives of the central
feature map, and the residual identity is verified on the full core. -/
theorem exists_roundGraph_spatialSectionChart_of_jetBackground
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    {input output : HamiltonianChord (I := Iₛ) (M := P) A (L X) (L Y)}
    (v : Floer.Strip (I := Iₛ) (M := P) A (L₀ := L X) (L₁ := L Y) input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v)))
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w =
      roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y v) T w)
    (hCompact : closure (range background) ⊆
      Prod.fst ⁻¹' range (roundGraphSpatialFeatures G φ (HeightGraphStripMap.ofStrip G X Y v) T)) :
    RoundGraphSpatialSectionOn G φ A v T δ background := by
  let u := HeightGraphStripMap.ofStrip G X Y (P₀ := A) v
  let Gp := roundGraphSpatialPrincipal G φ u A.complexStructure
  let Fp := roundGraphSpatialZerothResidual G φ u A.complexStructure
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  obtain ⟨S, hRad, hTube, hmap, hEnd, hPlanes, hNorm⟩ :=
    exists_roundGraph_spatialStripTube G φ u T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_roundGraphSpatialPrincipal G φ u A.complexStructure).mono hDomain
  have hF := (contDiffOn_roundGraphSpatialZerothResidual G φ u A.complexStructure).mono hDomain
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (roundGraphSpatialFeatureMap G φ u T w, x) ∈ roundGraphSpatialCoefficientDomain G φ u :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Gp (background w, x) = S.pairPrincipalInFrame A w x := by
    intro w hw x hx
    have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hw
    rw [hJet w hw']
    exact roundGraphSpatialPrincipal_eq_pair G φ u T S hTube A w hw' x hx (hC w x hx)
  have hPF : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      Fp (background w, x) = S.pairZerothResidualInFrame A w x := by
    intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight w hw x hx (hC w x hx)
  refine ⟨S, U, hU, hG, hF, hB, hTube, hmap, hEnd, ?_, ?_⟩
  · apply S.spatialSectionChart_realized_of_pairCoefficients A v hmap background U hU
      Gp Fp hG hF hB hPG hPF (B X) (B Y)
      (graphBranes_support G φ (V2.decoration X)) (graphBranes_support G φ (V2.decoration Y)) hδ
    · intro b hb s a
      simpa using hPlanes b (S.core_subset_region hb) false s a
    · intro b hb s a
      exact hPlanes b (S.core_subset_region hb) true s a
    · exact hNorm
  · exact S.spatialSection_hasFDerivAt_zero background U hU Gp Fp hG hF hB

end JainFirst.Floer.V4
