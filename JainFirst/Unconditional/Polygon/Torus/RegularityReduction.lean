module

public import JainFirst.Unconditional.Polygon.Spec.PairRegularity
public import JainFirst.Unconditional.Polygon.Torus.FrameReduction

/-!
# Torus strip regularity from holomorphic frames (gate2-torus)

`TorusStripRegularity G φ` (the input `hT` of `Orbit.selected_directCountPremises`) is reduced to a
purely geometric statement, `TorusFrameInput G φ X Y`: for every nonstationary strip of a torus
pair `pair₀ X Y` and every spatial chart datum centred at it (the data of `SpatialChartAt`), the
literal spatial linearization `S.spatialLinearization b U hU _ _ hG hF` has finitely many decaying
and angled holomorphic frames (`DecayingFrame`, `AngledFrame`, Torus/FrameReduction.lean) spanning
the fibre almost everywhere.

The chart is the one of `heightPair_spatialFredholmChart` (clause (b) of `HeightWeightFacts` at
`δ⋆`); its linearization is Fredholm, and Theorem A (`surjective_of_frames`) makes it onto.

Mathematically, the frames are: for a nonconstant dart factor `d` of the strip, the reads of
`ι_d ∂ₛu_d` and `ι_d J₀∂ₛu_d` (decaying at a rate in `(δ⋆, gap)`); for a constant dart factor, the
reads of `ι_d dφ_t e` and `ι_d dφ_t J₀e` (angled, with the transverse angle of the two equators).
`TorusFrameInput` is OPEN (gate2-torus STATE.md, packages G1–G8).
-/

public noncomputable section

open Function Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Label" => Option V2.Label
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "μStrip" => (MeasureTheory.volume.restrict Floer.openStrip :
  MeasureTheory.Measure Point)

/-- **The geometric frame input of a torus pair** (OPEN). For every nonstationary strip `u` of
`pair₀ X Y` and every spatial chart datum centred at `u` at the selected weight (exactly the data of
`SpatialChartAt`), the literal spatial linearization has countably many decaying and angled
holomorphic frames whose vectors span the fibre at almost every point. -/
@[expose] def TorusFrameInput (X Y : Label) : Prop :=
  ∀ (input output : HamiltonianChord (pair₀ X Y) (L X) (L Y))
    (u : Strip (pair₀ X Y) input output), u.Nonstationary →
  ∀ (T : StripProductTransport
      (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))),
    (∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
      (T.coords d).matrix) →
  ∀ (b : Point →ᵇ Jets),
    (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z) →
  ∀ (S : SpatialStripTube Iₛ (M := P) (selectedWeight G φ)
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (pair₀ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ
      (HeightGraphStripMap.ofStrip G X Y u) (pair₀ X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : Fibre) S.radius)),
    b ∈ boundedCompositionDomain U →
    S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T →
    S.map 0 = u.map →
    (S.spatialSectionChart b U hU _ _ hG hF (pair₀ X Y) input output).SectionRealized
      (pair₀ X Y) input output (B X) (B Y) →
    ∃ (ι κ : Type) (_ : Countable ι) (_ : Countable κ)
      (Fr : ι → DecayingFrame (S.spatialLinearization b U hU _ _ hG hF))
      (Ag : κ → AngledFrame (S.spatialLinearization b U hU _ _ hG hF)),
      ∀ᵐ z ∂μStrip, ∀ ℓ : Fibre →L[ℝ] ℝ,
        (∀ i, ℓ ((Fr i).σ z) = 0 ∧ ℓ ((Fr i).τ z) = 0) →
        (∀ j, ℓ ((Ag j).σ z) = 0 ∧ ℓ ((Ag j).τ z) = 0) → ℓ = 0

/-- **Height-pair regularity from the frame input**: the Fredholm chart of
`heightPair_spatialFredholmChart` is onto by Theorem A. -/
theorem heightStripRegularity_of_frameInput {X Y : Label} (h : TorusFrameInput G φ X Y) :
    HeightStripRegularity G φ X Y := by
  intro input output u hu
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, -⟩ :=
    heightPair_spatialFredholmChart G φ X Y input output u
  obtain ⟨ι, κ, _, _, Fr, Ag, hspan⟩ :=
    h input output u hu T hCert b hJet S U hU hG hF hBg hTube hMap hReal
  exact ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr,
    surjective_of_frames (selectedWeight_pos G φ).le hFr Fr Ag hspan⟩

/-- **`TorusStripRegularity` from the frame input on the four torus pairs.** Intermediate: the
frame input `TorusFrameInput` is OPEN. -/
theorem torusStripRegularity_of_frameInput
    (h : ∀ X Y : Label, V2.decoration X = .torus → V2.decoration Y = .torus →
      TorusFrameInput G φ X Y) :
    TorusStripRegularity G φ :=
  fun X Y hX hY ↦ heightStripRegularity_of_frameInput G φ (h X Y hX hY)

end JainFirst.Unconditional.Polygon.Torus
