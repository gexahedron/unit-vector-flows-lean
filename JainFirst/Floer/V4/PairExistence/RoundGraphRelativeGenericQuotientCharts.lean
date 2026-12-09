module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCenteredRegularity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeRealizedStripChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFredholm
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeGenericStrips
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Native quotient charts for the selected generic graph strips

The actual all-strip genericity witness is transferred to the centered
Fredholm section, then to its literal translation quotient. The weight
interval is chosen before the relative pair family and its parameter.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Label" => Option V2.Label
local notation "Λ" => HilbertParameters

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A retained actual regularity witness supplies a full realized native
quotient chart containing the given nonstationary strip. -/
theorem exists_roundGraphRelative_uniform_realizedStripChart_of_generic :
    ∃ ε > (0 : ℝ), ∀
      (collars : Label → Label → Set Mₛ)
      (family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y))
      (a : Λ), let pair := fun X Y ↦ (family X Y).data a
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Label)
        (input output : HamiltonianChord (pair X Y) (L X) (L Y))
        (u : Strip (pair X Y) input output) (hu : u.Nonstationary)
        (δ : ℝ), 0 < δ → δ < ε →
        RoundGraphRelativeStripRegular G φ (family X Y) a u δ →
        ∃ C : StripChart (pair X Y) input output 4 δ,
          C.Realized (pair X Y) input output (B X) (B Y) ∧
          NativeInterface.V2.stripPoint (pair X Y) input output ⟨u, hu⟩ ∈
            C.quotientChart.target := by
  obtain ⟨εF, hεF, hFred⟩ :=
    exists_roundGraphRelativePair_uniform_fredholm_spatialSectionCharts G φ
  obtain ⟨εQ, hεQ, hQuot⟩ :=
    exists_roundGraphRelativePair_uniform_realizedStripChart_of_centerRegular G φ
  refine ⟨min εF εQ, lt_min hεF hεQ, ?_⟩
  intro collars family a
  dsimp only
  intro hRound X Y input output u hu δ hδ hδε r
  let pair (X Y : Label) := (family X Y).data a
  have hH (X Y : Label) : (pair X Y).hamiltonian =
      (roundGraphHeightPairData G φ X Y).hamiltonian := (family X Y).sameHamiltonian a
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, _, hReal, hFD, hD⟩ :=
    hFred pair hH hRound X Y input output u δ hδ (hδε.trans_le (min_le_left _ _))
  let v := HeightGraphStripMap.ofStrip G X Y u
  let planes := roundGraphSpatialPlanes G φ v T
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈ planes side s ↔
        (B (if side then Y else X)).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x := by
    rcases hReal with ⟨_, _, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩
    intro side s x
    cases side
    · exact hLower 0 S.zero_mem_core s x
    · exact hUpper 0 S.zero_mem_core s x
  have hOnto := r.centered_derivative_onto G φ T S hδ.le hTube hMap hTrace b hJet U hU hG hF hBg
  have hSurj : Surjective (S.spatialLinearization b U hU
      (roundGraphSpatialPrincipal G φ v (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ v (pair X Y).complexStructure) hG hF) := by
    rw [← hFD.fderiv]
    exact hOnto
  obtain ⟨_, _, _, _, C, _, hC, hTarget⟩ := hQuot pair hH hRound X Y input output u hu
    T hCert δ hδ (hδε.trans_le (min_le_right _ _)) S hTube hMap b hJet U hU hG hF hBg
    hReal hD hSurj
  exact ⟨C, hC, hTarget⟩

/-- Select one actual relative pair family and common positive weight so
that every native nonstationary translation-quotient point has a realized
chart. The same selected data retain their spectral gaps and end decay. -/
theorem exists_roundGraphRelative_genericStripCharts {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ collars : Label → Label → Set Mₛ,
        (∀ X Y (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)),
          g.val chordStart ∈ interior (collars X Y)) ∧
        ∃ family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y),
          (∀ a : Λ, RoundGraphChordGraphNeighborhoods G (fun X Y ↦ (family X Y).data a)) ∧
          ∃ a : Λ, let pair := fun X Y ↦ (family X Y).data a
            RoundGraphChordGraphNeighborhoods G pair ∧
            (∃ gap : ∀ X Y : Label, HamiltonianChord (pair X Y) (L X) (L Y) → ℝ,
              (∀ X Y (g : HamiltonianChord (pair X Y) (L X) (L Y)),
                NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
                EndSpectralRealization (pair X Y) (B X) (B Y)
                  (chordFlow (pair X Y) 0) g (gap X Y g)) ∧
              ∀ X Y (input output : HamiltonianChord (pair X Y) (L X) (L Y)),
                ChordDecayAcceptance (pair X Y) input output δ
                  (min (gap X Y input) (gap X Y output))) ∧
            ∀ X Y (input output : HamiltonianChord (pair X Y) (L X) (L Y))
              (q : StripModuli input output),
              ∃ C : StripChart (pair X Y) input output 4 δ,
                C.Realized (pair X Y) input output (B X) (B Y) ∧
                q ∈ C.quotientChart.target := by
  obtain ⟨γ, hγ, hCharts⟩ :=
    exists_roundGraphRelative_uniform_realizedStripChart_of_generic G φ
  obtain ⟨δ, hδ, hSmall, collars, hInterior, family, hFamily, a, hRound, hEnds, hRegular⟩ :=
    exists_roundGraphRelative_genericStripData G φ (lt_min hε hγ)
  refine ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), collars, hInterior, family, hFamily,
    a, hRound, hEnds, ?_⟩
  intro X Y input output q
  refine Quotient.inductionOn q ?_
  rintro ⟨u, hu⟩
  obtain ⟨r⟩ := hRegular X Y input output u hu
  exact hCharts collars family a hRound X Y input output u hu δ hδ
    (hSmall.trans_le (min_le_right _ _)) r

end JainFirst.Floer.V4
