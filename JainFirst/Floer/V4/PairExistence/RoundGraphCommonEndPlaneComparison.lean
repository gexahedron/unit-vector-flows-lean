module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportComparison
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialProjectionEnd
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame

/-!
# Comparison of the actual limiting planes in a common chord chart

The endpoint unitary comparison transports both limiting boundary planes at
once. It is induced by the two actual tangent frames and a shared physical
chart, so no plane-identification or index-identification premise is needed.
-/

public noncomputable section

open Function Manifold Matrix TauCeti
open scoped ContDiff Manifold Matrix.Norms.Elementwise

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Square" => (ChordInterval × ChordInterval)

variable (u v : HeightGraphStripMap G X Y)
local notation "w₀" => heightGraphStripStraightenedMap G X Y φ u
local notation "w₁" => heightGraphStripStraightenedMap G X Y φ v

/-- The actual endpoint unitary transports the two inverse-chart limit planes
in the common geometric chart. -/
theorem roundGraphSpatialLimitPlaneIn_map_of_modelComparison {n : ℕ}
    (T : StripProductTransport w₀) (S : StripProductTransport w₁)
    (e f : Fibre ≃L[ℝ] H n)
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) P Fibre ∞)
    {q r : Square} (hp : w₀ q = w₁ r) (hq : w₀ q ∈ ψ.source) (hr : w₁ r ∈ ψ.source)
    (c : StripTransverseModel Fibre) (C : U n)
    (hC : ∀ x : Fibre, Matrix.UnitaryGroup.toLinearIsometryEquiv C (e x) =
      f (StripProductTransport.modelComparison T S q r x)) (b : Bool) :
    (roundGraphSpatialLimitPlaneIn G φ u T e ψ q hq c b).map
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv C).toLinearEquiv.restrictScalars ℝ).toLinearMap =
      roundGraphSpatialLimitPlaneIn G φ v S f ψ r hr c b := by
  unfold roundGraphSpatialLimitPlaneIn
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change Matrix.UnitaryGroup.toLinearIsometryEquiv C
      (e (((T.tangentFromModel q).trans (partialChartFrame ψ (w₀ q) hq)).symm x)) =
    f (((S.tangentFromModel r).trans (partialChartFrame ψ (w₁ r) hr)).symm x)
  rw [hC, StripProductTransport.modelComparison_chartInverse T S ψ hp hq hr]

/-- Compatible Euclidean coordinates yield one genuine unitary matrix which
identifies both actual limiting boundary planes in a common chord chart. -/
theorem exists_roundGraphSpatialLimitPlaneIn_unitaryComparison {n : ℕ}
    (T : StripProductTransport w₀) (S : StripProductTransport w₁)
    (e f : Fibre ≃L[ℝ] H n)
    (heJ : ∀ x, e (StripProductTransport.modelStructure (u := w₀) x) = Complex.I • e x)
    (hfJ : ∀ x, f (StripProductTransport.modelStructure (u := w₁) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w₀ x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = StripProductTransport.modelSymplecticForm w₁ x y)
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) P Fibre ∞)
    {q r : Square} (hp : w₀ q = w₁ r) (hq : w₀ q ∈ ψ.source) (hr : w₁ r ∈ ψ.source)
    (c : StripTransverseModel Fibre) :
    ∃ C : U n,
      (∀ x : Fibre, Matrix.UnitaryGroup.toLinearIsometryEquiv C (e x) =
        f (StripProductTransport.modelComparison T S q r x)) ∧
      ∀ b, (roundGraphSpatialLimitPlaneIn G φ u T e ψ q hq c b).map
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv C).toLinearEquiv.restrictScalars ℝ).toLinearMap =
        roundGraphSpatialLimitPlaneIn G φ v S f ψ r hr c b := by
  obtain ⟨C, hC⟩ := StripProductTransport.exists_unitary_modelComparison T S e f heJ hfJ heω hfω hp
  exact ⟨C, hC, roundGraphSpatialLimitPlaneIn_map_of_modelComparison G φ u v T S e f ψ hp hq hr c C hC⟩

end JainFirst.Floer.V4
