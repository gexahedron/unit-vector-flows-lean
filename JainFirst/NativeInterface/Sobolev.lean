module

public import JainFirst.NativeInterface.Data
public import JainFirst.Native.FredholmWeightedOperators
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Frozen weighted Sobolev norms

The strip end model is exactly the existing raw exponentially weighted jet completion.
On a polygon, a cylindrical frame and volume density are part of the norm data. This
avoids silently using the Euclidean disc metric at punctures. In a bundle frame the
boundary planes vary with the point: they must be the images of the actual `u*TL`.
The completion is the closed linear span of actual weighted smooth boundary jets in
`Lp`. No Banach manifold, trace identification or Fredholm theorem is postulated here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal ContDiff

namespace JainFirst.NativeInterface

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The fixed-plane strip completion already constructed in the native library.
Use `δ` on a positive end and `-δ` on a negative end; it is not a two-ended `exp(δ|s|)`
norm on its own. The core is `exp(δ s) (ξ, ξ_s, ξ_t)`. -/
abbrev EndW1p (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Floer.V5.Native.weightedStrip δ F₀ F₁ p

/-- The exact inherited `Lp` norm on the raw weighted end jets (product maximum norm). -/
def endNorm (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : EndW1p δ F₀ F₁ p) : ℝ := ‖x‖

/-- Finite Sobolev exponent required for the nonlinear two-dimensional map spaces. -/
def AdmissibleExponent (p : ℝ≥0∞) : Prop := 2 < p ∧ p < (∞ : ℝ≥0∞)

/-- Small positive weight relative to the least absolute end eigenvalue. The spectral
gap must be established for the actual chord asymptotic operators. -/
def AdmissibleWeight (δ gap : ℝ) : Prop := 0 < δ ∧ δ < gap

/-- Coordinate data for a cylindrical metric and a growing end weight. -/
structure SobolevData where
  /-- First source frame vector, cylindrical on the ends. -/
  first : ℂ → ℂ
  /-- Second source frame vector, cylindrical on the ends. -/
  second : ℂ → ℂ
  /-- Volume density relative to Euclidean area. -/
  density : ℂ → ℝ≥0∞
  /-- Positive scalar weight multiplying all raw jet components. -/
  weight : ℂ → ℝ

/-- The source measure in the frozen norm. -/
def SobolevData.measure (S : SobolevData) : Measure ℂ :=
  ((volume : Measure ℂ).withDensity S.density).restrict Floer.openDisc

/-- Smooth positive norm data and a genuine source frame on the punctured closed disc. -/
def SobolevData.Valid (S : SobolevData) {n : ℕ} (d : Domain n) : Prop :=
  ContDiffOn ℝ ∞ S.first d.surface ∧ ContDiffOn ℝ ∞ S.second d.surface ∧
    ContDiffOn ℝ ∞ S.weight d.surface ∧
    ContDiffOn ℝ ∞ (fun z ↦ (S.density z).toReal) d.surface ∧
    Measurable S.density ∧
    ∀ z ∈ d.surface, 0 < S.weight z ∧ 0 < S.density z ∧ S.density z < (∞ : ℝ≥0∞) ∧
      Function.Bijective (fun v : ℝ × ℝ ↦ v.1 • S.first z + v.2 • S.second z)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}

/-- Literal cylindrical normalization, including the Jacobian and both end signs.
This predicate is imposed together with smooth positive norm data on the compact core. -/
def CylindricalOnEnds (D : Perturbation (form := form) d) (S : SobolevData)
    (δ : ℝ) : Prop :=
  ∀ i z, z ∈ interior (Floer.endHalfStrip (decide (i = 0))) →
    let e := (D.endChart i).toFun
    S.first (e z) = fderiv ℝ e z (1, 0) ∧
    S.second (e z) = fderiv ℝ e z (0, 1) ∧
    S.density (e z) * ENNReal.ofReal (‖fderiv ℝ e z (1, 0)‖ ^ 2) = 1 ∧
    S.weight (e z) = Real.exp (δ * |z.1|)

/-- The weighted raw first jet in a source frame. Derivatives are taken within the
punctured closed surface, so no arbitrary extension across the boundary enters. -/
def weightedJet (S : SobolevData) (d : Domain n) (ξ : ℂ → V) (z : ℂ) : V × V × V :=
  S.weight z • (ξ z, fderivWithin ℝ ξ d.surface z (S.first z),
    fderivWithin ℝ ξ d.surface z (S.second z))

/-- Actual smooth jets with compact support off the punctures and curved boundary trace.
`F i z` is the boundary plane in the chosen target bundle frame at that point. -/
def polygonCore (S : SobolevData) (d : Domain n)
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) :
    Set (Lp (V × V × V) p S.measure) :=
  {x | ∃ ξ : ℂ → V, ContDiffOn ℝ ∞ ξ d.surface ∧
    (∃ C : Set ℂ, IsCompact C ∧ C ⊆ d.surface ∧ tsupport ξ ⊆ C) ∧
    (∀ i z, z ∈ d.side i → ξ z ∈ F i z) ∧
    x =ᵐ[S.measure] weightedJet S d ξ}

/-- Weighted polygon completion in the literal cylindrical raw-jet norm. -/
def PolygonW1p (S : SobolevData) (d : Domain n)
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (V × V × V) p S.measure) :=
  (Submodule.span ℝ (polygonCore S d F p)).topologicalClosure

/-- The equation target is represented in weighted coordinates by the ordinary `Lp`
space; multiplication by `S.weight` is part of geometric operator realization. -/
abbrev PolygonLp (S : SobolevData) (p : ℝ≥0∞) := Lp V p S.measure

/-- The polygon norm is exactly the ambient `Lp` norm of the raw weighted jet. -/
def polygonNorm (S : SobolevData) (d : Domain n)
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : PolygonW1p S d F p) : ℝ := ‖x‖

/-- Closed-span completion supplies completeness without any analytic premise. -/
instance [CompleteSpace V] (S : SobolevData) (d : Domain n)
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (PolygonW1p S d F p) := Submodule.topologicalClosure.completeSpace _

/-- The frozen polygon norm does not replace the raw weighted jet by its value part. -/
theorem polygonNorm_eq (S : SobolevData) (d : Domain n)
    (F : Fin (n + 1) → ℂ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : PolygonW1p S d F p) : polygonNorm S d F p x = ‖x.val‖ := rfl

end JainFirst.NativeInterface
