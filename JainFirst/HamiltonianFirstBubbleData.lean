module

public import JainFirst.HamiltonianBoundaryBubbleWitness
public import JainFirst.StripBubble2Separation

/-!
# Physical data of a first bubble at a native boundary concentration

This output carrier records an actual holomorphic component and the original
native maps, their literal affine scales, all physical jets, and their source
energy limits. Existence is proved separately by actual Hofer extraction.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : Set M} {J : SmoothAlmostComplexStructure I M}

/-- A first component is an actual sphere or an actual labelled disc. -/
abbrev PhysicalFirstBubbleComponent (L : Set M) (J : SmoothAlmostComplexStructure I M) :=
  Floer.HolomorphicSphere J ⊕ Floer.HolomorphicDisc I L J

namespace PhysicalFirstBubbleComponent

/-- The source on which the rescaled maps are tested. -/
@[expose] def locus : PhysicalFirstBubbleComponent L J → Set ℂ
  | .inl _ => univ
  | .inr _ => boundaryHalfPlane

/-- The affine sphere map or the actual Cayley readout of the disc. -/
@[expose] def read : PhysicalFirstBubbleComponent L J → ℂ → M
  | .inl s => fun z ↦ s.val (z : OnePoint ℂ)
  | .inr d => fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))

/-- Its actual symplectic area. -/
@[expose] def area (q : PhysicalFirstBubbleComponent L J) (form : SmoothTwoForm I M) : ℝ :=
  match q with
  | .inl s => s.area form
  | .inr d => d.val.area form

/-- Actual nonconstancy, before any index exclusion. -/
@[expose] def Nonconstant : PhysicalFirstBubbleComponent L J → Prop
  | .inl s => ∃ x y, s.val x ≠ s.val y
  | .inr d => d.val.Nonconstant

/-- Literal affine rescaling in the original strip, with the upper-edge sign. -/
@[expose] def chart (q : PhysicalFirstBubbleComponent L J) (upper : Bool)
    (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  match q with
  | .inl _ => c + ε • z
  | .inr _ => if upper then c - ε • z else c + ε • z

end PhysicalFirstBubbleComponent

open Floer

/-- All retained geometric data of one actual boundary-concentration bubble.
The source sequence, area density and affine charts are the original physical ones. -/
structure PhysicalFirstBubbleWitness {P : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output)
    (e : M → W) (upper : Bool) (z₀ : ℂ) (A : ℝ) where
  /-- The actual component for the structure frozen at the original boundary point. -/
  component : PhysicalFirstBubbleComponent (if upper then L₁ else L₀)
    (P.complexStructure.freezeSmooth (if upper then 1 else 0))
  /-- The chosen original source subsequence. -/
  sub : ℕ → ℕ
  strictMono : StrictMono sub
  /-- Centers and positive physical scales on that very subsequence. -/
  center : ℕ → ℂ
  scale : ℕ → ℝ
  scale_pos : ∀ n, 0 < scale n
  scale_tendsto_zero : Tendsto scale atTop (𝓝 0)
  center_tendsto : Tendsto center atTop (𝓝 z₀)
  /-- Disc centers lie on the selected physical boundary line. -/
  boundary_center : ∀ d, component = .inr d → ∀ n,
    (center n).im = if upper then 1 else 0
  /-- Every compact smooth source window lies in the actual original strip eventually. -/
  source_inclusion : ∀ K, IsCompact K → K ⊆ component.locus →
    ∀ᶠ n in atTop, MapsTo (component.chart upper (center n) (scale n)) K complexStrip
  /-- The physical limiting plane or half-plane, identified with the component. -/
  limit : ℂ → M
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ limit component.locus
  relation : EqOn component.read limit component.locus
  nonconstant : component.Nonconstant
  area_integrable : IntegrableOn
    (boundaryAreaDensity form limit component.locus) component.locus
  area_eq : component.area form =
    ∫ z in component.locus, boundaryAreaDensity form limit component.locus z
  area_le : component.area form ≤ A
  /-- Every physical embedded within jet converges on the same sequence. -/
  embedded_jets : ∀ k : ℕ, TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k
      (e ∘ (u (sub n)).complexMap ∘ component.chart upper (center n) (scale n)) component.locus)
    (iteratedFDerivWithin ℝ k (e ∘ limit) component.locus) atTop component.locus
  /-- Every physical canonical-chart jet is retained as well. -/
  chart_jets : ∀ p k, TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k
      (extChartAt I p ∘ (u (sub n)).complexMap ∘ component.chart upper (center n) (scale n))
      component.locus)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ limit) component.locus) atTop
    (component.locus ∩ limit ⁻¹' (extChartAt I p).source)
  /-- Compact-source energy convergence uses the original native density. -/
  compact_mass : ∀ K, IsCompact K → K ⊆ component.locus →
    Tendsto (fun n ↦ ∫ z in component.chart upper (center n) (scale n) '' K,
      (u (sub n)).complexDensity z) atTop
      (𝓝 (∫ z in K, boundaryAreaDensity form limit component.locus z))
  /-- The diagonal footprint shrinks in the original source. -/
  shrinking : Tendsto (fun n ↦ |scale n| * ((n : ℝ) + 1)) atTop (𝓝 0)
  /-- That footprint carries the full actual component area. -/
  full_mass : Tendsto (fun n ↦ ∫ z in component.chart upper (center n) (scale n) ''
      (component.locus ∩ closedBall 0 ((n : ℝ) + 1)), (u (sub n)).complexDensity z)
    atTop (𝓝 (component.area form))

variable {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {u : ℕ → Strip P input output} {e : M → W} {upper : Bool} {z₀ : ℂ} {A : ℝ}

/-- Composing a previously selected source subsequence retains every physical
readout literally; it makes no further geometric selection. -/
def PhysicalFirstBubbleWitness.precompose {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (w : PhysicalFirstBubbleWitness (u ∘ τ) e upper z₀ A) :
    PhysicalFirstBubbleWitness u e upper z₀ A where
  component := w.component
  sub := τ ∘ w.sub
  strictMono := hτ.comp w.strictMono
  center := w.center
  scale := w.scale
  scale_pos := w.scale_pos
  scale_tendsto_zero := w.scale_tendsto_zero
  center_tendsto := w.center_tendsto
  boundary_center := w.boundary_center
  source_inclusion := w.source_inclusion
  limit := w.limit
  smooth := w.smooth
  relation := w.relation
  nonconstant := w.nonconstant
  area_integrable := w.area_integrable
  area_eq := w.area_eq
  area_le := w.area_le
  embedded_jets := w.embedded_jets
  chart_jets := w.chart_jets
  compact_mass := w.compact_mass
  shrinking := w.shrinking
  full_mass := w.full_mass

end JainFirst.StripCompactness
