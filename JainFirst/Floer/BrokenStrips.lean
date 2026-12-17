module

public import JainFirst.Floer.StripClass
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Strip breaking without bubbles

A broken strip is an ordered list of nonstationary strips sharing their
intermediate chords. Convergence detects the levels by separated
translations and records the total energy and relative class.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {D : StripData form}

/-- A collection of Floer strip levels in increasing order of the length coordinate.
The empty list represents a stationary strip at its single chord. -/
structure BrokenStrip (input output : HamiltonianChord D L₀ L₁) where
  /-- The number of nonstationary levels. -/
  length : ℕ
  /-- The intermediate chords, also including the two external ends. -/
  chord : Fin (length + 1) → HamiltonianChord D L₀ L₁
  /-- The leftmost end is the output. -/
  output_eq : chord 0 = output
  /-- The rightmost end is the input. -/
  input_eq : chord (Fin.last length) = input
  /-- The successive strip components. -/
  level : ∀ i : Fin length, Strip D (chord i.succ) (chord i.castSucc)
  /-- All components are nonstationary. -/
  nonstationary : ∀ i, (level i).Nonstationary

variable {input output : HamiltonianChord D L₀ L₁}

/-- The sum of the energies of the levels of a broken strip. -/
def BrokenStrip.energy (b : BrokenStrip input output) : ℝ :=
  ∑ i, (b.level i).energy

/-- The sum of the relative classes of the levels of a broken strip. -/
def BrokenStrip.polygonClass (b : BrokenStrip input output) :
    ↥(PolygonClass (TopCat.of M) (stripLabels L₀ L₁)) :=
  ∑ i, (b.level i).polygonClass

/-- Smooth local convergence on every translated level, with energy and class conservation.
The shifts diverge in their prescribed order. This is the breaking relation in the
absence of positive-energy bubbles. -/
def StripConvergesWithoutBubbles (u : ℕ → Strip D input output)
    (b : BrokenStrip input output) : Prop :=
  ∃ shift : Fin b.length → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ shift j n - shift i n) atTop atTop) ∧
    (∀ i, let f := fun n (z : ℝ × ℝ) ↦ stripMap (u n).map (z.1 + shift i n, z.2)
      let g := stripMap (b.level i).map
      TendstoLocallyUniformlyOn f g atTop closedStrip ∧
      ∀ x (s : Set (ℝ × ℝ)), IsCompact s →
        s ⊆ closedStrip ∩ g ⁻¹' (extChartAt I x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ f n) closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) closedStrip) atTop s) ∧
    Tendsto (fun n ↦ (u n).energy) atTop (𝓝 b.energy) ∧
    (∀ᶠ n in atTop, (u n).polygonClass = b.polygonClass)

end JainFirst.Floer
