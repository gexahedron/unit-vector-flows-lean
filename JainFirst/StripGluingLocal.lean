module

public import JainFirst.Floer.BrokenStrips
public import JainFirst.StripGluingLocalInverse

/-!
# The local strip gluing statement and the recovery criterion

The geometric topology is specified by the project's existing
`Floer.StripConvergesWithoutBubbles`: separated translations, smooth convergence on compact
sets up to the boundary, energy convergence and eventual equality of integral relative classes.
We define sequential neighborhood traces on the unparametrized nonstationary stratum, and state
the local two-level gluing chart using those traces and a two-sided convergence criterion.
This is a precise open geometric statement, not an existence theorem for that chart or a claim
that a canonical stable compactification has already been constructed.

The abstract theorem proves local bijectivity from unique small slice solutions, reconstruction
of every solution in the chosen neighborhood, and separation of gluing parameters by the gauge.
The last two premises are geometric inverse-gluing inputs; Newton uniqueness alone does not
prove them. No choice of an arbitrary topology is used to declare the gluing problem solved.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {D : StripData form}
  {input output : HamiltonianChord D L₀ L₁}

/-- The explicit quotient by the existing strip translation relation. Unlike the older opaque
`StripModuli` definition, this alias exposes the quotient constructor to downstream modules. -/
abbrev StripGluingModuli (input output : HamiltonianChord D L₀ L₁) :=
  Quotient (stripTranslation input output)

/-- The translation class of a nonstationary strip. -/
@[expose] def stripGluingModuliPoint (u : {u : Strip D input output // u.Nonstationary}) :
    StripGluingModuli input output := Quotient.mk (stripTranslation input output) u

/-- The unbroken trace of a sequential neighborhood of a two-level building, for the precise
smooth, energy- and class-preserving Gromov convergence already defined in `BrokenStrips`.
Translation invariance is automatic because `U` is a set of translation classes. -/
@[expose] def IsTwoLevelGromovNeighborhood (b : BrokenStrip input output)
    (U : Set (StripGluingModuli input output)) : Prop :=
  b.length = 2 ∧
    ∀ u : ℕ → {u : Strip D input output // u.Nonstationary},
      StripConvergesWithoutBubbles (fun n ↦ (u n).val) b →
        ∀ᶠ n in atTop, stripGluingModuliPoint (u n) ∈ U

/-- Precise sequential local gluing assertion at a two-level building. `P` is the product of
local slices for the two component moduli; `p₀` represents the given building. The real factor
is neck length. The map is bijective onto a Gromov neighborhood trace, and convergence to the
building is equivalent to convergence of the component parameters and divergence of neck length.

This is an open proposition. Establishing the canonical compactification and its agreement
with these sequential traces is additional work, especially at disc-bubble configurations.
-/
@[expose] def IsSequentialTwoLevelGluingChart (b : BrokenStrip input output)
    {P : Type*} [TopologicalSpace P] (p₀ : P)
    (glue : P × ℝ → StripGluingModuli input output) : Prop :=
  ∃ (W : Set P) (R₀ : ℝ) (U : Set (StripGluingModuli input output)),
    W ∈ 𝓝 p₀ ∧ IsTwoLevelGromovNeighborhood b U ∧
      BijOn glue (W ×ˢ Ioi R₀) U ∧
      ∀ a : ℕ → P × ℝ, (∀ n, a n ∈ W ×ˢ Ioi R₀) →
        ((Tendsto (fun n ↦ (a n).1) atTop (𝓝 p₀) ∧
          Tendsto (fun n ↦ (a n).2) atTop atTop) ↔
          ∃ u : ℕ → {u : Strip D input output // u.Nonstationary},
            (∀ n, stripGluingModuliPoint (u n) = glue (a n)) ∧
              StripConvergesWithoutBubbles (fun n ↦ (u n).val) b)

end JainFirst.Floer
