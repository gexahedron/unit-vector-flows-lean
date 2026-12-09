module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Gate 4, M1: strip-level convergence to a broken pair and the closeness input of coverage

The strip model M1 of Gate 4 glues two rigid strips `v : input → middle` (upper level, at
`s → +∞`) and `u : middle → output` (lower level, at `s → -∞`) of one pair `A`. This file fixes,
as literal Lean predicates, the two strip-level notions used to split coverage between Gate 4
and the owner of the a priori estimate ("gate2-close"):

* `StripBrokenConverges A w u v` — Floer convergence of strips `w m : input → output` to the
  broken pair: shifts `σ m → ∞` about centres `c m`, uniform convergence on compact subsets of
  the closed strip of `w m (· + (c m - σ m))` to `u` and of `w m (· + (c m + σ m))` to `v`, and
  convergence of energies to `E u + E v`. (Elliptic regularity and the end estimates upgrade
  this to `C^∞_loc`; this weakest form is what the analysis consumes.)
* `SliceCloseness A C sec ℓ u v` — the closeness input of coverage, for a family of spliced
  tubes `C R` (planes `planes R`), their actual offset sections `sec R` and geometric slice
  functionals `ℓ R`: every sequence `StripBrokenConverges` to `(v, u)` is eventually, after a
  translation, the tube map of a zero of `sec R` **in the slice `ℓ R = 0` with small continuous
  values**, with `R` arbitrarily large.

(An unsliced variant asking for small *weighted* norm was withdrawn: the weight `exp (δ |s|)`
centred at the neck amplifies an error near a component at `s ≈ ±R` by about `exp (δ R)`, which
qualitative broken convergence does not control.) These are definitions only; `SliceCloseness`
is the named hypothesis that gate2-close proves for the actual splice family
(`research/agents/gate4/INTERFACE.md`, section v5).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- **Floer convergence to a broken pair (strip level).** Strips `w m : input → output` converge
to the broken pair `(v, u)`, `v : input → middle` (positive end), `u : middle → output`
(negative end), if for shifts `σ m → ∞` about centres `c m` the two translates
`w m (· + (c m - σ m, 0))` and `w m (· + (c m + σ m, 0))` converge uniformly on every compact
subset of the closed strip to `u` and `v`, and the energies converge to `E u + E v`. -/
def StripBrokenConverges (w : ℕ → Strip A input output) (u : Strip A middle output)
    (v : Strip A input middle) : Prop :=
  ∃ c σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
    (∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun m z ↦ stripMap (w m).map (z + (c m - σ m, 0)))
        (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun m z ↦ stripMap (w m).map (z + (c m + σ m, 0)))
        (stripMap v.map) atTop K) ∧
    Tendsto (fun m ↦ (w m).energy) atTop (𝓝 (u.energy + v.energy))

/-- **The sliced closeness input of coverage** (owned by gate2-close). For spliced tubes `C R`
with planes `planes R`, sections `sec R` and geometric slice functionals `ℓ R` (one condition near
each rigid component): every sequence of strips converging to the broken pair `(v, u)` is, for
every `ε > 0` and every `R₁`, eventually a translate of the tube map `(C R).map b` of a zero `b` of
`sec R` in the coordinate region, **in the slice** `ℓ R b = 0`, whose continuous values have sup
norm at most `ε` (physical closeness), for some `R > R₁`. No weighted-norm smallness is
demanded: with a right inverse whose range is the slice, smallness of the values forces the
Newton zero (`Polygon.Close.exists_spatialOffsetSection_zero_unique_of_value_le`). -/
def SliceCloseness {δ : ℝ} {planes : ℝ → Bool → ℝ → Submodule ℝ E}
    (C : ∀ R : ℝ, SpatialStripTube I (M := M) δ (planes R))
    (sec : ∀ R : ℝ, StripW1p δ (planes R) 4 → StripLp (E := E) 4)
    (ℓ : ∀ R : ℝ, StripW1p δ (planes R) 4 →L[ℝ] (Fin 2 → ℝ))
    (u : Strip A middle output) (v : Strip A input middle) : Prop :=
  ∀ w : ℕ → Strip A input output, StripBrokenConverges A w u v →
    ∀ ε > (0 : ℝ), ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₁ < R ∧ ∃ a : ℝ,
      ∃ b : StripW1p δ (planes R) 4, b ∈ (C R).region ∧ ℓ R b = 0 ∧
        ‖(C R).fullBoundedValue b‖ ≤ ε ∧ sec R b = 0 ∧
        ∀ z ∈ closedStrip, stripMap ((C R).map b) z = stripMap (w m).map (z + (a, 0))

end JainFirst.Unconditional.Gluing
