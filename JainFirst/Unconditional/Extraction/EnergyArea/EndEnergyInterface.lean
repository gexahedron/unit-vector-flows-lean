module

public import JainFirst.Unconditional.Extraction.EnergyArea.Assembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integrated energy identity with end terms (statement of EA-2) and the class area (EA-3)

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, (8.12); McDuff–Salamon,
*J-holomorphic Curves and Symplectic Topology*, §8.1 (Lemma 8.1.6, Remark 8.1.7): for a solution
`u` of the inhomogeneous equation on a polygon with strip-like ends, Stokes' theorem applied to the
one-form `K(u)` (whose tangential part vanishes on the sides, and which equals `H_i(t, u) dt` on the
ends) gives

`E(u) = ∫ u^*ω + Σ_{inputs i} ∫₀¹ H_i(t, x_i(t)) dt − ∫₀¹ H_0(t, z(t)) dt − ∫ R(u)`.

This file states, for an arbitrary geometry,

* `chordTerm D X x z`: the end term `Σ_i ∫₀¹ H_i(t, x_i(t)) dt − ∫₀¹ H_0(t, z(t)) dt`, which depends
  only on the arity, the labels and the chords;
* `EndEnergyIdentity D` (**package EA-2**): on every configuration of positive arity, the curvature
  along the map and the area density are integrable on the open disc and the identity above holds;
* `ClassAreaIdentity D area` (**package EA-3**): `∫ u^*ω = area(class u) + c(n, X, x, z)`;
* `classEnergyIdentity_of_end_area`: EA-2 and EA-3 give `ClassEnergyIdentity D area`.

For the selected geometry, `SelectedClassArea.lean` proves EA-3 with offset zero.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false

open JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L)

/-- The integral `∫₀¹ H(t, γ(t)) dt` of a time-dependent Hamiltonian along a chord path. -/
@[expose] def chordAction (Hf : ℝ × M → ℝ) (γ : C(ChordInterval, M)) : ℝ :=
  ∫ t in (0 : ℝ)..1, Hf (t, γ (projIcc (0 : ℝ) 1 zero_le_one t))

/-- **The end term of (8.12)**: the chord actions of the inputs minus that of the output, for the
Hamiltonians of the strip data at the ends. It depends only on the arity, labels and chords. -/
@[expose] def chordTerm {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : ℝ :=
  (∑ i : Fin n, chordAction (D.stripDataAtEnd X i.succ).hamiltonian (x i).val) -
    chordAction (D.stripDataAtEnd X 0).hamiltonian z.val

/-- **EA-2: the integrated energy identity with end terms** (Seidel (8.12); McDuff–Salamon §8.1).
On every configuration of positive arity: the curvature along the map and the symplectic area
density are integrable on the open disc, and
`energy = ∫ u^*ω + chordTerm − ∫ R(u)`. -/
@[expose] def EndEnergyIdentity : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z),
      IntegrableOn (fun w ↦ NativeCompactness.curvature (D.polygonData n X u.val.1) w
        (u.val.2.solution.toFun w)) Floer.openDisc ∧
      IntegrableOn (NativeCompactness.areaDensity form u.val.2.solution.toFun) Floer.openDisc ∧
      u.val.2.solution.energy =
        (∫ w in Floer.openDisc, NativeCompactness.areaDensity form u.val.2.solution.toFun w) +
          chordTerm D X x z -
          ∫ w in Floer.openDisc, NativeCompactness.curvature (D.polygonData n X u.val.1) w
            (u.val.2.solution.toFun w)

/-- **EA-3: the class area** (the smooth capped representative of the normalized class): on every
configuration of fixed arity, labels and chords, `∫ u^*ω` is the area of the normalized class
plus a constant depending only on the arity, labels and chords (the cap terms). -/
@[expose] def ClassAreaIdentity (area : NativeInterface.RelativeClass L →+ ℝ) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    ∃ c : ℝ, ∀ u : D.Configurations X x z,
      (∫ w in Floer.openDisc, NativeCompactness.areaDensity form u.val.2.solution.toFun w) =
        area (D.configurationClass X x z u) + c

/-- EA-2 and EA-3 give the class energy identity of `Assembly.lean` (with constant
`c + chordTerm`). Intermediate result: both inputs are hypotheses. -/
theorem classEnergyIdentity_of_end_area {area : NativeInterface.RelativeClass L →+ ℝ}
    (h2 : EndEnergyIdentity D) (h3 : ClassAreaIdentity D area) : ClassEnergyIdentity D area := by
  intro n hn X x z
  obtain ⟨c, hc⟩ := h3 n hn X x z
  refine ⟨c + chordTerm D X x z, fun u ↦ ?_⟩
  obtain ⟨hR, -, hE⟩ := h2 n hn X x z u
  refine ⟨hR, ?_⟩
  rw [hE, hc u]
  ring

end JainFirst.Unconditional.Extraction.EnergyArea
