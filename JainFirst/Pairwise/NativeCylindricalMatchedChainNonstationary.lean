module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
public import JainFirst.NativeInterface.V2.OrdinaryStripIndex

/-!
# A cross-incoming matched native chain has a nonstationary level

The levels here are the actual native `Floer.Strip` values, with one datum,
one pair of boundary supports, and equality of complete intermediate
Hamiltonian chords. Stationary levels remain allowed. No `BrokenStrip`
record, component index, energy balance or extraction conclusion is assumed.

The geometric corollary uses the two literal incoming crossing points of
the same `NativeCylindricalTestWindow`. It keeps all supplied levels and
chords and does not construct or reselect a limiting chain. No weighted
realization is changed or asserted: this conclusion concerns the underlying
native strips, independently of any fixed weight attached to them elsewhere.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Stationarity of every actual level, together with full chord matching,
forces equality of the original complete exterior Hamiltonian chords. -/
theorem endpoints_eq_of_matched_stationary_levels {n : ℕ}
    (left right : Fin (n + 1) → HamiltonianChord D L₀ L₁)
    (level : ∀ i, Strip D (right i) (left i))
    (hMatch : ∀ i : Fin n, right i.castSucc = left i.succ)
    (hOut : left 0 = output) (hIn : right (Fin.last n) = input)
    (hStationary : ∀ i, ¬ (level i).Nonstationary) : input = output := by
  have hSelf (i : Fin (n + 1)) : right i = left i := by
    by_contra hne
    exact hStationary i
      (JainFirst.NativeInterface.V2.nonstationary_of_distinct_chords (level i) hne)
  have hLeft : ∀ i : Fin (n + 1), left i = left 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact (hMatch i).symm.trans ((hSelf i.castSucc).trans ih)
  exact hIn.symm.trans ((hSelf (Fin.last n)).trans ((hLeft (Fin.last n)).trans hOut))

/-- Distinct actual exterior chords force a nonstationary member of the
same supplied nonempty matched native chain. No nonstationarity is an input. -/
theorem exists_nonstationary_of_matched_levels {n : ℕ}
    (left right : Fin (n + 1) → HamiltonianChord D L₀ L₁)
    (level : ∀ i, Strip D (right i) (left i))
    (hMatch : ∀ i : Fin n, right i.castSucc = left i.succ)
    (hOut : left 0 = output) (hIn : right (Fin.last n) = input)
    (hEnds : input ≠ output) : ∃ i, (level i).Nonstationary := by
  classical
  by_contra h
  apply hEnds
  exact endpoints_eq_of_matched_stationary_levels left right level hMatch hOut hIn
    (fun i hi ↦ h ⟨i, hi⟩)

end JainFirst.Floer

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false

local notation "Pair" => (UnitSphere × UnitSphere)

private theorem incoming_crossing_points_ne {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    cobordismFixedPlanarParam W.incomingProfile W.torusCrossing ≠
      cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing := by
  intro h
  have hx := congrArg Complex.re h
  change W.torusCrossing = W.antidiagonalCrossing at hx
  exact (ne_of_lt W.incoming_crossing_order) hx.symm

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ F K}
  [MetricSpace N] [ChartedSpace K N] [IsManifold IN ∞ N]

local notation "IM" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IN
local notation "Target" => CobordismFixedBoundaryAmbient N

/-- In either orientation between the two literal incoming crossing fibres,
the SAME supplied matched chain has a nonstationary strip level. The
endpoint condition names the actual crossing points, not an abstract block
label or a supplied inequality. All boundary supports and remaining factors
are the original ones. Even a nonconstant Hamiltonian chord is retained as
a whole chord; only its actual value at `chordStart` is needed to distinguish
these two exterior chords. -/
theorem cobordismFixedBoundary_crossIncoming_matched_levels_nonstationary
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM Target} (A : StripData form)
    {input output : HamiltonianChord A
      (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)} {n : ℕ}
    (left right : Fin (n + 1) → HamiltonianChord A
      (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest))
    (level : ∀ i, Strip A (right i) (left i))
    (hMatch : ∀ i : Fin n, right i.castSucc = left i.succ)
    (hOut : left 0 = output) (hIn : right (Fin.last n) = input)
    (hCross :
      ((input.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.torusCrossing ∧
        (output.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing) ∨
      ((input.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing ∧
        (output.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.torusCrossing)) :
    ∃ i, (level i).Nonstationary := by
  apply Floer.exists_nonstationary_of_matched_levels left right level hMatch hOut hIn
  intro h
  have hp := congrArg (fun c : HamiltonianChord A
    (cobordismFixedBoundaryLower W.incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest) ↦ (c.val chordStart).1.1) h
  rcases hCross with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · rw [hi, ho] at hp
    exact incoming_crossing_points_ne W hp
  · rw [hi, ho] at hp
    exact incoming_crossing_points_ne W hp.symm

end JainFirst.Pairwise
