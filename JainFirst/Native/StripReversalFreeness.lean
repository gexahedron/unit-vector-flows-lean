module

public import JainFirst.Native.StripReversalBetweenData
public import JainFirst.Native.StripReversalTopology

/-!
# Freeness of the native strip reversal

A fixed-point-free target involution cannot carry a compactified strip to a
longitudinal translate of its reversal. Evaluation at the midpoint of the
translation proves this for the actual maps, including data related by an
anti-symplectic change of variables. This is a geometric statement; it does not
assert transversality for equivariant perturbations.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D D' : StripData form} {L₀ L₁ : Set M}

namespace StripAntiEquivalence

variable (A : StripAntiEquivalence D D' L₀ L₁)

/-- A reversed map is never a longitudinal translate of the original map. -/
theorem compactMap_ne_shift (hfree : ∀ p, A.map p ≠ p)
    (u : C(Square, M)) (a : ℝ) :
    A.compactMap u ≠ compactStripShift a u := by
  intro h
  have he := congrArg (fun v : C(Square, M) ↦ v (stripParameter (-a / 2), chordStart)) h
  simp only [compactMap_finite, compactStripShift_finite] at he
  have harith : -(-a / 2) = -a / 2 + a := by ring
  rw [harith] at he
  exact hfree _ he

/-- The native reversed strip and the original strip have distinct
translation orbits, even if their end labels are different. -/
theorem strip_not_translation (hfree : ∀ p, A.map p ≠ p)
    {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output) :
    ¬ ∃ a : ℝ, ∀ s t, (A.strip u).map (stripParameter s, t) =
      u.map (stripParameter (s + a), t) := by
  rintro ⟨a, ha⟩
  have he := ha (-a / 2) chordStart
  simp only [strip_map, compactMap_finite] at he
  have harith : -(-a / 2) = -a / 2 + a := by ring
  rw [harith] at he
  exact hfree _ he

end StripAntiEquivalence

namespace StripAntiSymmetry

variable (A : StripAntiSymmetry D L₀ L₁)

/-- The target action on actual Hamiltonian chords has no fixed point. -/
theorem chord_ne_self (hfree : ∀ p, A.map p ≠ p)
    (x : HamiltonianChord D L₀ L₁) : A.chord x ≠ x := by
  intro h
  exact hfree (x.val chordStart)
    (congrArg (fun y : HamiltonianChord D L₀ L₁ ↦ y.val chordStart) h)

/-- A reversed map is never a longitudinal translate of the original map. -/
theorem compactMap_ne_shift (hfree : ∀ p, A.map p ≠ p)
    (u : C(Square, M)) (a : ℝ) :
    A.compactMap u ≠ compactStripShift a u := by
  intro h
  have he := congrArg (fun v : C(Square, M) ↦ v (stripParameter (-a / 2), chordStart)) h
  simp only [compactMap_finite, compactStripShift_finite] at he
  have harith : -(-a / 2) = -a / 2 + a := by ring
  rw [harith] at he
  exact hfree _ he

/-- Literal reversal has no fixed translation orbit. -/
theorem strip_not_translation (hfree : ∀ p, A.map p ≠ p)
    {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output) :
    ¬ ∃ a : ℝ, ∀ s t, (A.strip u).map (stripParameter s, t) =
      u.map (stripParameter (s + a), t) := by
  rintro ⟨a, ha⟩
  have he := ha (-a / 2) chordStart
  simp only [strip_map, compactMap_finite] at he
  have harith : -(-a / 2) = -a / 2 + a := by ring
  rw [harith] at he
  exact hfree _ he

end StripAntiSymmetry

end JainFirst.Floer
