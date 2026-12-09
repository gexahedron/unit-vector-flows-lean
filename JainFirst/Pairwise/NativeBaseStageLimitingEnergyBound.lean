module

public import JainFirst.Pairwise.NativeBaseStageLimitingIndex
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Unconditional.OrderedLevels.Main

/-!
# Uniform original base energy and ordered profile extraction

The original base has finitely many complete chord paths. At fixed actual
total index all strips in one fixed-ended fibre have the same energy.
Choosing one energy representative in each inhabited fibre therefore gives
one nonnegative bound before the full chord pair and the source strip.

The existing all-stage ordered-level construction now extracts the original
base profiles under this proved bound. No energy cutoff, compactness,
conservation or finite-strip-carrier premise is introduced.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer GraphCoefficients TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

local notation "Chord" => mixedStageChord G (P.data ∅) ∅

/-- At any fixed actual full base index, one nonnegative physical energy
bound precedes every original complete chord pair and every strip in its
full native fibre. Only the finite chord carrier is enumerated. -/
theorem base_fixedIndex_uniform_energy_bound {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ) (k : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (input output : Chord)
      (u : Strip (P.data ∅) input output),
      baseIndex G φ P S u = k → u.energy ≤ B := by
  classical
  let : Finite Chord := finite_chords_base P
  let : Fintype Chord := Fintype.ofFinite Chord
  let reference (input output : Chord) : ℝ :=
    if h : ∃ u : Strip (P.data ∅) input output, baseIndex G φ P S u = k
    then (Classical.choose h).energy else 0
  have hNonneg (input output : Chord) : 0 ≤ reference input output := by
    dsimp only [reference]
    split_ifs with h
    · exact (Classical.choose h).energy_nonneg
    · exact le_rfl
  have hEnergy (input output : Chord) (u : Strip (P.data ∅) input output)
      (hk : baseIndex G φ P S u = k) : u.energy = reference input output := by
    have h : ∃ v : Strip (P.data ∅) input output, baseIndex G φ P S v = k := ⟨u, hk⟩
    dsimp only [reference]
    rw [dite_eq_left h]
    exact base_fixedIndex_energy_eq G φ P S u (Classical.choose h)
      (hk.trans (Classical.choose_spec h).symm)
  refine ⟨∑ input, ∑ output, reference input output,
    Finset.sum_nonneg (fun input _ ↦ Finset.sum_nonneg (fun output _ ↦ hNonneg input output)), ?_⟩
  intro input output u hk
  rw [hEnergy input output u hk]
  exact (Finset.single_le_sum (fun o _ ↦ hNonneg input o) (Finset.mem_univ output)).trans
    (Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun o _ ↦ hNonneg i o) (Finset.mem_univ input))

/-- A fixed actual base index supplies every original ordered-profile
input with one cost and one energy bound chosen before the full end chords
and source sequence. The selected profiles retain all original chart jets. -/
theorem base_orderedSelectedProfiles {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (input output : Chord) (u : ℕ → Strip (P.data ∅) input output),
        (∀ n, baseIndex G φ P S (u n) = k) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
          (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
          (N : ℝ) * χ ≤ B ∧
          OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))
            χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) := by
  obtain ⟨χ, hχ, hExtract⟩ := memberOrderedLevels G φ axes F aL P
  obtain ⟨B, hB, hBound⟩ := base_fixedIndex_uniform_energy_bound G φ P S k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro input output u hk
  exact hExtract ∅ input output u B fun n ↦ hBound input output (u n) (hk n)

end JainFirst.Pairwise.NativeBaseStageLimiting
