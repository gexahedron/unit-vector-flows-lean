module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex
public import JainFirst.Unconditional.StageRegularity.Interfaces

/-!
# The full retained indices of the original bubble-free selected profiles

At a proper ordinary stage, a sequence of full retained index two has
constant original energy.  The actual no-bubble conservation theorem and
the cross-ended energy-index identity therefore give index sum two on
the supplied ordered profiles.  Each of those profiles is nonstationary
by its essentiality clause, so regularity makes every summand positive.
Consequently exactly one or two of the original profiles occur.

The statements below do not choose a new profile, centre or subsequence.
All indices are derivatives of the same original selected sections at
the original weight and complete Hamiltonian chord ends.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeStageIndexTwoBreaking

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.NativeSelectedStageLowDimConservation
open JainFirst.Pairwise.NativeSelectedStageChainFredholm
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

private theorem positive_int_sum_two {N : ℕ} (index : Fin N → ℤ)
    (hPositive : ∀ i, 1 ≤ index i) (hSum : (∑ i, index i) = 2) :
    (N = 1 ∨ N = 2) ∧
      (N = 1 → ∀ i, index i = 2) ∧
      (N = 2 → ∀ i, index i = 1) := by
  classical
  have hCount : (N : ℤ) ≤ 2 := by
    calc
      (N : ℤ) = ∑ _i : Fin N, (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPositive i
      _ = 2 := hSum
  have hNonempty : N ≠ 0 := by
    intro hN
    subst N
    norm_num at hSum
  refine ⟨by omega, ?_, ?_⟩
  · intro hN i
    subst N
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi, Fin.sum_univ_one] using hSum
  · intro hN i
    subst N
    have hPair : index 0 + index 1 = 2 := by
      simpa only [Fin.sum_univ_two] using hSum
    have hZero := hPositive (0 : Fin 2)
    have hOne := hPositive (1 : Fin 2)
    fin_cases i
    · change index 0 = 1
      omega
    · change index 1 = 1
      omega

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The original physical energy is constant on a sequence with fixed
full ends and fixed actual retained derivative index.  In particular its
zeroth energy is a bound for the complete sequence, before using any
selected profile. -/
theorem fixedIndex_source_energy_eq
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output) (k : ℤ)
    (hk : ∀ n,
      (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k) :
    ∀ n, (u n).energy = (u 0).energy := by
  intro n
  exact nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
    ((hk n).trans (hk 0).symm)

/-- The given concentration-free ordered profiles of an original
index-two sequence have total actual retained index two.  They are one
index-two profile, or two index-one profiles.  The original subsequence,
centres, full chords, maps, member and weight remain unchanged; neither
an energy bound nor index additivity is an input. -/
theorem profile_index_two_data
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n,
      (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage)
      χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    (∀ n, (u n).energy = (u 0).energy) ∧
      0 < N ∧
      (∀ i, (p i).strip.Nonstationary) ∧
      (∑ i, (fderiv ℝ
        (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index) = 2 ∧
      (N = 1 ∨ N = 2) ∧
      (N = 1 → ∀ i, (fderiv ℝ
        (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index = 2) ∧
      (N = 2 → ∀ i, (fderiv ℝ
        (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index = 1) := by
  classical
  have hEnergy := fixedIndex_source_energy_eq G φ P hw hs u 2 hk
  have hA (n : ℕ) : (u n).energy ≤ (u 0).energy := (hEnergy n).le
  have hN : 0 < N := ordinaryStage_exhaustive_centres_nonempty G φ P
    (u := u ∘ σ) (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) c hLevels.2.2.2
  have hNS (i : Fin N) : (p i).strip.Nonstationary :=
    ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i)
  have hPositive (i : Fin N) : 1 ≤ (fderiv ℝ
      (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index := by
    have h := nativeSelectedStage_chart_index_pos G φ P hw hs (p i).strip
      (hRegular stage hs (p i).input (p i).output (p i).strip (hNS i)) (hNS i)
    omega
  have hSum : (∑ i, (fderiv ℝ
      (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index) = 2 := by
    cases N with
    | zero => omega
    | succ K =>
      obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
        (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
      have hConserved := ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
      have hConstant : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop
          (𝓝 (∑ i, (p i).strip.energy)) := by
        simpa only [hEnergy] using hConserved.1
      have hTotal : (u 0).energy = ∑ i, (p i).strip.energy :=
        tendsto_nhds_unique tendsto_const_nhds hConstant
      have hRelative := energy_sub_sum_eq_pi_mul_selectedSection_index_defect
        G φ P hw hs (u 0) (fun i ↦ (p i).input) (fun i ↦ (p i).output)
        (fun i ↦ (p i).strip) hOut hMatch hIn
      have hSourceDerivative :
          fderiv ℝ (selectedSection G φ P hw hs (u 0)).chart.sectionMap 0 =
            (selectedSection G φ P hw hs (u 0)).linearization :=
        (selectedSection G φ P hw hs (u 0)).hasFDerivAt.fderiv
      have hSourceIndex : (selectedSection G φ P hw hs (u 0)).linearization.index = 2 := by
        rw [← hSourceDerivative]
        exact hk 0
      rw [hTotal, sub_self, hSourceIndex] at hRelative
      have hZero :
          ((2 - ∑ i, (selectedSection G φ P hw hs (p i).strip).linearization.index : ℤ) : ℝ)
            = 0 :=
        (mul_eq_zero.mp hRelative.symm).resolve_left Real.pi_ne_zero
      have hZeroInt :
          (2 - ∑ i, (selectedSection G φ P hw hs (p i).strip).linearization.index : ℤ) = 0 := by
        exact_mod_cast hZero
      have hLinearSum :
          (∑ i, (selectedSection G φ P hw hs (p i).strip).linearization.index) = 2 :=
        (sub_eq_zero.mp hZeroInt).symm
      have hDerivative (i : Fin (K + 1)) :
          fderiv ℝ (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0 =
            (selectedSection G φ P hw hs (p i).strip).linearization :=
        (selectedSection G φ P hw hs (p i).strip).hasFDerivAt.fderiv
      simpa only [hDerivative] using hLinearSum
  obtain ⟨hCases, hOne, hTwo⟩ := positive_int_sum_two
    (fun i ↦ (fderiv ℝ
      (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0).index) hPositive hSum
  exact ⟨hEnergy, hN, hNS, hSum, hCases, hOne, hTwo⟩

end JainFirst.Unconditional.NativeStageIndexTwoBreaking
