module

public import JainFirst.Pairwise.NativeSelectedStageProfileNonempty
public import JainFirst.Unconditional.OrderedLevels.NoConcentration
import all JainFirst.NativeInterface.V2.Application

/-!
# Nonempty matched native profiles for the retained ordinary family

The native extraction underlying `OrderedLevels.Main` supplies the exact
source subsequence, centres, filled strips, full ends and concentration sets.
The native empty-profile and neck arguments prove nonemptiness and full end
matching on those same witnesses. A bounded nonstationary sequence therefore
gives an actual ordered strip chain even when concentration remains in its
bodies. The source remainder is exhausted and there is no concentration off
the retained finite sets. Every filled strip already satisfies the original
equation and has the retained local value convergence.

This direct construction does not separately upgrade that convergence to all
chart jets. The existing full `OrderedLevelsAlong` theorem is unchanged;
`ordinaryStage_selected_profile_endpoints` also applies to every supplied
selection from that theorem, without replacing any profile.

The fixed-index export keeps the same original `StageWeight` and actual
`selectedSection` derivatives.  Its common energy bound is chosen before
the proper stage, complete chord pair and source sequence.  No bubble
exclusion, regularity, chain-index formula or finite-fibre conclusion is
assumed or asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The actual native selection on one source subsequence. The filled strips,
complete ends, value convergence and concentration footprints are fields of
`p`; this proposition records the ordered and exhausted common selection.
It does not include a separate all-chart-jet convergence assertion. -/
def NativeSelectedProfilesAlong
    {datum : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input output : HamiltonianChord datum G.vertexConstraint (edgeStage s)}
    (χ : ℝ) (u : ℕ → Strip datum input output) (σ : ℕ → ℕ)
    {N : ℕ} (c : Fin N → ℕ → ℝ)
    (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ) : Prop :=
  StrictMono σ ∧ LevelsOrdered c ∧
    (∀ i, NoConcentrationOff (levelWindow (u ∘ σ) (c i)) (p i).concentration) ∧
    LevelsExhaust (u ∘ σ) c

private def lowerNativeProfileCost
    {datum : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input output : HamiltonianChord datum G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip datum input output} {c : ℕ → ℝ} {χ χ' : ℝ}
    (h : χ' ≤ χ) (p : GraphCoefficients.ActualStageSelectedProfile G u c χ) :
    GraphCoefficients.ActualStageSelectedProfile G u c χ' :=
  { p with
    window_mass := p.window_mass.mono fun _ hn ↦ h.trans hn
    concentration_mass := fun z hz r hr ↦
      (p.concentration_mass z hz r hr).mono fun _ hn ↦ h.trans hn }

/-- The native extraction itself chooses one positive cost for all stages.
Only the numerical cost fields are lowered to the finite stage minimum. -/
private theorem ordinaryStage_native_selected_profiles
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) :
    ∃ χ > (0 : ℝ), ∀ (s : Finset E)
      (input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (u : ℕ → Strip (P.data s) input output) (A : ℝ),
      (∀ n, (u n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ A ∧ NativeSelectedProfilesAlong G χ u σ c p := by
  classical
  have hStage (s : Finset E) := GraphCoefficients.exists_actualStage_selected_strip_profiles G φ
    (P.data s) s (stageNondegenerate G φ axes F aL P s)
      (chordFiniteness G φ axes F aL P s)
  choose χs hχs hExt using hStage
  obtain ⟨s₀, -, hmin⟩ := Finset.univ.exists_min_image χs ⟨∅, Finset.mem_univ _⟩
  refine ⟨χs s₀, hχs s₀, ?_⟩
  intro s input output u A hA
  obtain ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩ := hExt s u hA
  have hle : χs s₀ ≤ χs s := hmin s (Finset.mem_univ s)
  let p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) (χs s₀) :=
    fun i ↦ lowerNativeProfileCost G hle (hProfiles i).some
  refine ⟨N, σ, c, p, (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans hBudget, ?_⟩
  exact ⟨hσ, ⟨hOrder, hOrdered⟩, fun i ↦ profileNoConcentration G (p i), hSmall⟩

/-- Every bounded sequence of nonstationary original strips, at any
ordinary stage including the base, yields the same ordered filled
profiles of the native extraction, now known to form a nonempty matched chain.
Concentration remains unrestricted. -/
theorem ordinaryStage_nonstationary_matched_profiles
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) :
    ∃ χ > (0 : ℝ), ∀ (s : Finset E)
      (input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (u : ℕ → Strip (P.data s) input output) (A : ℝ),
      (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        NativeSelectedProfilesAlong G χ u σ c p ∧
        output = (p 0).output ∧
        (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
        (p (Fin.last N)).input = input := by
  obtain ⟨χ, hχ, hExtract⟩ := ordinaryStage_native_selected_profiles G φ P
  refine ⟨χ, hχ, ?_⟩
  intro s input output u A hA hu
  obtain ⟨N, σ, c, p, hBudget, hLevels⟩ := hExtract s input output u A hA
  have hN := ordinaryStage_exhaustive_centres_nonempty G φ P
    (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) c hLevels.2.2.2
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
      (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
    exact ⟨N, σ, c, p, hBudget, hLevels, hOut, hMatch, hIn⟩

/-- The retained-index consumer: choose one positive profile cost and
one original energy bound before every proper stage, chord pair and
nonstationary sequence of the specified retained Fredholm index. -/
theorem ordinaryStage_fixedIndex_nonstationary_matched_profiles
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s : Finset E) (hs : s ≠ ∅)
        (input output : mixedStageChord G (P.data s) s)
        (u : ℕ → Strip (P.data s) input output),
        (∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k) →
        (∀ n, (u n).Nonstationary) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
          (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
          ((N + 1 : ℕ) : ℝ) * χ ≤ B ∧
          NativeSelectedProfilesAlong G χ u σ c p ∧
          output = (p 0).output ∧
          (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
          (p (Fin.last N)).input = input := by
  obtain ⟨χ, hχ, hExtract⟩ := ordinaryStage_nonstationary_matched_profiles G φ P
  obtain ⟨B, hB, hBound⟩ := nativeSelectedStage_fixedIndex_uniform_energy_bound G φ P hw k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro s hs input output u hk hu
  exact hExtract s input output u B (fun n ↦ hBound s hs input output (u n) (hk n)) hu

end JainFirst.Pairwise
