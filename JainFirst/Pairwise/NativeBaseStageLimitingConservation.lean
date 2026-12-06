module

public import JainFirst.Pairwise.NativeBaseStageLimitingProfiles
public import JainFirst.Pairwise.NativeBaseStageLimitingSection
public import JainFirst.Pairwise.NativeSelectedStageLowDimConservation

/-!
# Full original energy and class conservation at the base stage

The original base datum is the selected local trine product, with its
original Hamiltonian and perturbed structure. Its actual product index
controls the same global ordered selection. The index-two alternative
includes a genuine Maslov-two disc on a stationary principal strip.

The final subsequence, principal maps, full chord paths, optional physical
disc and full signed polygon class are retained together. No conservation
identity or absence of concentration is assumed.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 StripCompactness NativeInterface.V2 GraphCoefficients
open NativeSelectedStageFirstDisc NativeSelectedStageLowDimConservation
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every original base index-one or index-two ordered selection has one
constructed final selection conserving its full energy and signed integral
class. The index is realized by the original section in
`selectedBaseSection_index`. In the disc case the final restriction is
exactly the physical first-disc witness's subsequence. -/
theorem base_lowDim_selected_conservation
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ)
    {input output : mixedStageChord G (P.data ∅) ∅}
    (u : ℕ → Strip (P.data ∅) input output)
    (k : ℤ) (hkLow : k = 1 ∨ k = 2)
    (hk : ∀ n, baseIndex G φ P S (u n) = k)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ) (b : Option (SelectedBoundaryDisc G (P.data ∅) ∅)),
      SelectedDiscAlternative G φ p τ b ∧
      OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u (σ ∘ τ)
        (fun i ↦ c i ∘ τ)
        (fun i ↦ (restrictedProfiles G p hτ i).concentration)
        (fun i ↦ (restrictedProfiles G p hτ i).strip.complexMap) ∧
      (b ≠ none → k = 2) ∧
      (∀ n, (u n).energy = (∑ i, (p i).strip.energy) + optionalDiscEnergy G b) ∧
      Tendsto (fun n ↦ (u (σ (τ n))).energy) atTop
        (𝓝 ((∑ i, (p i).strip.energy) + optionalDiscEnergy G b)) ∧
      ∀ᶠ n in atTop, (u (σ (τ n))).polygonClass =
        (∑ i, (p i).strip.polygonClass) + optionalDiscClass G b := by
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    base_fixedIndex_energy_eq G φ P S (u n) (u 0) ((hk n).trans (hk 0).symm)
  have hA (n : ℕ) : (u n).energy ≤ (u 0).energy := (hEnergy n).le
  by_cases hZ : ∀ i, (p i).concentration = ∅
  · obtain ⟨hLimit, hClass⟩ :=
      ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
    have hConstant : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop
        (𝓝 (∑ i, (p i).strip.energy)) := by
      simpa only [hEnergy] using hLimit
    have hTotal : (u 0).energy = ∑ i, (p i).strip.energy :=
      tendsto_nhds_unique tendsto_const_nhds hConstant
    refine ⟨id, strictMono_id, none, ⟨rfl, hZ⟩,
      orderedSelection_restrict G p hLevels strictMono_id, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ (h rfl).elim
    · intro n
      simpa only [optionalDiscEnergy, add_zero] using (hEnergy n).trans hTotal
    · simpa only [optionalDiscEnergy, add_zero, id_eq] using hLimit
    · simpa only [optionalDiscClass, add_zero, id_eq] using hClass
  have hConcentration : ∃ i, (p i).concentration.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp hZ
    exact ⟨i, Finset.nonempty_iff_ne_empty.mpr hi⟩
  cases N with
  | zero =>
    obtain ⟨i, _⟩ := hConcentration
    exact i.elim0
  | succ N =>
    have hNative := nativeSelection_of_ordered G p hLevels
    have hTwo : k = 2 := by
      rcases hkLow with hOne | hTwo
      · obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
          (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
        have hIndex : baseIndex G φ P S (u 0) = 1 := (hk 0).trans hOne
        have hEmpty := (base_indexOne_selected_profiles_singleton G φ P S
          (u 0) hIndex hχ p (fun n ↦ hA (σ n)) hLevels.2.1.1 hOut hMatch hIn).1
        obtain ⟨i, hi⟩ := hConcentration
        rw [(hEmpty i).1] at hi
        exact (Finset.not_nonempty_empty hi).elim
      · exact hTwo
    subst k
    obtain ⟨hN, _, hSource, _, _, _, _, _, hZero, _⟩ :=
      base_indexTwo_sequence_selected_profiles_critical G φ P S
        u hk hχ p hNative hConcentration
    subst N
    obtain ⟨C, hσ, hc, hp⟩ := base_criticalBoundaryProfile_of_selected G φ P S
      u hk hχ p hNative hConcentration
    obtain ⟨upper, w, hPoint, d, hd, hNonconstant, hArea, hMaslov⟩ := C.exists_physicalFirstDisc φ
    let b : SelectedBoundaryDisc G (P.data ∅) ∅ := ⟨upper, d⟩
    have hSum : (∑ i, (p i).strip.energy) = 0 :=
      (Fin.sum_univ_one (fun i : Fin 1 ↦ (p i).strip.energy)).trans hZero
    have hTotal (n : ℕ) : (u n).energy =
        (∑ i, (p i).strip.energy) + optionalDiscEnergy G (some b) := by
      simpa only [hSum, optionalDiscEnergy, b, hArea, zero_add] using hSource n
    have hAlternative : SelectedDiscAlternative G φ p w.sub (some b) :=
      ⟨rfl, 0, C, hσ, hc, hp, w, rfl, hPoint, hd, hNonconstant, hArea, hMaslov⟩
    refine ⟨w.sub, w.strictMono, some b, hAlternative,
      orderedSelection_restrict G p hLevels w.strictMono, fun _ ↦ rfl, hTotal, ?_, ?_⟩
    · have hEq : (fun n ↦ (u (σ (w.sub n))).energy) =
          (fun _ : ℕ ↦ (∑ i, (p i).strip.energy) + optionalDiscEnergy G (some b)) :=
        funext fun n ↦ hTotal (σ (w.sub n))
      rw [hEq]
      exact tendsto_const_nhds
    · exact selectedDiscAlternative_integral_class G φ P hA p hLevels hAlternative

end JainFirst.Pairwise.NativeBaseStageLimiting
