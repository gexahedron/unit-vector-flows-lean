module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Smooth
public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
public import JainFirst.Pairwise.NativeSelectedStageProfileNonempty
import all JainFirst.Floer.StripTopologyCore

/-!
# The broken strip of the originally retained ordinary profiles

The ordered profiles have the original full matching chords. We retarget
only along those proved chord equalities and construct their actual broken
strip. The exact source subsequence and centres witness smooth breaking,
energy convergence and signed class conservation. No profile is extracted
again, and no new concentration or conservation premise is introduced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 Pairwise Pairwise.GraphCoefficients
open OrdinaryStage OrderedLevels EquationPassage
open Pairwise.NativeSelectedStageLowDimConservation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual ordered profiles give one original broken strip. Its
length, physical maps and any supplied full integer-valued index are
retained literally under full-end retargeting. The final implication
transfers isolation of these same profiles, not of a replacement chain. -/
theorem orderedProfiles_brokenStrip
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    (index : ∀ (i o : mixedStageChord G (P.data stage) stage),
      Strip (P.data stage) i o → ℤ)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output) {A : ℝ}
    (hA : ∀ n, (u n).energy ≤ A) (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N),
      (∀ i : Fin b.length, (b.level i).map = (p (Fin.cast hLength i)).strip.map) ∧
      (∀ i : Fin b.length, index _ _ (b.level i) =
        index _ _ (p (Fin.cast hLength i)).strip) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧
      ConvergesWithShifts (u ∘ σ) b (fun i ↦ c (Fin.cast hLength i)) ∧
      b.energy = ∑ i, (p i).strip.energy ∧
      ((∀ i (hi : (p i).strip.Nonstationary),
        IsOpen ({stripPoint (P.data stage) (p i).input (p i).output
          ⟨(p i).strip, hi⟩} : Set (Floer.StripModuli (p i).input (p i).output))) →
        ∀ i, IsOpen ({stripPoint (P.data stage) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  classical
  have hN : 0 < N := ordinaryStage_exhaustive_centres_nonempty G φ P
    (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) c hLevels.2.2.2
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
      (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
    have hNS (i : Fin (N + 1)) : (p i).strip.Nonstationary :=
      ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i)
    let chords : Fin (N + 1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases (p 0).output (fun i ↦ (p i).input)
    have hInput (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
    have hOutput (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        exact hMatch j
    have hRetarget (i : Fin (N + 1)) :
        ∃ (v : Strip (P.data stage) (chords i.succ) (chords i.castSucc))
          (hv : v.Nonstationary),
          v.map = (p i).strip.map ∧ v.energy = (p i).strip.energy ∧
          v.polygonClass = (p i).strip.polygonClass ∧
          index _ _ v = index _ _ (p i).strip ∧
          (IsOpen ({stripPoint (P.data stage) (p i).input (p i).output
            ⟨(p i).strip, hNS i⟩} : Set (Floer.StripModuli (p i).input (p i).output)) →
            IsOpen ({stripPoint (P.data stage) (chords i.succ) (chords i.castSucc)
              ⟨v, hv⟩} : Set (Floer.StripModuli (chords i.succ) (chords i.castSucc)))) := by
      rw [hInput i, hOutput i]
      exact ⟨(p i).strip, hNS i, rfl, rfl, rfl, rfl, fun h ↦ h⟩
    choose v hv hMap hEnergy hClass hIndex hIso using hRetarget
    let b : BrokenStrip input output :=
      ⟨N + 1, chords, hOut.symm,
        (hInput (Fin.last N)).trans hIn, v, hv⟩
    obtain ⟨hEnergyLimit, hClassLimit⟩ :=
      ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
    have hFixed : ConvergesWithShifts (u ∘ σ) b c := by
      refine ⟨hLevels.2.1.1, ?_, ?_, ?_⟩
      · intro i
        have hPrincipal : PrincipalLimit (P.data stage) G.vertexConstraint (edgeStage stage)
            (fun n ↦ (u (σ n)).longitudinalShift (c i n)) ∅ (p i).strip.complexMap := by
          simpa only [hZ i, OrderedLevels.levelWindow, Function.comp_apply] using
            (hLevels.2.2.1 i).2.2
        simpa only [b, hMap] using
          principalLimit_smooth_convergence (u ∘ σ) (c i) (p i).strip hPrincipal
      · change Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (v i).energy))
        simpa only [hEnergy] using hEnergyLimit
      · change ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (v i).polygonClass
        simpa only [hClass] using hClassLimit
    refine ⟨b, rfl, ?_, ?_, hFixed.convergesWithoutBubbles, hFixed, ?_, ?_⟩
    · intro i
      exact hMap i
    · intro i
      exact hIndex i
    · change (∑ i, (v i).energy) = ∑ i, (p i).strip.energy
      simp only [hEnergy]
    · intro h i
      exact hIso i (h i (hNS i))

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
