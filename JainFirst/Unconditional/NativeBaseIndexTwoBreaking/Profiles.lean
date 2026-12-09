module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Smooth
public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles
import all JainFirst.Floer.StripTopologyCore

/-!
# The broken strip of the originally retained ordinary profiles

The accepted ordinary-stage theorem constructs the same retained profiles
into an actual breaking, including at the empty stage. This module reads
back its full chord equalities and heterogeneous equality of the original
strips to retain any supplied index and original quotient isolation. The
source subsequence, centres, energy and signed integral class are unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open OrdinaryStage OrderedLevels
open JainFirst.Pairwise.NativeSelectedStageLowDimConservation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Transport only along the complete chord equalities and equality of
actual strips. This retains a supplied strip-dependent index and the
original native quotient point, including its proof-irrelevant witness. -/
private theorem transported_strip_readback
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    (index : ∀ (i o : mixedStageChord G (P.data stage) stage),
      Strip (P.data stage) i o → ℤ)
    {input output input' output' : mixedStageChord G (P.data stage) stage}
    (v : Strip (P.data stage) input output)
    (w : Strip (P.data stage) input' output')
    (hInput : input = input') (hOutput : output = output') (hSame : HEq v w)
    (hv : v.Nonstationary) (hw : w.Nonstationary) :
    v.map = w.map ∧ index _ _ v = index _ _ w ∧ v.energy = w.energy ∧
      (IsOpen ({(stripPoint (P.data stage) input' output' ⟨w, hw⟩)} :
        Set (Floer.StripModuli input' output')) →
        IsOpen ({(stripPoint (P.data stage) input output ⟨v, hv⟩)} :
          Set (Floer.StripModuli input output))) := by
  cases hInput
  cases hOutput
  cases eq_of_heq hSame
  exact ⟨rfl, rfl, rfl, fun h ↦ h⟩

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
        IsOpen ({(stripPoint (P.data stage) (p i).input (p i).output
          ⟨(p i).strip, hi⟩)} : Set (Floer.StripModuli (p i).input (p i).output))) →
        ∀ i, IsOpen ({(stripPoint (P.data stage) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  classical
  have hN : 0 < N := ordinaryStage_exhaustive_centres_nonempty G φ P
    (u := u ∘ σ) (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) c hLevels.2.2.2
  obtain ⟨B⟩ := NativeStageIndexTwoBreaking.exists_retainedProfileBreaking
    G φ P hA hN p hLevels hZ
  rcases B with ⟨b, hLength, hInput, hOutput, hSame,
    hCentres, hConvergence, hEnergy, hClass⟩
  cases hLength
  have hRead (i : Fin b.length) := transported_strip_readback G φ P index
    (b.level i) (p i).strip (hInput i) (hOutput i) (hSame i) (b.nonstationary i)
    (ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i))
  have hFixed : ConvergesWithShifts (u ∘ σ) b c :=
    ⟨hCentres, hConvergence, hEnergy, hClass⟩
  refine ⟨b, rfl, ?_, ?_, hFixed.convergesWithoutBubbles, hFixed, ?_, ?_⟩
  · intro i
    exact (hRead i).1
  · intro i
    exact (hRead i).2.1
  · change (∑ i, (b.level i).energy) = ∑ i, (p i).strip.energy
    exact Finset.sum_congr rfl (fun i _ ↦ (hRead i).2.2.1)
  · intro h i
    exact (hRead i).2.2.2 (h i
      (ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i)))

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
