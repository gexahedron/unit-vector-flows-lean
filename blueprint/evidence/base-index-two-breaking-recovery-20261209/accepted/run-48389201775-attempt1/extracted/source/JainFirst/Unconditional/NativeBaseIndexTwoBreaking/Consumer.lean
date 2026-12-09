module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Main

/-!
# Independent original-contract consumers for retained base breaking

These applications use only the public contribution interface. The first
retains the caller's exact profiles, subsequence and translation centres,
and exposes the original energy and full integral-class convergence as
well as the one-level or two-level native-index alternatives. The second
applies index-one isolation at the existing requiredAllStageIndex of the
same retained product choice. No auxiliary native geometry is imported.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphCoefficients
open _root_.JainFirst.Pairwise.TrineAmbient _root_.JainFirst.Pairwise.NativeBaseStage
open _root_.JainFirst.Pairwise.NativeBaseStageLimiting
open _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open _root_.JainFirst.Pairwise.NativeAllStageRetainedConservation
open OrdinaryStage OrderedLevels SelectedWeight SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}

local notation "Chord" => mixedStageChord G (P.data ∅) ∅

/-- The original index-two selection has one or two of its actual profile
maps as its limit levels. The original centres themselves witness all
closed-strip jets, energy and integral-class convergence. In the two-level
case the original native quotient points are isolated at required index one. -/
theorem selected_profiles_give_native_breaking
    (hw : StageWeight G φ P δ)
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (v : Strip (F.data aL) input output),
      v.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity v δ))
    (S : LocalIndexSystem (F.data aL) δ) {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {input output : Chord} (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, requiredAllStageIndex G φ P hw hAcc hOff (u n) = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data ∅) G.vertexConstraint (edgeStage ∅) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N),
      StrictMono σ ∧
      (∀ i : Fin b.length, (b.level i).map = (p (Fin.cast hLength i)).strip.map) ∧
      ConvergesWithShifts (u ∘ σ) b (fun i ↦ c (Fin.cast hLength i)) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧
      Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 b.energy) ∧
      (∀ᶠ n in atTop, (u (σ n)).polygonClass = b.polygonClass) ∧
      ((b.length = 1 ∧
          ∀ i, requiredAllStageIndex G φ P hw hAcc hOff (b.level i) = 2) ∨
        (b.length = 2 ∧
          ∀ i, requiredAllStageIndex G φ P hw hAcc hOff (b.level i) = 1 ∧
            IsOpen ({(stripPoint (P.data ∅) (b.chord i.succ) (b.chord i.castSucc)
              ⟨b.level i, b.nonstationary i⟩)} :
                Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc))))) := by
  obtain ⟨b, hLength, hσ, hMap, _, hFixed, hCases, hOne, hTwo⟩ :=
    base_requiredIndex_two_breaking G φ P hw hAcc hOff S hPacket hRelative hCap hδcap
      u hk p hLevels hZ
  refine ⟨b, hLength, hσ, hMap, hFixed, hFixed.convergesWithoutBubbles,
    hFixed.2.2.1, hFixed.2.2.2, ?_⟩
  rcases hCases with hLengthOne | hLengthTwo
  · exact Or.inl ⟨hLengthOne, hOne hLengthOne⟩
  · exact Or.inr ⟨hLengthTwo, hTwo hLengthTwo⟩

/-- Native isolation at required index one uses precisely the product choice
retained by the caller's original acceptance and off-centre witnesses. -/
theorem required_index_one_isolated
    (hw : StageWeight G φ P δ)
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (v : Strip (F.data aL) input output),
      v.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity v δ))
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {input output : Chord} (u : Strip (P.data ∅) input output) (hu : u.Nonstationary)
    (hIndex : requiredAllStageIndex G φ P hw hAcc hOff u = 1) :
    IsOpen ({(stripPoint (P.data ∅) input output ⟨u, hu⟩)} :
      Set (Floer.StripModuli input output)) := by
  have hRetained := hIndex
  rw [requiredAllStageIndex_base] at hRetained
  exact baseStage_isolated_of_retained_index_one G φ P hPacket hCap hδcap u hu
    (retainedBaseProductChoice G φ F aL P hAcc hOff input output u) hRetained

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer

/-- info: 'JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.selected_profiles_give_native_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.selected_profiles_give_native_breaking

/-- info: 'JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.required_index_one_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.required_index_one_isolated
