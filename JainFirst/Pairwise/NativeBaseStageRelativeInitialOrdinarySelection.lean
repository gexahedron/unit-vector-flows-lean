module

public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedRegistration
public import JainFirst.Pairwise.NativeBaseStageJointRegularity
public import JainFirst.Pairwise.NativeBaseStageQuotientEndCap
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight

/-!
# The ordinary-stage initial choice carries the shared base relative index

The existing ordinary weight selector admits any original local packet
producer under an arbitrary positive cap; it retains that witness and
uses its original weight for every ordinary member. Supply its producer
once, with the original packet, base-model bound, ambient end-jet bound
and local relative-chain theorem retained together. The checked local
packet producer incorporates the relative cap before F/aL/δ are chosen.
The original named product family, at that very choice, then gives the
regularity and relative-index clauses for every P without any later
weight, packet, member or chart selection.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

open Floer Floer.V4 GraphCoefficients OrdinaryStageBase NativeInterface.V2 TrineAmbient
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedEndJets
open NativeBaseStage NativeBaseStageRetained NativeBaseStageRelativeEnergyMaslov
open NativeBaseStageRelativeRetainedPacket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedInitialSelectorExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The existing single initial ordinary weight selection already has an
input for a full capped original packet. Retain the local relative-chain
identity as part of that packet, and register it on the one common named
product chart family. The old height, base-model, ambient end-jet and
native admissibility conclusions all concern the same F/aL/δ. Every
member of that one ordinary class can use its registered chart family;
no weight or local datum is reselected to attach the relative index. -/
theorem selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ relativeCap > (0 : ℝ), ∃ baseRate > (0 : ℝ), ∃ rate > (0 : ℝ),
          ∃ δ > (0 : ℝ), δ < cap ∧ δ < baseRate ∧ δ < relativeCap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
            LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅) (Floer.V4.chordFlow (P.data ∅) 0)) ∧
            BaseStageNativeAdmissible G φ axes F aL δ ∧
            (∀ (P : OrdinaryStageFamily G φ axes F aL)
              (i o : mixedStageChord G (P.data ∅) ∅), AmbientEndJets G (P.data ∅) ∅ i o baseRate) ∧
            ∃ (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
              (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
                (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap)
              (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
                (u : Strip (F.data aL) input output),
                u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)),
              ∀ P : OrdinaryStageFamily G φ axes F aL,
                RetainedBaseRelativeEvidence G φ F aL P
                  (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u) := by
  obtain ⟨cap, hCap, hNativeSelector⟩ := selectedWeightOrder_with_nativeBase G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro εL hε hπ
  obtain ⟨baseRate, hBaseRate, hBaseJets⟩ := exists_baseStage_ambientQuotientEndJetsCap G φ hε hπ
  obtain ⟨baseCap, hBaseCap⟩ := exists_baseModelWeightCap G φ hε hπ
  let R (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters) : Prop :=
    OriginalLocalPacket εL hε hπ rate δ F aL ∧ δ < baseCap ∧ δ < baseRate ∧
      ∃ relativeCap > (0 : ℝ), δ < relativeCap ∧ LocalRelativeChainEnergyIndexAt (F.data aL) δ
  have hOneSelection : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters), R rate δ F aL := by
    intro β hβ
    obtain ⟨κ, hκ, rate, hRate, δ, hδ, hSmall, hδκ, F, aL, hPacket, hRelative⟩ :=
      originalLocalPacket_selector_with_relativeChainEnergyIndex εL hε hπ
        (min β (min baseCap baseRate)) (lt_min hβ (lt_min hBaseCap.1 hBaseRate))
    have hδBoth : δ < min baseCap baseRate := hSmall.trans_le (min_le_right _ _)
    exact ⟨rate, hRate, δ, hδ, hSmall.trans_le (min_le_left _ _), F, aL, hPacket,
      hδBoth.trans_le (min_le_left _ _), hδBoth.trans_le (min_le_right _ _),
      κ, hκ, hδκ, hRelative⟩
  have hFields : ∀ (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily εL)
      (aL : HilbertParameters), R rate δ F aL →
        ∃ gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap ∧
          ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
            (u : Strip (F.data aL) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
    intro rate δ F aL hR
    exact originalLocalPacket_nativeFields εL hε hπ rate δ F aL hR.1
  obtain ⟨rate, hRate, δ, hδ, hδCap, F, aL, hR, hWeight, hND, hAdmissible, _⟩ :=
    hNativeSelector hε hπ R hOneSelection hFields
  obtain ⟨κ, hκ, hδκ, hRelative⟩ := hR.2.2.2
  obtain ⟨gap, hAcc, hOff⟩ := hFields rate δ F aL hR
  refine ⟨κ, hκ, baseRate, hBaseRate, rate, hRate, δ, hδ, hδCap, hR.2.2.1, hδκ,
    F, aL, hR.1, ⟨baseCap, hBaseCap, hR.2.1⟩, hRelative, hWeight, hND, hAdmissible,
    (fun P i o ↦ hBaseJets P i o), gap, hAcc, hOff, ?_⟩
  intro P
  exact registerInitialBaseProductChoiceRelativeEvidence G φ F aL P hAcc hOff hR.1 hRelative

end JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection.selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection.selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices
