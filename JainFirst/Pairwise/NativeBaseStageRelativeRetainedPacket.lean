module

public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedProduct
public import JainFirst.Pairwise.NativeBaseStageRetainedProductNativeIndex

/-!
# Original-packet relative indices for the common retained product

The caller's one original regular product family is used unchanged.
Its moving factors use their retained canonical spatial model and the
original pair's end-gap Fredholm theorem. The stationary factors retain
their original accepted derivative, whose index agrees with the certified
native witness by the same two-copy relative-chain theorem. Neither
attachment chooses a new product chart, local chart, datum or weight.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

open Floer Floer.V4 GraphCoefficients NativeInterface.V2 TrineAmbient TrineReindex
open Unconditional.OrdinaryStage NativeBaseStage NativeSelectedStageChain
open NativeBaseStageRelativeEnergyMaslov NativeBaseStageRelativeRetainedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedPacketExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {rate δ : ℝ}

local notation "D" => (F.data aL)
local notation "Chord" => mixedStageChord G (P.data ∅) ∅
local notation "bs" => localBaseStrip G φ F aL P
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- The actual index of every exact factor in the caller's retained
product is realized by a certified native section at the same weight.
In particular no new native existence cap is needed in this consumer. -/
theorem retainedProductChoice_nativeIndices_of_originalLocalPacket
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : Chord} {u : Strip (P.data ∅) i o} (Q : Choice i o u) :
    ∀ v, NativeIndexAtRetainedFactor (bs v u) (Q.localChart v) (Q.localCenter v) := by
  obtain ⟨_, hAcc, _⟩ := originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  intro v
  by_cases hv : (bs v u).Nonstationary
  · exact Q.moving_nativeIndex_of_pairAcceptance hAcc v hv
  · let w := bs v u
    have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
        (stripMap (trineSpatialIndexedMap w.map)) Floer.closedStrip :=
      contMDiff_toPi.comp_contMDiffOn w.smooth
    obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap w.map) hSmooth
    obtain ⟨n, hNative⟩ := trineHeight_actualIndex_of_pairAcceptance
      P.local_pos P.local_lt_pi F aL hAcc w T hCert
    exact nativeIndexAtRetainedFactor_of_stationary w hv (Q.localChart v) (Q.localCenter v)
      (Q.localModel v) hRelative T hCert hNative

/-- Exact full Fredholm derivatives and source-minus-chain Fredholm index
formula on the named common charts. The supplied Q can simultaneously be
projected to ordinary base regularity and passed to the isolation consumer.
It is fixed before the source and chain are given. -/
theorem retainedProductChoices_relativeIndices_of_originalLocalPacket
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    (Q : ∀ (i o : Chord) (u : Strip (P.data ∅) i o), Choice i o u) :
    (∀ (i o : Chord) (u : Strip (P.data ∅) i o),
      (fderiv ℝ (Q i o u).chart.sectionMap (Q i o u).center).IsFredholm) ∧
    ∀ (input output : Chord) (source : Strip (P.data ∅) input output) (N : ℕ)
      (inputs outputs : Fin (N + 1) → Chord)
      (u : ∀ i, Strip (P.data ∅) (inputs i) (outputs i))
      (hOut : output = outputs 0)
      (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
      (hIn : inputs (Fin.last N) = input),
      (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index -
        ∑ i, (fderiv ℝ (Q (inputs i) (outputs i) (u i)).chart.sectionMap
          (Q (inputs i) (outputs i) (u i)).center).index =
        mixedStageClosedDeterminantMaslov G φ
          (stageClosedDifference G source inputs outputs u hOut hMatch hIn) := by
  have hLocal (i o : Chord) (u : Strip (P.data ∅) i o) :=
    retainedProductChoice_nativeIndices_of_originalLocalPacket G φ F aL P hPacket hRelative (Q i o u)
  exact ⟨fun i o u ↦ (retainedProductChoice_fredholm_index G φ F aL P (Q i o u) (hLocal i o u)).1,
    fun _ _ source _ inputs outputs u hOut hMatch hIn ↦
      retainedProductChoices_index_sub_sum_eq_maslov G φ F aL P hRelative Q hLocal
        source inputs outputs u hOut hMatch hIn⟩

end JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.retainedProductChoice_nativeIndices_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.retainedProductChoice_nativeIndices_of_originalLocalPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.retainedProductChoices_relativeIndices_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.retainedProductChoices_relativeIndices_of_originalLocalPacket
