module

public import JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing

/-! The exact complete conclusion of the original whole local selector.
The original fields are named once for the one-initial-choice consumer fit. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights NativeTrineWeights
open TrineAmbient JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance baseStageOriginalPacketExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- EXACTLY the whole original source-gluing packet after its selected F/a.
No parity, count, energy, source-gluing or coefficient conclusion is dropped. -/
def OriginalLocalPacket (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters) : Prop :=
  ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
    PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
    PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
      (trineHeightChordDegree ε hε hπ (F.height a)) ∧
    (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
      (u : Strip (F.data a) input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
    TrineHeightIsolatedRegularity (D := F.data a) δ ∧
    TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
    (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
      Finite (IsolatedStrip input output)) ∧
    (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
      Finite (IsolatedStrip input output)) ∧
    (∀ (other bit : Bool)
      (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
        (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
        q.val.energy = Real.pi) ∧
    (∀ (other b c : Bool),
      Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
        (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
    (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
      IsolatedStrip input output →
        trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
          trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
    Nonempty (TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate) ∧
    ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
        (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
      letI := rigid
      ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
        (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
        nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
          nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
        ∀ (input output : HamiltonianChord (F.data a)
            (nativeLabels false) (nativeLabels true)),
          (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0

/-- The existing original selector supplies this exact whole property below
any prescribed positive initial cap. -/
theorem originalLocalPacket_selector (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (β : ℝ) (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F a := by
  exact exists_trineKleinHilbertHeight_accepted_whole_sourceGluing ε hε hπ hβ

/-- Project only the existing local regularity fields, while the consumer
retains the entire same OriginalLocalPacket witness. -/
theorem originalLocalPacket_nativeFields (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (h : OriginalLocalPacket ε hε hπ rate δ F a) :
    ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
      PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
        (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
      ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (u : Strip (F.data a) input output),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
  obtain ⟨gap,hAcc,_,hOff,_⟩ := h
  exact ⟨gap,hAcc,hOff⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.OriginalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.OriginalLocalPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_selector

/-- info: 'JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_nativeFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_nativeFields
