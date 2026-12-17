module

public import JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite
public import JainFirst.Pairwise.TrineHeightWholeFibreFinite
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# One accepted datum with finite entire isolated fibres

The same original symmetric accepted datum and arbitrarily small positive
weight have finite whole isolated-strip carriers in both label conventions.
Cross-circle isolated strips retain their exact energy π. Finiteness is a
conclusion of the actual regular selection, not an additional hypothesis.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights NativeTrineWeights
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected original datum satisfies full pair acceptance and has
finite entire isolated fibres, simultaneously with the actual chain index
identity and exact cross-circle energy. No energy cutoff is imposed. -/
theorem exists_trineKleinHilbertHeight_accepted_whole_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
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
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) := by
  obtain ⟨κG, hκG, hGlobal⟩ :=
    exists_trineHeight_family_uniform_isolated_finite ε hε hπ
  obtain ⟨κN, hκN, hNative⟩ :=
    exists_nativeHeight_family_uniform_isolated_finite ε hε hπ
  obtain ⟨δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
      hAdd, _, _, hEnergy, hCross⟩ :=
    exists_trineKleinHilbertHeight_accepted_crossCircle_finite ε hε hπ
      (lt_min hβ (lt_min hκG hκN))
  have hδAll := hSmall.trans_le (min_le_right β (min κG κN))
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), F, a, gap,
    hPair, hParity, hRegular, hIsolated, hAdd,
    hGlobal (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hδAll.trans_le (min_le_left _ _)) hRegular,
    hNative (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hδAll.trans_le (min_le_right _ _)) hRegular, hEnergy, hCross⟩

end JainFirst.Pairwise.TrineAmbient
