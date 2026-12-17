module

public import JainFirst.Pairwise.TrineHeightCrossCircleFinite
public import JainFirst.Pairwise.TrineKleinHilbertHeightSubdiscFinite
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# One accepted datum with finite whole cross-circle fibres

The original symmetric accepted datum retains all subdisc conclusions and
has finite entire isolated fibres between different clean circles. Their
nonempty fibres have exact energy `π`. Every conclusion uses the same
datum and the same arbitrarily small positive weight.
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

/-- Full original acceptance, original subdisc finiteness and whole
cross-circle finiteness are simultaneous conclusions of one actual
symmetric datum selection. No energy bound is imposed on the latter
whole fibres; their exact energy is derived from the index. -/
theorem exists_trineKleinHilbertHeight_accepted_crossCircle_finite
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
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (A : ℝ), A < 2 * Real.pi →
              {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true))
            (A : ℝ), A < 2 * Real.pi →
              {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) := by
  obtain ⟨κ, hκ, hCross⟩ :=
    exists_nativeHeight_family_uniform_crossCircle_energy_finite ε hε hπ
  obtain ⟨δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
      hAdd, hGlobal, hNative⟩ :=
    exists_trineKleinHilbertHeight_accepted_subdisc_finite ε hε hπ (lt_min hβ hκ)
  have hActualCross := hCross (F.data a) (F.height a) (F.roundEnds a)
    (F.antipode a) (F.swap a) δ hδ (hSmall.trans_le (min_le_right _ _)) hRegular
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), F, a, gap, hPair, hParity,
    hRegular, hIsolated, hAdd, hGlobal, hNative, hActualCross⟩

end JainFirst.Pairwise.TrineAmbient
