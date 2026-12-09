module

public import JainFirst.Pairwise.TrineHeightSubdiscCompactness
public import JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# One accepted symmetric datum with finite subdisc fibres

The actual compatible Hilbert family supplies one symmetric prescribed-height
datum at an arbitrarily small positive weight. Its original pair acceptance,
actual chain-index additivity, and finite isolated energy sublevels all use
that same datum and weight. Both original label conventions are retained.
Regularity, additivity, and finiteness are conclusions of the construction.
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

/-- Full original native acceptance, actual signed-class index additivity,
and both original isolated sublevel finiteness conclusions are constructed
on one symmetric datum at one weight below any prescribed positive bound.
The only energy restriction is that the sublevel bound be below `2π`. -/
theorem exists_trineKleinHilbertHeight_accepted_subdisc_finite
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
              {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite) := by
  obtain ⟨κA, hκA, hAdd⟩ :=
    exists_trineHeight_family_uniform_actual_signedIndex_additivity ε hε hπ
  obtain ⟨κC, hκC, hCompact⟩ :=
    exists_trineHeight_family_uniform_subdisc_compactness ε hε hπ
  obtain ⟨δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated, _⟩ :=
    exists_trineKleinHilbertHeight_pairRegularityAcceptance ε hε hπ
      (lt_min hβ (lt_min hκA hκC))
  have hRest : δ < min κA κC := hSmall.trans_le (min_le_right _ _)
  have hδA : δ < κA := hRest.trans_le (min_le_left _ _)
  have hδC : δ < κC := hRest.trans_le (min_le_right _ _)
  have hActualAdd := hAdd (F.data a) (F.height a) (F.roundEnds a) δ hδ hδA
  have hActualCompact :=
    hCompact (F.data a) (F.height a) (F.roundEnds a) δ hδ hδC hRegular
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), F, a, gap,
    hPair, hParity, hRegular, hIsolated, hActualAdd, hActualCompact.2.1, hActualCompact.2.2⟩

end JainFirst.Pairwise.TrineAmbient
