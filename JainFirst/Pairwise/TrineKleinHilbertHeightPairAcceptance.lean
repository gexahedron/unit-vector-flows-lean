module

public import JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
public import JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
public import JainFirst.Pairwise.TrineHeightDecayAcceptance
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Full native acceptance for one selected symmetric first-height datum

One common positive weight supplies actual end gaps and decay, stationary
full-state sections and all nonstationary quotient charts. A single Baire
parameter satisfies the original pair regularity and index parity contracts.
The selected datum retains the earlier whole-fibre energy and parity
conclusions; bounded-energy finiteness is still a separate geometric input.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 180000

local notation "Λ" => HilbertParameters
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal trine and equator branes satisfy the original compact
embedded Lagrangian validity predicate. -/
theorem trineArcBrane_valid (side : Bool) :
    (B side).Valid ambientForm_nondegenerate :=
  ⟨trineArcBrane_isManifold side, trineArcBrane_lagrangian side,
    trineArcBrane_isCompact side⟩

/-- At each weight in an interval fixed before the compatible family,
a residual set of its actual parameters satisfies full native pair
regularity and full index parity on the same datum and weight. -/
theorem exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (F : TrineKleinHilbertHeightFamily ε)
      (δ : ℝ), 0 < δ → δ < γ →
      ∀ᶠ a in residual Λ,
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (B false) (B true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (B false) (B true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          ∀ (input output : HamiltonianChord (F.data a)
            (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
            (∀ _q : IsolatedStrip input output,
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
            (∀ q r : IsolatedStrip input output,
              q.val.energy = r.val.energy ∧
                NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
            ((∀ energyBound : ℝ,
                {q : IsolatedStrip input output | q.val.energy ≤ energyBound}.Finite) →
              Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_parity_energy_degree ε hε hπ
  obtain ⟨κQ, hκQ, hCharts⟩ :=
    exists_prescribedHeight_family_uniform_realizedStripChart_of_regular ε hε hπ
  obtain ⟨κS, hκS, hStationary⟩ :=
    exists_trineHeight_uniform_stationaryRegularity_of_locallyRound ε hε hπ
  obtain ⟨κE, hκE, hEnds⟩ :=
    exists_trineHeight_uniform_chordDecayAcceptance_of_locallyRound ε hε hπ
  obtain ⟨κP, hκP, hParity⟩ :=
    exists_prescribedHeight_family_uniform_indexParityAcceptance ε hε hπ
  refine ⟨min γ (min κQ (min κS (min κE κP))),
    lt_min hγ (lt_min hκQ (lt_min hκS (lt_min hκE hκP))), fun F δ hδ hδγ ↦ ?_⟩
  have hδQ : δ < κQ :=
    hδγ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδS : δ < κS :=
    hδγ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδE : δ < κE :=
    hδγ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδP : δ < κP :=
    hδγ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  filter_upwards [hSelect F δ hδ (hδγ.trans_le (min_le_left _ _))] with a ha
  obtain ⟨gap, hGap, hDecay⟩ := hEnds δ hδ hδE (F.data a) (F.height a) (F.roundEnds a)
  have hPair : PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
      (B false) (B true) 4 δ (chordFlow (F.data a) 0) gap := by
    refine ⟨?_, hδ, trineArcBrane_valid false, trineArcBrane_valid true,
      trineArcBrane_support false, trineArcBrane_support true,
      prescribedHeight_nativeNondegenerate (F.data a) ε (F.height a) hε hπ,
      hGap, hDecay, ?_, ?_⟩
    · norm_num [NativeInterface.AdmissibleExponent]
    · intro input output q
      refine Quotient.inductionOn q ?_
      rintro ⟨u, hu⟩
      obtain ⟨r⟩ := ha.1 input output u hu
      exact hCharts (F.data a) (F.height a) (F.roundEnds a) δ hδ hδQ input output u hu r
    · intro input output u hu
      obtain ⟨c, hReal, hCore, hMap, hZero, hFD, _, hFred, hSurj, hIndex⟩ :=
        hStationary (F.data a) (F.height a) (F.roundEnds a) δ hδ hδS input output u hu
      exact ⟨c, hReal, 0, hCore, hMap, hZero, hFD, hFred, hSurj, hIndex⟩
  exact ⟨gap, hPair, hParity (F.data a) (F.height a) (F.roundEnds a) δ hδ hδP, ha⟩

/-- One actual symmetric compatible datum satisfies both original native
acceptance predicates at an arbitrarily small positive weight. No analytic
regularity, open-image, quotient-chart or genericity premise is supplied. -/
theorem exists_trineKleinHilbertHeight_pairRegularityAcceptance
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : Λ),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (B false) (B true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (B false) (B true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          ∀ (input output : HamiltonianChord (F.data a)
            (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
            (∀ _q : IsolatedStrip input output,
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
            (∀ q r : IsolatedStrip input output,
              q.val.energy = r.val.energy ∧
                NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
            ((∀ energyBound : ℝ,
                {q : IsolatedStrip input output | q.val.energy ≤ energyBound}.Finite) →
              Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance ε hε hπ
  let δ := min β γ / 2
  have hδ : 0 < δ := half_pos (lt_min hβ hγ)
  have hδβ : δ < β := (half_lt_self (lt_min hβ hγ)).trans_le (min_le_left _ _)
  have hδγ : δ < γ := (half_lt_self (lt_min hβ hγ)).trans_le (min_le_right _ _)
  obtain ⟨F⟩ := exists_trineKleinHilbertHeightFamily ε hε hπ
  obtain ⟨a, ha⟩ := (dense_of_mem_residual (hSelect F δ hδ hδγ)).nonempty
  exact ⟨δ, hδ, hδβ, F, a, ha⟩

end JainFirst.Pairwise.TrineAmbient
