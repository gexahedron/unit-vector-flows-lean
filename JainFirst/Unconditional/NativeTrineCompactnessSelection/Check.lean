module

public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers

/-!
# Independent check against the original retained selector

The original selector's explicit output is reproduced below, with the three
additional smallness inequalities. This verifies that no original packet,
proper-stage, base-chart or derivative-index conclusion was hidden or lost
when packaging the new selection. All witnesses come from one record.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCompactnessSelection.Check

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise GraphCoefficients TrineAmbient
open OrdinaryStage SelectedWeight
open NativeBaseStage NativeBaseStageRetained NativeBaseStageLimiting
open NativeBaseStageRelativeEnergyMaslov

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem original_retained_selector_with_three_caps
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (β : ℝ), 0 < β →
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧ δ < β ∧
          δ < selectedChainCap ε hε hπ ∧ δ < concentrationCap ε hε hπ ∧
          δ < relativeChainCap ε hε hπ ∧
          ∃ (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters),
            OriginalLocalPacket ε hε hπ rate δ F aL ∧
            ∃ S : LocalIndexSystem (F.data aL) δ,
              LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
              (∃ baseCap, BaseModelWeightCap G φ ε baseCap ∧ δ < baseCap) ∧
              (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
              (∀ P : OrdinaryStageFamily G φ axes F aL,
                NondegeneratePair
                  (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                  (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                  (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                  (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅)
                  (chordFlow (P.data ∅) 0)) ∧
              BaseStageNativeAdmissible G φ axes F aL δ ∧
              (∀ (P : OrdinaryStageFamily G φ axes F aL)
                (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
                  C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
                    (nativeStageBrane ∅) ∧
                  ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
                    HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
                    Surjective (fderiv ℝ C.sectionMap b)) ∧
              ∃ (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
                (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
                  (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
                (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
                  (u : Strip (F.data aL) input output),
                  u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)),
                ∀ (P : OrdinaryStageFamily G φ axes F aL)
                  (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                  baseIndex G φ P S u =
                    let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
                    (fderiv ℝ Q.chart.sectionMap Q.center).index := by
  obtain ⟨cap, hCap, select⟩ := exists_retainedSelection G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro ε hε hπ β hβ
  obtain ⟨K⟩ := select hε hπ β hβ
  exact ⟨K.rate, K.rate_pos, K.weight, K.weight_pos, K.weight_height,
    K.weight_external,
    K.weight_compactness.trans_le (compactnessCap_le_selectedChainCap ε hε hπ),
    K.weight_compactness.trans_le (compactnessCap_le_concentrationCap ε hε hπ),
    K.weight_compactness.trans_le (compactnessCap_le_relativeChainCap ε hε hπ),
    K.family, K.parameter, K.packet, K.localSystem, K.relative, K.baseBound,
    K.stageWeights, K.baseNondegenerate, K.baseAdmissible, K.baseCharts,
    K.gap, K.acceptance, K.offCenter, K.baseIndex⟩

end JainFirst.Unconditional.NativeTrineCompactnessSelection.Check

/-- info: 'JainFirst.Unconditional.NativeTrineCompactnessSelection.Check.original_retained_selector_with_three_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeTrineCompactnessSelection.Check.original_retained_selector_with_three_caps
