module

public import JainFirst.Unconditional.RootedBoundaryExhaustion.Main
public import JainFirst.Pairwise.NativeAllStageRetainedConservation
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips

/-!
# One original selector, the same packet, all required unary scopes

Invoke the common selector once, preserving its original outer graph/base
conclusions and index calibration. The ordinary member is chosen once at
that already selected family, parameter and weight. Its exact original
base product is used in the classification. No second packet or weight,
no replacement source representative and no limit producer are inputs.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RootedBoundaryExhaustion.Check

open Floer Floer.V4 NativeInterface.V2 Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open _root_.JainFirst.Pairwise.NativeBaseStage
open _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeBaseStageLimiting
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open _root_.JainFirst.Pairwise.NativeAllStageRetainedConservation
open NativeInteriorCharts Extraction OrdinaryStage SelectedWeight StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected all-scope anchored G3-X action. Every initial packet and
base witness is preserved; local-S and every ordinary stage, including
empty, classify the GIVEN boundary quotient of the actual admissible
source. The generic regularity choice changes only permitted ordinary
height stages, at the same F/aL/δ, and is never repeated later. -/
theorem selected_packet_anchored_given_boundary
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hεL : 0 < εL) (hπL : εL < Real.pi) (β : ℝ), 0 < β →
        ∃ (rate : ℝ) (_hRate : 0 < rate) (δ : ℝ) (_hδ : 0 < δ), δ < cap ∧ δ < β ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
            (_hPacket : OriginalLocalPacket εL hεL hπL rate δ F aL)
            (S : LocalIndexSystem (F.data aL) δ)
            (_hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ),
              (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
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
                (∀ (P : OrdinaryStageFamily G φ axes F aL)
                  (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
                  baseIndex G φ P S u =
                    let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
                    (fderiv ℝ Q.chart.sectionMap Q.center).index) ∧
                AnchoredUnaryBoundaryExhaustion (NativeRetainedUnaryGeometry.Trine.geometry F aL)
                  NativeRetainedUnaryGeometry.Trine.boundaryStructure
                  NativeRetainedUnaryGeometry.Trine.boundaryMaslov
                  (NativeRetainedUnaryGeometry.Trine.componentStable F aL)
                  (DiscFaceBuildings.trineDiscFaceBuilding F aL) false true ∧
                ∀ P₀ : OrdinaryStageFamily G φ axes F aL,
                  ∃ P : OrdinaryStageFamily G φ axes F aL,
                    (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
                    (∀ hw : StageWeight G φ P δ, AllStripsRegular G φ P hw) ∧
                    ∀ s : Finset E,
                      AnchoredUnaryBoundaryExhaustion (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
                        (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
                        (NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ)
                        (NativeRetainedUnaryGeometry.Stage.componentStable G φ P s)
                        (DiscFaceBuildings.stageDiscFaceBuilding G φ P s) none (some s) := by
  obtain ⟨cap, hCap, hSelect⟩ :=
    selectedWeightOrder_with_originalPacket_retainedIndex G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro εL hεL hπL β hβ
  obtain ⟨rate, hRate, δ, hδ, hδCap, hδβ, F, aL, hPacket, S,
      hRelative, hBase, hWeight, hND, hNative, hBaseRegular, gap, hAcc, hOff, hCalibration⟩ :=
    hSelect hεL hπL β hβ
  refine ⟨rate, hRate, δ, hδ, hδCap, hδβ, F, aL, hPacket, S, hRelative,
    hBase, hWeight, hND, hNative, hBaseRegular, gap, hAcc, hOff, hCalibration, ?_, ?_⟩
  · intro input output B u lim hadm h hEdge
    exact trine_anchored_given_boundary_is_face hεL hπL F aL hPacket hRelative u hadm h hEdge
  · intro P₀
    obtain ⟨P, hP, hAll⟩ := mixedRegularityAll G φ axes ha F aL δ hWeight P₀
    refine ⟨P, hP, hAll, ?_⟩
    intro s input output B u lim hadm h hEdge
    obtain ⟨baseCap, hBaseCap, hδBase⟩ := hBase
    let hw := hWeight P
    let Q := fun i o (v : Strip (P.data ∅) i o) ↦
      retainedBaseProductChoice G φ F aL P hAcc hOff i o v
    have hQ : RetainedBaseRelativeEvidence G φ F aL P Q :=
      registerInitialBaseProductChoiceRelativeEvidence G φ F aL P hAcc hOff hPacket hRelative
    have hRegular : RetainedRegular G φ P hw :=
      fun s hs i o v _hn ↦ hAll hw s hs i o v
    exact ordinary_anchored_given_boundary_is_face G φ P hw hRegular hPacket hRelative
      hBaseCap hδBase Q hQ u hadm h hEdge

end JainFirst.Unconditional.RootedBoundaryExhaustion.Check
