module

public import JainFirst.Unconditional.DiscFaceIndex.SmoothingBaseIndex
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingTrineIndex
public import JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

/-!
# Disc-face class ⇒ index two at the one initial ordinary selection

The hypotheses of the base-stage and trine class ⇒ index theorems
(`SmoothingBaseIndex.lean`, `SmoothingTrineIndex.lean`) are discharged on the SAME data selected
once by the published initial ordinary weight selection
`selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`
(`Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean`, Formalized action
`local-index-gluing--base-stage`): one local trine datum `S = F.data aL`, one weight `δ` (with
`StageWeight` for every member), its original local packet, its local relative-chain law and the
one retained base product choice `Q P = retainedBaseProductChoice G φ F aL P hAcc hOff` of every
member `P` with its registered relative evidence.

At these data, for every same-ended strip with the class of a disc face (the stationary class plus
the attached Maslov-two disc class):
* trine faces of `S`: retained full native index two (`TrineNativeIndexTwo g δ`);
* every member `P`, every stage `s` (the empty stage included), both sides: `retainedIndex = 2`
  on the retained charts (selected sections for `s ≠ ∅`, `Q P` at `∅`).
No hypothesis beyond the selection's own (`GenericHeightAxes`, `0 < εL < π`).
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
  JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
  JainFirst.Pairwise.NativeOrdinaryCoherentIndex JainFirst.NativeDiscFacePreglue
  JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "𝔛" => TopCat.of (Dart E → UnitSphere)
local notation "K" s:max => stripLabels G.vertexConstraint (edgeStage s)

local instance smoothingSelectedIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Disc-face class ⇒ index two, at the one initial ordinary selection.** The same selected
`F, aL, δ`, packet, relative law and retained base product choice serve the trine datum
`S = F.data aL` and every stage of every member, both sides. -/
theorem selectedWeightOrder_discFaceClass_indexTwo
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
        ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters),
          OriginalLocalPacket εL hε hπ rate δ F aL ∧
          LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
          (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
          ∃ (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
            (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
              (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
            (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
              (u : Strip (F.data aL) input output),
              u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)),
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              RetainedBaseRelativeEvidence G φ F aL P
                (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u)) ∧
            (∀ (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
              (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x),
              g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
                (trineNativeBoundaryClosedClass side b.1.val).val →
              TrineNativeIndexTwo g δ) ∧
            (∀ (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (s : Finset E)
              (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z)
              (g : Strip (P.data s) z z),
              g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
                PolygonClass.disc (X := 𝔛) (K s) false a.1.val →
              retainedIndex G φ F aL P hw
                (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u) g = 2) ∧
            (∀ (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (s : Finset E)
              (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z)
              (g : Strip (P.data s) z z),
              g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
                PolygonClass.disc (X := 𝔛) (K s) true a.1.val →
              retainedIndex G φ F aL P hw
                (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u) g = 2) := by
  obtain ⟨cap, hCap, hSel⟩ :=
    selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices G φ axes ha
  refine ⟨cap, hCap, fun {εL} hε hπ ↦ ?_⟩
  obtain ⟨_, _, _, _, rate, hRate, δ, hδ, hδCap, _, _, F, aL, hPacket, _, hRel, hWeight, _, _, _,
    gap, hAcc, hOff, hEvidence⟩ := hSel hε hπ
  refine ⟨rate, hRate, δ, hδ, hδCap, F, aL, hPacket, hRel, hWeight, gap, hAcc, hOff, hEvidence,
    ?_, ?_, ?_⟩
  · intro x side b g hg
    exact trineFace_nativeIndexTwo_of_class hε hπ hAcc hRel b g hg
  · intro P hw s z a g hg
    exact retainedIndex_eq_two_of_lowerClass G φ hw _ (hEvidence P) z a g hg
  · intro P hw s z a g hg
    exact retainedIndex_eq_two_of_upperClass G φ hw _ (hEvidence P) z a g hg

end JainFirst.Unconditional.DiscFaceIndex
