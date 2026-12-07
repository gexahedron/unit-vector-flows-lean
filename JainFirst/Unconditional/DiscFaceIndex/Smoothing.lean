module

public import JainFirst.Unconditional.DiscFaceIndex.SmoothingOrdinary
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingTrine
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingSelectedIndex

/-!
# Every genuine native smoothing of a required disc face has retained index two

Action `local-index-gluing--disc-face-index`, lane `disc_face_index/smoothing`, the whole scope at
once. The notions and the per-face statements are in `SmoothingOrdinary.lean`
(`IsOrdinaryDiscFaceSmoothing`, `OrdinaryDiscFaceSmoothingIndexTwo` for `s ≠ ∅` with no hypothesis
beyond `StageWeight`, `OrdinaryDiscFaceSmoothingRetainedIndexTwo` for every stage,
`BaseDiscFaceSmoothingIndexTwo` for `∅`) and `SmoothingTrine.lean` (`IsTrineDiscFaceSmoothing`,
`TrineDiscFaceSmoothingIndexTwo` for `Q = S`).

`selectedWeightOrder_discFaceSmoothing_indexTwo` states them on the SAME data selected once by the
published initial ordinary weight selection
`selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`: the local trine datum
`S = F.data aL`, the weight `δ`, the original local packet, the local relative-chain law, and for
every member `P` the one retained base product choice `Q P` with its registered relative evidence.
For every face of `S` and of every stage `s` of every member (the empty stage included), both sides,
every chord, every element of the Maslov-two evaluation fibre and every node, every genuine native
smoothing of size `< r` at a scale `ε < ε₁` (constants chosen per face and node, before the scale and
the strip) has retained full index two. No hypothesis beyond the selection's own.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
  JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
  JainFirst.Pairwise.NativeOrdinaryCoherentIndex JainFirst.NativeDiscFacePreglue
  JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance smoothingFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Every genuine native smoothing of every required disc face has retained full index two, at
the one initial ordinary selection.** Faces of the local trine datum `S = F.data aL`
(`TrineDiscFaceSmoothingIndexTwo`) and of every stage of every member, the empty stage included
(`OrdinaryDiscFaceSmoothingRetainedIndexTwo` on the retained base choice `Q P`); both sides, every
chord, every fibre element, every node. -/
theorem selectedWeightOrder_discFaceSmoothing_indexTwo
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
              (b : TrineFaceFibre F aL x side) (node : ℝ),
              TrineDiscFaceSmoothingIndexTwo b node δ) ∧
            (∀ (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (s : Finset E)
              (z : mixedStageChord G (P.data s) s) (side : Bool)
              (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ),
              OrdinaryDiscFaceSmoothingRetainedIndexTwo G φ hw
                (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u) a node) := by
  obtain ⟨cap, hCap, hSel⟩ := selectedWeightOrder_discFaceClass_indexTwo G φ axes ha
  refine ⟨cap, hCap, fun {εL} hε hπ ↦ ?_⟩
  obtain ⟨rate, hRate, δ, hδ, hδCap, F, aL, hPacket, hRel, hWeight, gap, hAcc, hOff, hEvidence,
    _, _, _⟩ := hSel hε hπ
  refine ⟨rate, hRate, δ, hδ, hδCap, F, aL, hPacket, hRel, hWeight, gap, hAcc, hOff, hEvidence,
    ?_, ?_⟩
  · intro x side b node
    exact trineDiscFaceSmoothingIndexTwo hε hπ hAcc hRel b node
  · intro P hw s z side a node
    exact ordinaryDiscFaceSmoothingRetainedIndexTwo G φ hw _ (hEvidence P) a node

end JainFirst.Unconditional.DiscFaceIndex
