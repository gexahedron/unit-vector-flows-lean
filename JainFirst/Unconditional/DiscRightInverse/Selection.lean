module

public import JainFirst.Unconditional.DiscRightInverse.BaseNodal
public import JainFirst.Unconditional.DiscRightInverse.TrineNodal
public import JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

/-!
# The nodal inverses of the whole scope at the published initial selection (lane
`disc_right_inverse`, part 2, D7 / (T5))

On the data selected ONCE by the published initial ordinary weight selection
`selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`
(`JainFirst/Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean`): the local trine datum
`S = F.data aL`, the weight `δ`, the original local packet, the pair acceptance `hAcc`, the
off-center regularity `hOff`, and for every member `P` the one retained base product choice
`retainedBaseProductChoice G φ F aL P hAcc hOff` with its registered relative evidence,
`selectedWeightOrder_nodalInverses` gives, at every scale `0 < εL < π`:

* for `S`: one disc chart per face of the complete carrier `TrineFaceCarrier F aL`, chosen before the
  nodes, and for every node assignment a family of `TrineNodalFaceInverse` on these charts with one
  constant bounding `N.nodal.bound` and `‖R‖`;
* for the base stage `P(∅)` of every member: the same with `BaseNodalFaceInverse` over
  `OrdinaryFaceCarrier P ∅`;
* for every proper stage `s ≠ ∅` of every member: the same with the part-1 `NodalFaceInverse`
  (`exists_fixed_charts_common_bound`).

No hypothesis beyond the selection's own (the generic height axes).
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.DiscResidual JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local instance selectionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "J₀" => potentialProductStructure (Dart E)

set_option maxHeartbeats 12000000 in
/-- **(T5) The nodal inverses of the whole scope at the published initial selection.** -/
theorem selectedWeightOrder_nodalInverses (axes : Dart E → Vec3)
    (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
        ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          OriginalLocalPacket εL hε hπ rate δ F aL ∧
          LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
          ∃ (hW : ∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ)
            (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
            (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
              (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
            (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
              (u : Strip (F.data aL) input output),
              u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
            (hQ : ∀ P : OrdinaryStageFamily G φ axes F aL,
              RetainedBaseRelativeEvidence G φ F aL P
                (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u)),
            -- the local trine datum `S`
            (∃ chart : ∀ c : TrineFaceCarrier F aL, TrineFaceChart F aL c.2.2,
              ∀ node : TrineFaceCarrier F aL → ℝ,
                ∃ (C : ℝ) (data : ∀ c : TrineFaceCarrier F aL,
                    TrineNodalFaceInverse hAcc c.1 c.2.1 c.2.2 (node c)),
                  0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
                    (data c).nodal.inverseNorm ≤ C) ∧
            -- the base stage of every member
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              ∃ chart : ∀ c : OrdinaryFaceCarrier P ∅,
                  DiscFaceChart (faceBrane G φ ∅ c.2.1) J₀ c.2.2 discExponent,
                ∀ node : OrdinaryFaceCarrier P ∅ → ℝ,
                  ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P ∅,
                      BaseNodalFaceInverse G φ P
                        (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u)
                        (hQ P) c.1 c.2.1 c.2.2 (node c)),
                    0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
                      (data c).nodal.inverseNorm ≤ C) ∧
            -- every proper stage of every member
            (∀ (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) (hs : s ≠ ∅),
              ∃ chart : ∀ c : OrdinaryFaceCarrier P s,
                  DiscFaceChart (faceBrane G φ s c.2.1) J₀ c.2.2 discExponent,
                ∀ node : OrdinaryFaceCarrier P s → ℝ,
                  ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
                      NodalFaceInverse G φ P (hW P) hs c.1 c.2.1 c.2.2 (node c)),
                    0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
                      (data c).inverseNorm ≤ C) := by
  obtain ⟨cap, hCap, hSel⟩ :=
    selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices G φ axes ha
  refine ⟨cap, hCap, fun {εL} hε hπ ↦ ?_⟩
  obtain ⟨-, -, -, -, rate, hRate, δ, hδ, hδCap, -, -, F, aL, hPacket, -, hRel, hW, -, -, -,
    gap, hAcc, hOff, hQ⟩ := hSel hε hπ
  refine ⟨rate, hRate, δ, hδ, hδCap, F, aL, hPacket, hRel, hW, gap, hAcc, hOff, hQ, ?_, ?_, ?_⟩
  · exact exists_fixed_charts_common_bound_trine_of_scale hAcc hε hπ
  · intro P
    exact exists_fixed_charts_common_bound_base G φ P _ (hQ P)
  · intro P s hs
    exact exists_fixed_charts_common_bound G φ P (hW P) hs

end JainFirst.Unconditional.DiscRightInverse
