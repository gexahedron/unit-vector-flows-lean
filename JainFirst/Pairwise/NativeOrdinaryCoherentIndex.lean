module

public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
public import JainFirst.Unconditional.StageGluing.Recovery.GeneralInvariants
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Assembly

/-!
# Index two for the unchanged ordinary correction family

The class identity of every regional zero gives index addition on the exact
retained ordinary sections, including the empty-stage product charts.  A
single later neck works on the complete original finite carrier.  Restricting
to that neck changes no correction, inverse, radius, frame, packet, weight
or native recovery.  These theorems apply to any supplied general family;
the coherent-family producer must pass its literal general projection.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
  JainFirst.Unconditional.StageGluing.BaseCorrection
  JainFirst.Unconditional.StageGluing.Frames
open NativeBaseStage NativeBaseStageRelativeEnergyMaslov
  NativeBaseStageRelativeRetainedPacket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentFamilyIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Every sufficiently long-neck zero of a supplied BASE pair family has
the sum of the two indices at the unchanged retained product charts.  This
uses the original supplied-zero class theorem, not an index-zero assumption
for stationary pieces or a replacement native chart for the recovery. -/
theorem eventually_base_nativeStrip_index_add
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {input middle output : BaseChord}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    {W : RetainedFrames G φ hw u v} (C : PairCorrectionFamily W) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R,
      (fderiv ℝ (Q input output (C.nativeStrip R hR)).chart.sectionMap
        (Q input output (C.nativeStrip R hR)).center).index =
      (fderiv ℝ (Q middle output u).chart.sectionMap (Q middle output u).center).index +
        (fderiv ℝ (Q input middle v).chart.sectionMap (Q input middle v).center).index := by
  filter_upwards [C.eventually_polygonClass_add] with R hClass hR
  exact base_index_add_of_polygonClass_add G φ F aL P Q hQ u v
    (C.nativeStrip R hR) (hClass hR)

/-- In particular, two original index-one base components produce a
native strip of full index two at the exact same retained product chart. -/
theorem eventually_base_nativeStrip_index_two
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {input middle output : BaseChord}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (hU : (fderiv ℝ (Q middle output u).chart.sectionMap (Q middle output u).center).index = 1)
    (hV : (fderiv ℝ (Q input middle v).chart.sectionMap (Q input middle v).center).index = 1)
    {W : RetainedFrames G φ hw u v} (C : PairCorrectionFamily W) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R,
      (fderiv ℝ (Q input output (C.nativeStrip R hR)).chart.sectionMap
        (Q input output (C.nativeStrip R hR)).center).index = 2 := by
  filter_upwards [eventually_base_nativeStrip_index_add G φ F aL P hw Q hQ u v C]
    with R hIndex hR
  simpa only [hU, hV, one_add_one_eq_two] using hIndex hR

/-- One later neck gives index addition for every member of the complete
carrier of this very family, INCLUDING the base.  The family itself and
the caller's full retained chart family `Q` remain fixed. -/
theorem exists_indexAddNeck
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        retainedIndex G φ F aL P hw Q (S.nativeStrip b R (hN.trans hR)) =
          retainedIndex G φ F aL P hw Q b.left.val +
            retainedIndex G φ F aL P hw Q b.right.val := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  exact retainedIndex_add_of_polygonClass_add G φ F aL P hw Q hQ b.left.val b.right.val
    (S.nativeStrip b R (hN.trans hR)) (h b R hR).2.1

/-- The SAME common neck works for every member whose two original
representatives have index one.  At the base the conclusion is the full
derivative of `Q.chart` at `Q.center`; elsewhere it is the full derivative
of the same retained `selectedSection`. -/
theorem exists_indexTwoNeck
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        retainedIndex G φ F aL P hw Q b.left.val = 1 →
        retainedIndex G φ F aL P hw Q b.right.val = 1 →
        retainedIndex G φ F aL P hw Q (S.nativeStrip b R (hN.trans hR)) = 2 := by
  obtain ⟨N, hN, h⟩ := exists_indexAddNeck G φ F aL P hw Q hQ S hFin
  refine ⟨N, hN, fun b R hR hU hV ↦ ?_⟩
  simpa only [hU, hV, one_add_one_eq_two] using h b R hR

/-- Original-data application.  Carrier finiteness follows from the same
packet and original stage regularity, and the relative base law is proved
for the caller's SAME retained `Q`.  The only local relative premise is
the one carried by the initial original-packet/weight selector; no new
smallness or geometric index premise is introduced in this consumer. -/
theorem exists_indexTwoNeck_of_originalLocalPacket
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        retainedIndex G φ F aL P hw Q b.left.val = 1 →
        retainedIndex G φ F aL P hw Q b.right.val = 1 →
        retainedIndex G φ F aL P hw Q (S.nativeStrip b R (hN.trans hR)) = 2 :=
  exists_indexTwoNeck G φ F aL P hw Q
    (registerRetainedBaseRelativeEvidence G φ F aL P hPacket hRelative Q) S
    (finite_allStageBrokenConfigurations G φ hPacket P hw hRegular)

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
