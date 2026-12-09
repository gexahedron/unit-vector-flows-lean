module

public import JainFirst.Unconditional.NativeGivenDiscBoundaryWeights.Core
public import JainFirst.Unconditional.NativeGivenDiscBoundaryWeights.Characters
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
import all JainFirst.Floer.StripTopologyCore

/-! Original given-disc boundary weights at every ordinary stage, including
its empty stage, on the very same retained chart family and source sequence. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeGivenDiscBoundaryWeights

open JainFirst.Unconditional.Extraction

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Pairwise.NativeOrdinaryCoherentIndex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Unconditional.DesignatedDiscLimitClassification
open JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

local instance stageDiscWeightFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {K V E : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ)
  {ε rate δ cap : ℝ} {axes : Dart E → Vec3} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "JJ" => Stage.boundaryStructure (E := E)

omit [DecidableEq V] in
/-- Read the original stage coefficient on an actual source configuration. -/
theorem stage_source_coefficient {s : Finset E}
    {input output : mixedStageChord G (P.data s) s}
    (u : (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output) :
    nativeClassCoefficient (stageRetainedClassCharacter G φ f)
      ((Stage.geometry G φ P s).configurationClass ![none,some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u) =
      (stageStripWeight G φ f (Stage.toStrip G φ P s input output u).val : K) := by
  let v := Stage.toStrip G φ P s input output u
  let q := stripPoint (P.data s) input output v
  have hQClass := nativeUnaryStripOrbitClass_stripPoint
    (D := Stage.geometry G φ P s) (a := none) (b := some s)
    (input := input) (output := output) v
  have hUClass : (Stage.geometry G φ P s).configurationClass ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u =
      nativeUnaryStripOrbitClass (D := Stage.geometry G φ P s) (a := none) (b := some s) q :=
    (Stage.readback G φ P s input output u).2.2.1.trans
      ((Stage.class_transport G φ P s v.val).trans hQClass.symm)
  calc
    _ = nativeClassCoefficient (stageRetainedClassCharacter G φ f)
        (nativeUnaryStripOrbitClass (D := Stage.geometry G φ P s) (a := none) (b := some s) q) :=
      congrArg (nativeClassCoefficient (stageRetainedClassCharacter G φ f)) hUClass
    _ = (stripWeight f (stageExponent G φ s q.polygonClass) : K) :=
      stageRetainedClassCharacter_orbit G φ f P s q
    _ = _ := rfl

/-- The weight statement on this exact principal, disc, class and node.
The original brane is evaluated on `d.val.relClass`; no marked-disc or face
replacement is involved. The actual stationary principal is read from its
filled polygon, rather than from the tree's vertex-zero convention. -/
def StageDiscBoundaryWeightReadout
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output}
    {B : ParametrizedBuilding (Stage.geometry G φ P s) JJ}
    {vDisc : Fin (B.val.edges+1)} {k : Option (Finset E)}
    {d : HolomorphicDisc (sphereProductModel (Dart E)) (mixedStageLabels G k) (JJ k)}
    (A : NativeOneDiscShape B none (some s) k d vDisc) : Prop :=
  ∃ v : Strip (P.data s) A.strip.input A.strip.output,
    v.energy = 0 ∧ StationaryStrip (P.data s) v ∧
    EqOn (stripMap v.map)
      (A.strip.filled.solution.toFun ∘ UnaryStrip.unaryFullStripChart A.strip.domain) Floer.closedStrip ∧
    (∀ v' : Strip (P.data s) A.strip.input A.strip.output,
      StationaryStrip (P.data s) v' → v' = v) ∧
    A.strip.input = input ∧ A.strip.output = output ∧
    (B.val.component A.principal).class (Stage.geometry G φ P s) JJ = 0 ∧
    nativeClassCoefficient (stageRetainedClassCharacter G φ f)
        ((B.val.component A.principal).class (Stage.geometry G φ P s) JJ) =
      (stageStripWeight G φ f v : K) ∧
    stageStripWeight G φ f v = 1 ∧
    nativeClassCoefficient (stageRetainedClassCharacter G φ f)
        (B.class (Stage.geometry G φ P s) JJ) =
      (stageStripWeight G φ f v : K) * (((unitBranes G φ f k).evaluate d.val.relClass).toMul : Kˣ).val ∧
    (∀ᶠ n in atTop,
      (stageStripWeight G φ f (Stage.toStrip G φ P s input output (u n)).val : K) =
        (stageStripWeight G φ f v : K) * (((unitBranes G φ f k).evaluate d.val.relClass).toMul : Kˣ).val) ∧
    ∃ (j : Fin 2) (q : ℂ) (m : discBoundary),
      k = FloerGeometry.sideLabels ![none,some s] j ∧
      A.main_mark = (q : OnePoint ℂ) ∧ q ∈ A.strip.domain.side j ∧
      A.disc_mark = (m.val : OnePoint ℂ) ∧
      d.val m.val = output.val (if j = 1 then chordStart else chordFinish)

omit [DecidableEq V] in
private theorem stage_readout_of_actual_shape
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output}
    {B : ParametrizedBuilding (Stage.geometry G φ P s) JJ}
    (h : ParametrizedConverges (Stage.geometry G φ P s) JJ ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u B)
    {vDisc : Fin (B.val.edges+1)} {k : Option (Finset E)}
    {d : HolomorphicDisc (sphereProductModel (Dart E)) (mixedStageLabels G k) (JJ k)}
    (A : NativeOneDiscShape B none (some s) k d vDisc) :
    StageDiscBoundaryWeightReadout G φ f P (u := u) A := by
  let hU := Stage.markedStripData G φ P s
  obtain ⟨v,hz,hs,hMap,hUnique⟩ := exists_actual_stationary_principal_strip A hU
  have ⟨hIn,hOut⟩ := A.original_outgoing_incoming (by simp) h
  have hOne := principal_character_one A hU (stageRetainedClassCharacter G φ f)
  have hv : (stageStripWeight G φ f v : K) = 1 :=
    congrArg (fun z : Kˣ ↦ (z : K)) (stageStripWeight_stationary G φ f v hs)
  have hPrincipal : nativeClassCoefficient (stageRetainedClassCharacter G φ f)
      ((B.val.component A.principal).class (Stage.geometry G φ P s) JJ) =
      (stageStripWeight G φ f v : K) := hOne.trans hv.symm
  have hProduct := original_building_weight_product A (stageRetainedClassCharacter G φ f)
  rw [hPrincipal, stage_nativeClassCoefficient_disc G φ f] at hProduct
  have hSource := original_source_weight_product h A (stageRetainedClassCharacter G φ f)
  have hSource' : ∀ᶠ n in atTop,
      (stageStripWeight G φ f (Stage.toStrip G φ P s input output (u n)).val : K) =
        (stageStripWeight G φ f v : K) * (((unitBranes G φ f k).evaluate d.val.relClass).toMul : Kˣ).val := by
    filter_upwards [hSource] with n hn
    rw [stage_source_coefficient G φ f P, hPrincipal, stage_nativeClassCoefficient_disc G φ f] at hn
    exact hn
  obtain ⟨j,q,m,hLabel,hMain,hSide,hDisc,hEval⟩ :=
    actual_stationary_disc_attachment_evaluates_original_endpoint hU A
  rw [hOut] at hEval
  exact ⟨v,hz,hs,hMap,hUnique,hIn,hOut,principal_class_zero A hU,
    hPrincipal,stageStripWeight_stationary G φ f v hs,hProduct,hSource',
    j,q,m,hLabel,hMain,hSide,hDisc,hEval⟩

/-- Every GIVEN bubbled full boundary in every original ordinary stage has
its original weight equal to the weight of its actual stationary principal
multiplied by the original character of its same attached disc class.
The empty stage keeps exactly the supplied physical product choice `Q`. -/
theorem stage_actual_disc_boundary_native_weight
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (w : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o w)
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output}
    {T : FullBuilding (Stage.geometry G φ P s) JJ}
    (h : FullConverges (Stage.geometry G φ P s) JJ ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u T)
    (hSource : ∀ n,
      retainedIndex G φ F aL P hw Q (Stage.toStrip G φ P s input output (u n)).val = 2)
    (hBubble : HasNativeBubbles T) :
    input = output ∧
    ∃ (B : ParametrizedBuilding (Stage.geometry G φ P s) JJ),
      Quotient.mk (buildingSetoid (Stage.geometry G φ P s) JJ) B = T ∧
      ParametrizedConverges (Stage.geometry G φ P s) JJ ![none,some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u B ∧
      B.class (Stage.geometry G φ P s) JJ = T.class (Stage.geometry G φ P s) JJ ∧
      ∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
        (d : HolomorphicDisc (sphereProductModel (Dart E)) (mixedStageLabels G k) (JJ k))
        (A : NativeOneDiscShape B none (some s) k d vDisc),
        Stage.boundaryMaslov G φ k d.val.relClass = 2 ∧
        (k = none ∨ k = some s) ∧ StageDiscBoundaryWeightReadout G φ f P (u := u) A := by
  obtain ⟨B,hB,hParam,hBBubble⟩ := fullConverges_actual_bubbled_representative h hBubble
  have hShape : input = output ∧
      (∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
        (d : HolomorphicDisc (sphereProductModel (Dart E)) (mixedStageLabels G k) (JJ k)),
        Stage.boundaryMaslov G φ k d.val.relClass = 2 ∧
        (k = none ∨ k = some s) ∧ Nonempty (NativeOneDiscShape B none (some s) k d vDisc)) := by
    by_cases hs : s = ∅
    · subst s
      have hSrc : ∀ n, (fderiv ℝ
          (Q input output (Stage.toStrip G φ P ∅ input output (u n)).val).chart.sectionMap
          (Q input output (Stage.toStrip G φ P ∅ input output (u n)).val).center).index = 2 := by
        intro n
        exact (retainedIndex_base G φ F aL P hw Q _).symm.trans (hSource n)
      obtain ⟨hd,hdisc,-⟩ := RetainedBase.base_given_bubbled_limit_is_original_stationary_disc G φ P
        hPacket hRelative hCap hδcap Q hParam hBBubble hSrc
      exact ⟨hd,hdisc⟩
    · have hSrc : ∀ n, (selectedSection G φ P hw hs
          (Stage.toStrip G φ P s input output (u n)).val).linearization.index = 2 := by
        intro n
        exact (retainedIndex_proper G φ F aL P hw Q hs _).symm.trans (hSource n)
      obtain ⟨hd,hdisc,-⟩ := RetainedProper.proper_given_bubbled_limit_is_original_stationary_disc G φ P
        hw hRegular hs hParam hBBubble hSrc
      exact ⟨hd,hdisc⟩
  obtain ⟨hDiag,vDisc,k,d,hμ,hLabel,⟨A⟩⟩ := hShape
  have hBClass : B.class (Stage.geometry G φ P s) JJ = T.class (Stage.geometry G φ P s) JJ :=
    (fullBuilding_class_mk (Stage.geometry G φ P s) JJ B).symm.trans
      (congrArg (fun C : FullBuilding (Stage.geometry G φ P s) JJ ↦
        C.class (Stage.geometry G φ P s) JJ) hB)
  exact ⟨hDiag,B,hB,hParam,hBClass,vDisc,k,d,A,hμ,hLabel,
    stage_readout_of_actual_shape G φ f P hParam A⟩

end JainFirst.Unconditional.NativeGivenDiscBoundaryWeights
