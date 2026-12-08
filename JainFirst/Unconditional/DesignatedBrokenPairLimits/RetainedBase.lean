module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.BaseLevelGate
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedPresentations
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.CanonicalPresentations
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ProperIndex
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ExteriorOrientation
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedRegistration
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Pairwise.MixedStageDiscClassDifference

/-! Protected base of the same given bubble-free full limit, via the
actual relative class on the one retained product chart family. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open JainFirst.Pairwise.NativeSelectedStageChain
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance retainedBaseFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {ε rate δ cap : ℝ} {axes : Dart E → Vec3} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => geometry G φ P ∅
local notation "X" => (![none,some ∅] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P ∅
local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅

/-- Every index-two sequence on the given chart family, with an actual
bubble-free boundary limit presented on its original labels, has exactly
two moving index-one levels. This consumes a given limit, not compactness. -/
theorem indexTwo_given_full_limit
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (w : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o w)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {input output : BaseChord}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some ∅) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some ∅) input) output u B)
    (hEdge : 0 < B.val.edges)
    (C : ∀ i,UnaryComponentPresentation none (some ∅) (B.val.component i))
    (hSource : ∀ n,
      let q := Q input output (toV input output (u n)).val
      (fderiv ℝ q.chart.sectionMap q.center).index = 2) :
    B.val.edges = 1 ∧
      output = (C 0).output ∧ (C (Fin.last B.val.edges)).input = input ∧
      (∀ e,B.val.link e = .breaking 1 0 ∧ B.val.parent e = e.castSucc ∧
        (C e.castSucc).input = (C e.succ).output) ∧
      ∀ i,
        (let q := Q (C i).input (C i).output (toV (C i).input (C i).output (C i).configuration).val
         (fderiv ℝ q.chart.sectionMap q.center).index = 1) ∧
        IsOpen (Set.singleton (moduliPoint D X (unaryInputs D none (some ∅) (C i).input)
          (C i).output (C i).configuration)) := by
  classical
  let src n := toV input output (u n)
  let v i := toV (C i).input (C i).output (C i).configuration
  obtain ⟨hOut,hIn⟩ := native_unary_exterior_of_distinct_labels (by simp) h C
  obtain ⟨hLink,hParent,hMatch⟩ := native_unary_configurations_match h C
  have hClass := h
  rcases hClass with ⟨_,_,_,_,_,_,_,_,_,_,_,hClass⟩
  have hBC : B.class D J = ∑ i,mixedStagePairClassMap G ∅ (v i).val.polygonClass := by
    unfold ParametrizedBuilding.class
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (fun w : BuildingComponent D J ↦ w.class D J) (C i).exact_component).trans
      (readback G φ P ∅ (C i).input (C i).output (C i).configuration).2.2.1
  have hU (n : ℕ) : (D).configurationClass X (unaryInputs D none (some ∅) input) output (u n) =
      mixedStagePairClassMap G ∅ (src n).val.polygonClass := (readback G φ P ∅ input output (u n)).2.2.1
  have hIntegral : ∀ᶠ n in atTop,mixedStagePairClassMap G ∅ (src n).val.polygonClass =
      ∑ i,mixedStagePairClassMap G ∅ (v i).val.polygonClass := by
    simpa only [hBC,hU] using hClass
  obtain ⟨n,hn⟩ := hIntegral.exists
  let a (i : Fin (B.val.edges+1)) := (C i).input
  let b (i : Fin (B.val.edges+1)) := (C i).output
  let z (i : Fin (B.val.edges+1)) := (v i).val
  let k (i : Fin (B.val.edges+1)) :=
    (fderiv ℝ (Q (a i) (b i) (z i)).chart.sectionMap (Q (a i) (b i) (z i)).center).index
  have hZero : stageClosedDifference G (src n).val a b z hOut hMatch hIn = 0 := by
    apply Subtype.ext
    change mixedStagePairClassMap G ∅ ((src n).val.polygonClass - ∑ i,(v i).val.polygonClass) = 0
    rw [map_sub,map_sum,hn,sub_self]
  have hDef := hQ.relative input output (src n).val B.val.edges a b z hOut hMatch hIn
  rw [hZero,map_zero] at hDef
  have hSum : (∑ i,k i) = 2 :=
    (sub_eq_zero.mp hDef).symm.trans (hSource n)
  have hGate i := retained_base_index_positive_and_isolated_of_one G φ P hPacket hCap hδcap
    (v i).val (v i).property (Q (a i) (b i) (z i))
  obtain ⟨hN,hOne⟩ := two_levels_of_positive_index_budget hEdge k (fun i ↦ (hGate i).1) hSum
  refine ⟨hN,hOut,hIn,fun e ↦ ⟨hLink e,hParent e,hMatch e⟩,fun i ↦ ⟨hOne i,?_⟩⟩
  have hIso := (hGate i).2 (hOne i)
  let e := quotientHomeomorph G φ P ∅ (C i).input (C i).output
  let q := moduliPoint D X (unaryInputs D none (some ∅) (C i).input) (C i).output (C i).configuration
  have hEq : e q = stripPoint (P.data ∅) (C i).input (C i).output (v i) :=
    quotientHomeomorph_apply G φ P ∅ (C i).input (C i).output (C i).configuration
  have hPre : e ⁻¹' (Set.singleton (e q)) = Set.singleton q := by
    ext x
    change e x = e q ↔ x = q
    exact e.injective.eq_iff
  have hOpen : IsOpen (Set.singleton (e q)) := hEq.symm ▸ hIso
  exact Eq.mp (congrArg IsOpen hPre) (e.continuous.isOpen_preimage _ hOpen)

end JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase.indexTwo_given_full_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase.indexTwo_given_full_limit

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
  JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
  JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance actualBaseExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ rate cap : ℝ}

local notation "D" => geometry G φ P ∅
local notation "X" => (![none,some ∅] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P ∅
local notation "μ" => boundaryMaslov G φ

/-- The original fixed protected empty stage and actual given full-convergent
bubble-free boundary building, identified with its own positive broken
pair, with no supplied presentation or replacement representative. -/
theorem actual_bubbleFree_boundary_is_canonical_positive_face
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (w : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o w)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {input output : mixedStageChord G (P.data ∅) ∅}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some ∅) input) output}
    {T : FullBuilding D J} {B : ParametrizedBuilding D J}
    (hT : Quotient.mk _ B = T)
    (h : ParametrizedConverges D J X (unaryInputs D none (some ∅) input) output u B)
    (hEdge : 0 < B.val.edges)
    (hMain : ∀ i,match B.val.component i with | .main .. => True | _ => False)
    (hSource : ∀ n,
      let q := Q input output (toV input output (u n)).val
      (fderiv ℝ q.chart.sectionMap q.center).index = 2) :
    B.val.edges = 1 ∧
      ∃ f : Floer.V2.PositiveBroken D X (unaryInputs D none (some ∅) input) output,
        T = positiveFaceBuilding D J X (unaryInputs D none (some ∅) input)
          output (componentStable G φ P ∅) f ∧
        FaceRealization D J μ X (unaryInputs D none (some ∅) input) output (.inl f) T := by
  obtain ⟨C⟩ := stage_native_unary_presentations G φ P h (fun i ↦ by
    have hi := hMain i
    cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim)
  obtain ⟨hN,hOut,hIn,hLinks,hIdx⟩ :=
    indexTwo_given_full_limit G φ P hPacket hCap hδcap Q hQ h hEdge C hSource
  obtain ⟨f,_,hF,hReal⟩ := native_canonical_positive_face_of_presentations μ
    (componentStable G φ P ∅) (markedStripData G φ P ∅) B hT hN C hOut hIn
    (fun e ↦ (hLinks e).2.2) (fun e ↦ (hLinks e).2.1) (fun e ↦ (hLinks e).1)
    (fun i ↦ (hIdx i).2)
  exact ⟨hN,f,hF,hReal⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase.actual_bubbleFree_boundary_is_canonical_positive_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase.actual_bubbleFree_boundary_is_canonical_positive_face
