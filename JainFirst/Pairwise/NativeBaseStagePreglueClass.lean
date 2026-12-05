module

public import JainFirst.Pairwise.NativeBaseStagePreglueClocks
public import JainFirst.Pairwise.NativeRestoredStageClass
import all JainFirst.Pairwise.NativeGraphBreakRetracts
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation

/-!
# Original class addition at the base and every ordinary stage

The common clock of the actual base preglue and the actual graph-brane
neighbourhood retractions construct a homotopy to the genuine sewn square.
It fixes both full exterior chord paths and both curved boundary labels.
Radial contraction in each retained tube transports the class to every
regional state. Every assertion uses the original weight and restored map;
no class equality, prescribed recovery or asymptotic homotopy is an input.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseStagePreglueClassExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "Pt" => Dart E → UnitSphere
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The actual base preglue is homotopic to the actual sewn full graph
square, after one end-fixing longitudinal clock. Both original branes and
both full exterior chord paths are fixed throughout the homotopy. -/
theorem eventually_basePreglue_relative_concatenation
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) :
    ∀ᶠ R : ℝ in atTop, ∀ B : BasePregluePacket G φ P u v R,
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        ∃ H : (B.map.comp (squareLengthReparam q)).Homotopy (u.concatenationMap v),
          (∀ τ s, H (τ,(s,0)) ∈ G.vertexConstraint) ∧
          (∀ τ s, H (τ,(s,1)) ∈ edgeStage (∅ : Finset E)) ∧
          (∀ τ t, H (τ,(0,t)) = output.val t) ∧
          (∀ τ t, H (τ,(1,t)) = input.val t) := by
  obtain ⟨retracts⟩ := GraphCoefficients.exists_stageSquareNeighborhoodRetracts G φ (∅ : Finset E)
  have hcV := GraphCoefficients.compact_of_compact_parameter
    (GraphCoefficients.vertexParam G φ) (GraphCoefficients.vertexParam_surjective G φ)
  have hcS := GraphCoefficients.compact_of_compact_parameter
    (GraphCoefficients.stageParam (∅ : Finset E))
    (GraphCoefficients.stageParam_surjective (∅ : Finset E))
  obtain ⟨ε,hε,hHomotopy⟩ := retracts.exists_pos_fixed_end_homotopy hcV hcS
  filter_upwards [eventually_basePreglue_close_concatenation G φ P u v hε] with R hR B
  obtain ⟨q,hq₀,hq₁,hClose⟩ := hR B
  let W := B.map.comp (squareLengthReparam q)
  have hW₀ (s : CI) : W (s,0) ∈ G.vertexConstraint := B.physical.2.2.2.1 (q s)
  have hW₁ (s : CI) : W (s,1) ∈ edgeStage (∅ : Finset E) := B.physical.2.2.2.2.1 (q s)
  obtain ⟨H,hL,hU,hFixed⟩ := hHomotopy W (u.concatenationMap v) hW₀ hW₁
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    ((ContinuousMap.dist_lt_iff hε).mp hClose)
  have hWout (t : CI) : W (0,t) = output.val t := by
    change B.map (q 0,t) = _
    rw [hq₀]
    exact B.physical.2.1 t
  have hWin (t : CI) : W (1,t) = input.val t := by
    change B.map (q 1,t) = _
    rw [hq₁]
    exact B.physical.2.2.1 t
  refine ⟨q,hq₀,hq₁,H,hL,hU,?_,?_⟩
  · intro τ t
    exact (hFixed 0 (fun t ↦ (hWout t).trans (u.concatenationMap_start v t).symm)
      τ t).trans (hWout t)
  · intro τ t
    exact (hFixed 1 (fun t ↦ (hWin t).trans (u.concatenationMap_finish v t).symm)
      τ t).trans (hWin t)

variable {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

/-- Every original construction, including the vertex product, has the
same relative sewn-square comparison. Its threshold is chosen before all
restored frames, tubes or correction states. -/
theorem eventually_allStagePreglue_relative_concatenation :
    ∀ᶠ R : ℝ in atTop, ∀ (m : C(Square,Pt)),
      OriginalConstruction G φ P stage input middle output u v R m →
        ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
          ∃ H : (m.comp (squareLengthReparam q)).Homotopy (u.concatenationMap v),
            (∀ τ s, H (τ,(s,0)) ∈ G.vertexConstraint) ∧
            (∀ τ s, H (τ,(s,1)) ∈ edgeStage stage) ∧
            (∀ τ t, H (τ,(0,t)) = output.val t) ∧
            (∀ τ t, H (τ,(1,t)) = input.val t) := by
  by_cases hs : stage = ∅
  · subst stage
    filter_upwards [eventually_basePreglue_relative_concatenation G φ P u v] with R hR m hm
    obtain ⟨B,hB⟩ :=
      JainFirst.Unconditional.StageGluing.Frames.BaseNeck.exists_basePacket_of_construction
        G φ P hm
    subst m
    exact hR B
  · let c := selectedChart G φ P hs middle
    filter_upwards [eventually_stagePreglue_relative_concatenation G φ
      u v c.chart c.center_mem c.center_zero] with R hR m hm
    have h := originalConstruction_proper_literal G φ P u v hs hm
    exact hR m h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

/-- Every state in the original restored tube region has a relative
homotopy to the original sewn square, at every ordinary stage. No equation
or energy assumption is needed for this topological conclusion. -/
theorem eventually_restoredPreglue_region_relative_concatenation_allStage
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (b : StripW1p δ B.nativeChart.planes 4) (_hb : b ∈ B.nativeChart.region),
      ∃ q : C(CI, CI), q 0 = 0 ∧ q 1 = 1 ∧
        ∃ H : ((B.nativeChart.map b).comp (squareLengthReparam q)).Homotopy
            (u.concatenationMap v),
          (∀ τ s, H (τ, (s, 0)) ∈ G.vertexConstraint) ∧
          (∀ τ s, H (τ, (s, 1)) ∈ edgeStage stage) ∧
          (∀ τ t, H (τ, (0, t)) = output.val t) ∧
          (∀ τ t, H (τ, (1, t)) = input.val t) := by
  filter_upwards [eventually_allStagePreglue_relative_concatenation G φ P u v]
    with R hR B b hb
  obtain ⟨q,hq₀,hq₁,K,hKL,hKU,hKO,hKI⟩ := hR B.map B.construction
  obtain ⟨L, _, _, hLO, hLI, hLB⟩ :=
    restoredPreglue_region_relative_homotopy G φ B hδ b hb
  let L' := (L.cast B.nativeChart_center rfl).symm.compContinuousMap (squareLengthReparam q)
  let H := L'.trans K
  refine ⟨q, hq₀, hq₁, H, ?_, ?_, ?_, ?_⟩
  · intro τ s
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLB _ false (q s)
    · exact hKL _ s
  · intro τ s
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLB _ true (q s)
    · exact hKU _ s
  · intro τ t
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change L (_, (q 0, t)) = _
      rw [hq₀]
      exact hLO _ t
    · exact hKO _ t
  · intro τ t
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change L (_, (q 1, t)) = _
      rw [hq₁]
      exact hLI _ t
    · exact hKI _ t


/-- Exact integral class addition for every regional state of every
original restored stage preglue. The endpoint paths and labels are those
of the original strips, and the same retained tube is used throughout. -/
theorem eventually_restoredPreglue_region_class_add_allStage
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region),
      signedSquareClass (stripLabels G.vertexConstraint (edgeStage stage)) false true
        (B.nativeChart.map b)
        (restoredPreglue_region_boundary G φ B hδ b hb false)
        (restoredPreglue_region_boundary G φ B hδ b hb true) =
      u.polygonClass + v.polygonClass := by
  filter_upwards [eventually_restoredPreglue_region_relative_concatenation_allStage
    G φ P u v hδ] with R hR B b hb
  obtain ⟨q,hq₀,hq₁,H,hL,hU,hO,hI⟩ := hR B b hb
  let m := B.nativeChart.map b
  let lower := restoredPreglue_region_boundary G φ B hδ b hb false
  let upper := restoredPreglue_region_boundary G φ B hδ b hb true
  let labels := stripLabels G.vertexConstraint (edgeStage stage)
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy labels false true
    (m.comp (squareLengthReparam q)) (u.concatenationMap v)
    (fun s ↦ lower (q s)) (fun s ↦ upper (q s))
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    H output.val input.val hL hU hO hI
  have hReparam := signedSquareClass_length_reparam labels false true m lower upper q hq₀ hq₁
  have hSewn : signedSquareClass labels false true (u.concatenationMap v)
      (u.concatenationMap_lower v) (u.concatenationMap_upper v) =
      u.polygonClass + v.polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact u.concatenationClass_eq_add v
  exact hReparam.symm.trans (hClass.trans hSewn)

/-- Actual native recovery of any retained zero has the original class
sum at the base and every proper stage. No independent recovery is supplied. -/
theorem eventually_retainedFrames_nativeStrip_class_add_allStage
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).polygonClass =
        u.polygonClass + v.polygonClass := by
  filter_upwards [eventually_restoredPreglue_region_class_add_allStage G φ P u v hw.1.le]
    with R hR hNeck b hb hz
  rw [Strip.polygonClass_eq_signedSquareClass]
  exact hR (W.restored R hNeck) b hb

end JainFirst.Pairwise.NativeRestoredStage
