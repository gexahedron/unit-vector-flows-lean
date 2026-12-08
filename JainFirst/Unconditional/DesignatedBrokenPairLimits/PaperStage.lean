module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ActualRetainedProperFace
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedBase
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.FullBoundaryWitness
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass

/-! Exact bubble-free full-boundary identification for all retained ordinary stages. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeBaseStageRetained JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
  JainFirst.Pairwise.NativeOrdinaryCoherentIndex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512

local instance breakingPaperFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Match the paper's quotient-level native bubble predicate, shared with
the complementary disc-boundary classification. -/
theorem original_bubbleFreeBoundary
    {A H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] {I : ModelWithCorners ℝ A H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L : O → Set M}
    {D : NativeInterface.Geometry (form := form) L}
    {J : O → SmoothAlmostComplexStructure I M} (T : FullBuilding D J) :
    BubbleFreeBoundary T.out ↔ 0 < T.out.val.edges ∧ ¬ HasNativeBubbles T := by
  have hQ : Quotient.mk (buildingSetoid D J) T.out = T := Quotient.out_eq T
  have hB : HasNativeBubbles T ↔ (nativeBubbleVertices T.out).Nonempty :=
    (Iff.of_eq (congrArg (fun q : FullBuilding D J ↦ HasNativeBubbles q) hQ.symm)).trans
      (hasNativeBubbles_mk T.out)
  simp only [BubbleFreeBoundary,hB]

section Ordinary

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {ε rate δ cap : ℝ} {axes : Dart E → Vec3} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)

local notation "D" => geometry G φ P
local notation "J" => boundaryStructure (E := E)
local notation "μ" => boundaryMaslov G φ
local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅

include hRegular

/-- Same original native ordinary family, both protected base and
proper stages: every actual bubble-free full boundary limit of the
index-two strand is its own positive broken face. -/
theorem stage_full_bubbleFree_boundary_positive_face
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (w : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o w)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D s).Configurations ![none,some s] (unaryInputs (D s) none (some s) input) output}
    {T : FullBuilding (D s) J}
    (h : FullConverges (D s) J ![none,some s] (unaryInputs (D s) none (some s) input) output u T)
    (hSource : ∀ n,retainedIndex G φ F aL P hw Q (toStrip G φ P s input output (u n)).val = 2) :
    (0 < T.out.val.edges ∧ ¬ HasNativeBubbles T) ↔ ∃ f : Floer.V2.PositiveBroken (D s) ![none,some s] (unaryInputs (D s) none (some s) input) output,
      T = positiveFaceBuilding (D s) J ![none,some s] (unaryInputs (D s) none (some s) input)
        output (componentStable G φ P s) f ∧
      FaceRealization (D s) J μ ![none,some s] (unaryInputs (D s) none (some s) input) output (.inl f) T := by
  constructor
  · intro hBoundary
    by_cases hs : s = ∅
    · subst s
      obtain ⟨B,hT,hConv,hEdge,hMain⟩ := bubbleFreeBoundary_witness_of_fullConverges
        h ((original_bubbleFreeBoundary T).2 hBoundary)
      exact (RetainedBase.actual_bubbleFree_boundary_is_canonical_positive_face G φ P
        hPacket hCap hδcap Q hQ hT hConv hEdge (fun i ↦ by
          have hi := hMain i
          cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim)
        (fun n ↦ by simpa only [retainedIndex_base] using hSource n)).2
    · obtain ⟨B,hT,hConv,hEdge,hMain⟩ := bubbleFreeBoundary_witness_of_fullConverges
        h ((original_bubbleFreeBoundary T).2 hBoundary)
      exact (RetainedProper.actual_bubbleFree_boundary_is_canonical_positive_face G φ P
        hw hRegular hs hT hConv hEdge (fun i ↦ by
          have hi := hMain i
          cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim)
        (fun n ↦ by simpa only [retainedIndex_proper G φ F aL P hw Q hs] using hSource n)).2
  · rintro ⟨f,hF,_⟩
    apply (original_bubbleFreeBoundary T).1
    rw [hF]
    exact positiveFaceBuilding_bubbleFreeBoundary ![none,some s]
      (unaryInputs (D s) none (some s) input) output (componentStable G φ P s) f

end Ordinary

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.stage_full_bubbleFree_boundary_positive_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.stage_full_bubbleFree_boundary_positive_face
