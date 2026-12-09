module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedPresentations
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.CanonicalPresentations

/-! The literal bubble-free boundary limit at the selected proper stage
is the canonical positive broken pair in the actual full quotient. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise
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

local instance actualProperExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  {s : Finset E} (hs : s ≠ ∅)

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P s
local notation "μ" => boundaryMaslov G φ

include hRegular

/-- The original fixed proper stage and actual given full-convergent
bubble-free boundary building, identified with its own positive broken
pair, with no supplied presentation or replacement representative. -/
theorem actual_bubbleFree_boundary_is_canonical_positive_face
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {T : FullBuilding D J} {B : ParametrizedBuilding D J}
    (hT : Quotient.mk _ B = T)
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hEdge : 0 < B.val.edges)
    (hMain : ∀ i,match B.val.component i with | .main .. => True | _ => False)
    (hSource : ∀ n,(selectedSection G φ P hw hs (toV input output (u n)).val).linearization.index = 2) :
    B.val.edges = 1 ∧
      ∃ f : Floer.V2.PositiveBroken D X (unaryInputs D none (some s) input) output,
        T = positiveFaceBuilding D J X (unaryInputs D none (some s) input)
          output (componentStable G φ P s) f ∧
        FaceRealization D J μ X (unaryInputs D none (some s) input) output (.inl f) T := by
  obtain ⟨C⟩ := stage_native_unary_presentations G φ P h (fun i ↦ by
    have hi := hMain i
    cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim)
  obtain ⟨hN,_,hOut,hIn,hLinks,hIdx⟩ :=
    indexTwo_given_full_limit G φ P hw hRegular hs hT h hEdge C hSource
  obtain ⟨f,_,hF,hReal⟩ := native_canonical_positive_face_of_presentations μ
    (componentStable G φ P s) (markedStripData G φ P s) B hT hN C hOut hIn
    (fun e ↦ (hLinks e).2.2) (fun e ↦ (hLinks e).2.1) (fun e ↦ (hLinks e).1)
    (fun i ↦ (hIdx i).2.2)
  exact ⟨hN,f,hF,hReal⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper.actual_bubbleFree_boundary_is_canonical_positive_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper.actual_bubbleFree_boundary_is_canonical_positive_face
