module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedPresentations
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.CanonicalPresentations

/-! The literal bubble-free local-S full boundary limit is exactly the positive broken
face of the same selected datum, same weight, actual end paths and native quotient. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance actualTrineFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
local notation "D" => geometry F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "J" => boundaryStructure
local notation "toV" => toStrip F aL
local notation "μ" => boundaryMaslov

/-- The actual same-selected local-S bubble-free boundary limit, identified
in the full geometric quotient with its own positive broken pair. -/
theorem actual_bubbleFree_boundary_is_canonical_positive_face
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (D).Configurations X (unaryInputs D false true input) output}
    {T : FullBuilding D J} {B : ParametrizedBuilding D J}
    (hT : Quotient.mk _ B = T)
    (h : ParametrizedConverges D J X (unaryInputs D false true input) output u B)
    (hEdge : 0 < B.val.edges)
    (hMain : ∀ i, match B.val.component i with | .main .. => True | _ => False)
    (hSource : ∀ n,∃ A : StripProductTransport (trineSpatialIndexedMap (toV input output (u n)).val.map),
      (∀ j,SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (toV input output (u n)).val.map) j)
        (A.coords j).matrix) ∧ TrineSpatialSectionHasIndex (toV input output (u n)).val A δ 2) :
    B.val.edges = 1 ∧
      ∃ f : Floer.V2.PositiveBroken D X (unaryInputs D false true input) output,
        T = positiveFaceBuilding D J X (unaryInputs D false true input)
          output (componentStable F aL) f ∧
        FaceRealization D J μ X (unaryInputs D false true input) output (.inl f) T := by
  obtain ⟨C⟩ := trine_native_unary_presentations F aL hε h (fun i ↦ by
    have hi := hMain i
    cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim)
  obtain ⟨hN,hOut,hIn,hLinks,hIdx⟩ :=
    indexTwo_given_full_limit hε hπ F aL hPacket h hEdge C hSource
  obtain ⟨f,_,hF,hReal⟩ := native_canonical_positive_face_of_presentations μ
    (componentStable F aL) (markedStripData F aL) B hT hN C hOut hIn
    (fun e ↦ (hLinks e).2.2) (fun e ↦ (hLinks e).2.1) (fun e ↦ (hLinks e).1)
    (fun i ↦ (hIdx i).2)
  exact ⟨hN,f,hF,hReal⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine.actual_bubbleFree_boundary_is_canonical_positive_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine.actual_bubbleFree_boundary_is_canonical_positive_face
