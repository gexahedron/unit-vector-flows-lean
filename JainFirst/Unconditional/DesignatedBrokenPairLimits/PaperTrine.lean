module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ActualRetainedTrineFace
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.FullBoundaryWitness

/-! Exact bubble-free full-boundary identification for the original selected local-S member. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512

local instance breakingPaperFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section LocalS

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "D" => geometry F aL
local notation "J" => boundaryStructure
local notation "μ" => boundaryMaslov
local notation "X" => (![false,true] : Fin 2 → Bool)

/-- Original local-S geometry and fixed accepted δ: the actual
bubble-free full boundary point is a positive broken pair of its once
selected trine datum and full chords. -/
theorem trine_full_bubbleFree_boundary_positive_face
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (D).Configurations X (unaryInputs D false true input) output}
    {T : FullBuilding D J}
    (h : FullConverges D J X (unaryInputs D false true input) output u T)
    (hSource : ∀ n,
      let v := toStrip F aL input output (u n)
      ∃ A : StripProductTransport (trineSpatialIndexedMap v.val.map),
        (∀ j,SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.val.map) j)
          (A.coords j).matrix) ∧ TrineSpatialSectionHasIndex v.val A δ 2) :
    (0 < T.out.val.edges ∧ ¬ HasNativeBubbles T) ↔ ∃ f : Floer.V2.PositiveBroken D X (unaryInputs D false true input) output,
      T = positiveFaceBuilding D J X (unaryInputs D false true input)
        output (componentStable F aL) f ∧
      FaceRealization D J μ X (unaryInputs D false true input) output (.inl f) T := by
  have hQ : Quotient.mk (buildingSetoid D J) T.out = T := Quotient.out_eq T
  have hB : HasNativeBubbles T ↔ (nativeBubbleVertices T.out).Nonempty :=
    (Iff.of_eq (congrArg (fun q : FullBuilding D J ↦ HasNativeBubbles q) hQ.symm)).trans
      (hasNativeBubbles_mk T.out)
  constructor
  · intro hBoundary
    have hBoundary' : BubbleFreeBoundary T.out :=
      ⟨hBoundary.1,fun hn ↦ hBoundary.2 (hB.2 hn)⟩
    obtain ⟨B,hT,hConv,hEdge,hMain⟩ := bubbleFreeBoundary_witness_of_fullConverges h hBoundary'
    exact (RetainedTrine.actual_bubbleFree_boundary_is_canonical_positive_face hε hπ F aL
      hPacket hT hConv hEdge (fun i ↦ by
      have hi := hMain i
      cases he : B.val.component i <;> first | exact True.intro | exact (show False by rw [he] at hi; exact hi).elim) hSource).2
  · rintro ⟨f,hF,_⟩
    have hC : BubbleFreeBoundary T.out := by
      rw [hF]
      exact positiveFaceBuilding_bubbleFreeBoundary X (unaryInputs D false true input)
        output (componentStable F aL) f
    exact ⟨hC.1,fun hn ↦ hC.2 (hB.1 hn)⟩

end LocalS

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_full_bubbleFree_boundary_positive_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_full_bubbleFree_boundary_positive_face
