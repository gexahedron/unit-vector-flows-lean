module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PaperTrine

/-! Pointwise broken-boundary weight for every actual full bubble-free boundary
of the original selected local-S datum. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
open JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance trinePositiveBoundaryFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {K : Type} [Field K] (lam : Fin 3 → Kˣ)
  {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "DG" => Trine.geometry F aL
local notation "JJ" => Trine.boundaryStructure
local notation "X" => (![false,true] : Fin 2 → Bool)

/-- In the exact retained local-S geometry, the whole boundary has the product
of the two original isolated strip weights; the same product is the eventual
native weight of the actual approaching sequence, not just of its gluing model. -/
theorem trine_actual_broken_boundary_native_weight
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (DG).Configurations X (unaryInputs DG false true input) output}
    {T : FullBuilding DG JJ}
    (h : FullConverges DG JJ X (unaryInputs DG false true input) output u T)
    (hSource : ∀ n,
      let v := Trine.toStrip F aL input output (u n)
      ∃ A : StripProductTransport (trineSpatialIndexedMap v.val.map),
        (∀ j, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.val.map) j)
          (A.coords j).matrix) ∧ TrineSpatialSectionHasIndex v.val A δ 2)
    (hBoundary : 0 < T.out.val.edges ∧ ¬ HasNativeBubbles T) :
    NativePositiveBoundaryWeight (D := DG) (J := JJ) (μ := Trine.boundaryMaslov)
      (a := false) (b := true) (input := input) (output := output)
      (Trine.markedStripData F aL false true) UnaryStrip.canonicalDomain
      (Trine.label_closed false) (Trine.label_closed true)
      (Trine.componentStable F aL) T (trineRetainedClassCharacter lam)
      (fun q ↦ (trineModuliWeight lam q : K))
      (fun n ↦ (nativeStripWeight lam (nativeLabelStrip (Trine.toStrip F aL input output (u n)).val) : K)) := by
  have hPositive :=
    (trine_full_bubbleFree_boundary_positive_face hε hπ F aL hPacket h hSource).1 hBoundary
  refine nativePositiveBoundaryWeight_of_fullConverges
    (D := DG) (J := JJ) (μ := Trine.boundaryMaslov)
    (a := false) (b := true) (input := input) (output := output)
    (Trine.markedStripData F aL false true) UnaryStrip.canonicalDomain
    (Trine.label_closed false) (Trine.label_closed true)
    (Trine.componentStable F aL) h hPositive (trineRetainedClassCharacter lam)
    (fun q ↦ (trineModuliWeight lam q : K))
    (fun n ↦ (nativeStripWeight lam (nativeLabelStrip (Trine.toStrip F aL input output (u n)).val) : K))
    (fun q ↦ trineRetainedClassCharacter_orbit lam F aL q) ?_
  intro n
  let v := Trine.toStrip F aL input output (u n)
  have hUClass : (DG).configurationClass X (unaryInputs DG false true input) output (u n) =
      v.val.polygonClass := (Trine.readback F aL input output (u n)).2.2.1
  rw [hUClass]
  change (nativePolygonWeight lam (trineGluingNativeClassMap v.val.polygonClass) : K) =
    (nativePolygonWeight lam (nativeLabelStrip v.val).polygonClass : K)
  exact congrArg (fun c ↦ (nativePolygonWeight lam c : K))
    (trineGluingNativeClassMap_polygonClass v.val)

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_actual_broken_boundary_native_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_actual_broken_boundary_native_weight
