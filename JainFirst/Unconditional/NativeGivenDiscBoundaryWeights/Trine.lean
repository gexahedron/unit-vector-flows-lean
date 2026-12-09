module

public import JainFirst.Unconditional.NativeGivenDiscBoundaryWeights.Characters
public import JainFirst.Unconditional.NativeGivenDiscBoundaryWeights.Core
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine

/-!
# Original local-S weight on the given bubbled boundary

The full-convergence witness supplies the actual representative. The retained
index-two classification supplies its actual disc and stationary principal
component, together with the original attachment marks. Class multiplicativity
and the original boundary brane then give the coefficient identity for that
building and for its original approaching source sequence.

No disc-face replacement or outgoing-root identification is used.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeGivenDiscBoundaryWeights

open JainFirst.Unconditional.Extraction
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

open Floer Floer.V4 Floer.UnaryStrip Floer.SplitProduct NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
open JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Unconditional.DesignatedDiscLimitClassification
open JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance trineGivenDiscFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {K : Type} [Field K] (lam : Fin 3 → Kˣ)
  {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "DG" => Trine.geometry F aL
local notation "JJ" => Trine.boundaryStructure
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "L" => stripLabels globalTrine globalEquators

/-- Read the class coefficient of the original source configuration as its
original native strip weight, retaining the same map and signed class. -/
private theorem trine_source_native_weight
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : (DG).Configurations X (unaryInputs DG false true input) output) :
    nativeClassCoefficient (trineRetainedClassCharacter lam)
        ((DG).configurationClass X (unaryInputs DG false true input) output u) =
      (nativeStripWeight lam
        (nativeLabelStrip (Trine.toStrip F aL input output u).val) : K) := by
  let v := Trine.toStrip F aL input output u
  have hUClass : (DG).configurationClass X (unaryInputs DG false true input) output u =
      v.val.polygonClass := (Trine.readback F aL input output u).2.2.1
  rw [hUClass]
  change (nativePolygonWeight lam (trineGluingNativeClassMap v.val.polygonClass) : K) =
    (nativePolygonWeight lam (nativeLabelStrip v.val).polygonClass : K)
  exact congrArg (fun c ↦ (nativePolygonWeight lam c : K))
    (trineGluingNativeClassMap_polygonClass v.val)

/-- The actual bubbled boundary of the original local-S sequence has the
weight of its own unique stationary principal strip times the original brane
character of its own attached Maslov-two disc. The literal node, original
ends, original full-convergence representative, and eventual source weights
are retained together. -/
theorem trine_actual_given_disc_boundary_native_weight
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (DG).Configurations X (unaryInputs DG false true input) output}
    {T : FullBuilding DG JJ}
    (hFull : FullConverges DG JJ X (unaryInputs DG false true input) output u T)
    (hBubble : HasNativeBubbles T)
    (hSource : ∀ n,
      let v := Trine.toStrip F aL input output (u n)
      ∃ S : StripProductTransport (trineSpatialIndexedMap v.val.map),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap v.val.map) j) (S.coords j).matrix) ∧
        TrineSpatialSectionHasIndex v.val S δ 2) :
    input = output ∧
    ∃ (B : ParametrizedBuilding DG JJ)
      (vDisc : Fin (B.val.edges+1)) (side : Bool)
      (d : HolomorphicDisc triangleModel (L side) (JJ side))
      (A : NativeOneDiscShape B false true side d vDisc)
      (v : Strip (F.data aL) A.strip.input A.strip.output),
      Quotient.mk (buildingSetoid DG JJ) B = T ∧
      ParametrizedConverges DG JJ X (unaryInputs DG false true input) output u B ∧
      B.class DG JJ = T.class DG JJ ∧
      Trine.boundaryMaslov side d.val.relClass = 2 ∧
      A.strip.input = input ∧ A.strip.output = output ∧
      v.energy = 0 ∧ StationaryStrip (F.data aL) v ∧
      EqOn (stripMap v.map)
        (A.strip.filled.solution.toFun ∘ unaryFullStripChart A.strip.domain) Floer.closedStrip ∧
      (∀ v' : Strip (F.data aL) A.strip.input A.strip.output,
        StationaryStrip (F.data aL) v' → v' = v) ∧
      (∃ (j : Fin 2) (q : ℂ) (m : discBoundary),
        side = FloerGeometry.sideLabels X j ∧
        A.main_mark = (q : OnePoint ℂ) ∧ q ∈ A.strip.domain.side j ∧
        A.disc_mark = (m.val : OnePoint ℂ) ∧
        d.val m.val = output.val (if j = 1 then chordStart else chordFinish)) ∧
      nativeClassCoefficient (trineRetainedClassCharacter lam)
          ((B.val.component A.principal).class DG JJ) =
        (nativeStripWeight lam (nativeLabelStrip v) : K) ∧
      nativeStripWeight lam (nativeLabelStrip v) = 1 ∧
      nativeClassCoefficient (trineRetainedClassCharacter lam) (B.class DG JJ) =
        (nativeStripWeight lam (nativeLabelStrip v) : K) *
          (((NativeHeightTrine.boundaryBranes lam side).evaluate
            (trinePhysicalDiscClass side d.val.relClass)).toMul : Kˣ).val ∧
      ∀ᶠ n in atTop,
        (nativeStripWeight lam
          (nativeLabelStrip (Trine.toStrip F aL input output (u n)).val) : K) =
        (nativeStripWeight lam (nativeLabelStrip v) : K) *
          (((NativeHeightTrine.boundaryBranes lam side).evaluate
            (trinePhysicalDiscClass side d.val.relClass)).toMul : Kˣ).val := by
  classical
  obtain ⟨B,hBT,hConv,hBubbles⟩ :=
    fullConverges_actual_bubbled_representative hFull hBubble
  obtain ⟨hDiag,⟨vDisc,side,d,hμ,⟨A⟩⟩,_⟩ :=
    RetainedTrine.trine_given_bubbled_limit_is_original_stationary_disc hε hπ F aL
      hPacket hRelative hConv hBubbles hSource
  have hData : UnaryMarkedStripData DG := Trine.markedStripData F aL
  obtain ⟨v,hZero,hStationary,hMap,hUnique⟩ :=
    exists_actual_stationary_principal_strip A hData
  have hEnds := A.original_outgoing_incoming (by decide : false ≠ true) hConv
  have hNativeStationary : StationaryStrip (F.data aL) (nativeLabelStrip v) := hStationary
  have hNativeWeight : nativeStripWeight lam (nativeLabelStrip v) = 1 :=
    nativeStripWeight_stationary lam (nativeLabelStrip v) hNativeStationary
  have hPrincipal : nativeClassCoefficient (trineRetainedClassCharacter lam)
      ((B.val.component A.principal).class DG JJ) =
      (nativeStripWeight lam (nativeLabelStrip v) : K) :=
    (principal_character_one A hData (trineRetainedClassCharacter lam)).trans
      (congrArg (fun z : Kˣ ↦ (z : K)) hNativeWeight).symm
  have hNode : ∃ (j : Fin 2) (q : ℂ) (m : discBoundary),
      side = FloerGeometry.sideLabels X j ∧
      A.main_mark = (q : OnePoint ℂ) ∧ q ∈ A.strip.domain.side j ∧
      A.disc_mark = (m.val : OnePoint ℂ) ∧
      d.val m.val = output.val (if j = 1 then chordStart else chordFinish) := by
    obtain ⟨j,q,m,hSide,hMain,hSidePoint,hDisc,hValue⟩ :=
      actual_stationary_disc_attachment_evaluates_original_endpoint hData A
    refine ⟨j,q,m,hSide,hMain,hSidePoint,hDisc,?_⟩
    rw [hEnds.2] at hValue
    exact hValue
  have hBuilding := original_building_weight_product A (trineRetainedClassCharacter lam)
  rw [hPrincipal, trine_nativeClassCoefficient_disc] at hBuilding
  have hBClass : B.class DG JJ = T.class DG JJ :=
    (fullBuilding_class_mk DG JJ B).symm.trans
      (congrArg (fun C : FullBuilding DG JJ ↦ C.class DG JJ) hBT)
  refine ⟨hDiag,B,vDisc,side,d,A,v,hBT,hConv,hBClass,hμ,hEnds.1,hEnds.2,
    hZero,hStationary,hMap,hUnique,hNode,hPrincipal,hNativeWeight,hBuilding,?_⟩
  filter_upwards [original_source_weight_product hConv A (trineRetainedClassCharacter lam)] with n hn
  rw [trine_source_native_weight lam F aL (u n), hPrincipal,
    trine_nativeClassCoefficient_disc] at hn
  exact hn

end JainFirst.Unconditional.NativeGivenDiscBoundaryWeights
