module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.TrineIndex
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.TrineIsolation
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ExteriorOrientation
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.TrineProductReindex
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-! Actual same-chain local-S classification at the original fixed
weight: the full convergence class clause gives native index additivity,
and each of the two true translation orbits is isolated. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.TrineReindex
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512

local instance retainedTrineFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
local notation "D" => geometry F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "J" => boundaryStructure
local notation "toV" => toStrip F aL

/-- Exact given local-S presentations in an actual full limit, not a
new compactness extraction and not an energy-cutoff result. -/
theorem indexTwo_given_full_limit
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (D).Configurations X (unaryInputs D false true input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D false true input) output u B)
    (hEdge : 0 < B.val.edges)
    (C : ∀ i,UnaryComponentPresentation false true (B.val.component i))
    (hSource : ∀ n,∃ T : StripProductTransport (trineSpatialIndexedMap (toV input output (u n)).val.map),
      (∀ j,SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (toV input output (u n)).val.map) j)
        (T.coords j).matrix) ∧ TrineSpatialSectionHasIndex (toV input output (u n)).val T δ 2) :
    let v := fun i ↦ toV (C i).input (C i).output (C i).configuration
    B.val.edges = 1 ∧
      output = (C 0).output ∧ (C (Fin.last B.val.edges)).input = input ∧
      (∀ e,B.val.link e = .breaking 1 0 ∧ B.val.parent e = e.castSucc ∧
        (C e.castSucc).input = (C e.succ).output) ∧
      ∀ i,(∃ T : StripProductTransport (trineSpatialIndexedMap (v i).val.map),
        (∀ j,SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (v i).val.map) j)
          (T.coords j).matrix) ∧ TrineSpatialSectionHasIndex (v i).val T δ 1) ∧
        IsOpen (Set.singleton (moduliPoint D X (unaryInputs D false true (C i).input)
          (C i).output (C i).configuration)) := by
  classical
  let src n := toV input output (u n)
  let v i := toV (C i).input (C i).output (C i).configuration
  obtain ⟨gap,hAcc,_,hRegular,_,hRelative,_⟩ := hPacket
  obtain ⟨hOut,hIn⟩ := native_unary_exterior_of_distinct_labels (by decide) h C
  obtain ⟨hLink,hParent,hMatch⟩ := native_unary_configurations_match h C
  have hClass := h
  rcases hClass with ⟨_,_,_,_,_,_,_,_,_,_,_,hClass⟩
  have hBC : B.class D J = ∑ i,(v i).val.polygonClass := by
    unfold ParametrizedBuilding.class
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (fun w : BuildingComponent D J ↦ w.class D J) (C i).exact_component).trans
      (readback F aL (C i).input (C i).output (C i).configuration).2.2.1
  have hU (n : ℕ) : (D).configurationClass X (unaryInputs D false true input) output (u n) =
      (src n).val.polygonClass := (readback F aL input output (u n)).2.2.1
  have hIntegral : ∀ᶠ n in atTop,(src n).val.polygonClass = ∑ i,(v i).val.polygonClass := by
    simpa only [hBC,hU] using hClass
  choose T hT using hSource
  have hSpatial (i : Fin (B.val.edges+1)) :
      ∃ S : StripProductTransport (trineSpatialIndexedMap (v i).val.map),
        (∀ j,SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (v i).val.map) j)
          (S.coords j).matrix) ∧ ∃ k : ℤ,TrineSpatialSectionHasIndex (v i).val S δ k := by
    let w := (v i).val
    have hSmooth : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
        (stripMap (trineSpatialIndexedMap w.map)) Floer.closedStrip :=
      contMDiff_toPi.comp_contMDiffOn w.smooth
    obtain ⟨S,hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap w.map) hSmooth
    exact ⟨S,hCert,trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc w S hCert⟩
  choose S hS using hSpatial
  choose k hk using fun i ↦ (hS i).2
  have hReg i := hRegular (C i).input (C i).output (v i).val (v i).property
  obtain ⟨hN,hOne⟩ := trine_indexTwo_given_matched_levels hε hπ F aL hAcc hRelative
    (fun n ↦ (src n).val) T (fun n ↦ (hT n).1) (fun n ↦ (hT n).2)
    hEdge (fun i ↦ (C i).input) (fun i ↦ (C i).output) (fun i ↦ (v i).val)
    S (fun i ↦ (hS i).1) k hk (fun i ↦ (v i).property) hReg hOut hMatch hIn hIntegral
  refine ⟨hN,hOut,hIn,fun e ↦ ⟨hLink e,hParent e,hMatch e⟩,fun i ↦
    ⟨⟨S i,(hS i).1,hOne i⟩,?_⟩⟩
  obtain ⟨r⟩ := hReg i
  have hIso := trine_actualIndex_one_isolated_of_retained_pair hε hπ F aL hAcc
    (v i).val (v i).property (S i) (hS i).1 r (hOne i)
  let e := quotientHomeomorph F aL (C i).input (C i).output
  let q := moduliPoint D X (unaryInputs D false true (C i).input) (C i).output (C i).configuration
  have hEq : e q = stripPoint (F.data aL) (C i).input (C i).output (v i) :=
    quotientHomeomorph_apply F aL (C i).input (C i).output (C i).configuration
  have hPre : e ⁻¹' (Set.singleton (e q)) = Set.singleton q := by
    ext x
    change e x = e q ↔ x = q
    exact e.injective.eq_iff
  have hOpen : IsOpen (Set.singleton (e q)) := hEq.symm ▸ hIso
  exact Eq.mp (congrArg IsOpen hPre) (e.continuous.isOpen_preimage _ hOpen)

end JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine.indexTwo_given_full_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedTrine.indexTwo_given_full_limit
