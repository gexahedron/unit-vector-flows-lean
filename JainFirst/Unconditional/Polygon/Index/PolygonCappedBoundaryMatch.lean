module

public import JainFirst.Unconditional.Polygon.Index.PolygonExcisionArcMatch
public import JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
public import JainFirst.Unconditional.Polygon.Index.PolygonRoundComplexFrame
import all JainFirst.Unconditional.Polygon.Index.PolygonRoundComplexFrame
public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGaugeCore
public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonPhaseTransport
public import JainFirst.Unconditional.Polygon.Index.PolygonEndCapReference
public import JainFirst.Unconditional.Polygon.Index.GraphCappedClass
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
public import JainFirst.Floer.DeterminantBoundaryDegree
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGaugeCore
import all JainFirst.Unconditional.Polygon.Index.GraphCappedClass
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.AffineAnchoredEndCharts
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.Polygon

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.TorusLuneSymmetry
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
import Mathlib.Topology.Piecewise
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-! Rotation frames on filled discs and continuous removal of the selected
polygon end cutoff. The cutoff homotopy preserves total reality of the
literal selected boundary condition. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold MatrixGroups Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.DiscSobolev JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre


section ExtendPolygonGauge

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "P" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Sq" => (ChordInterval × ChordInterval)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
set_option quotPrecheck false in
local notation "Dₐ" => (selectedGeometry G φ a).polygonData n X d₀.val
set_option quotPrecheck false in
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
set_option quotPrecheck false in
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
set_option quotPrecheck false in
local notation "Q" => FloerGeometry.expand (selectedGeometry G φ a) n X d₀.val
local notation "B" i:max => FloerGeometry.stripDataAtEnd (Base) X i
local notation "XL" i:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic Dt).isNondegenerate
local notation "Y" => Fibre →L[ℝ] (Fin rk → ℂ)
set_option quotPrecheck false in
local notation "p₀" => u.toFun 0

set_option quotPrecheck false in
local notation "Filled" => FilledPolygon (Q)
  ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)


/-- The filled rotation read in the preferred complex tangent coordinates. -/
@[expose] def roundPhysicalCoordinates
    (U : Filled) (R : C(closedDisc, Dt → SO₃)) (w : closedDisc) : Fibre ≃L[ℝ] (Dt → ℂ) :=
  roundRotationCoordinates p₀ U.map R w

/-- Changes between the original tube and the extending rotation are real
isomorphisms of the single reference fibre. -/
private theorem polygonRotationChange_isInvertible
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (w : d₀.val.surface) :
    (fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))).IsInvertible := by
  let S := polygonRotationChange M R w
  let e : Fibre ≃L[ℝ] Fibre := graphPolygonRotationTangent p₀ S
  have hs := polygonRotationChange_fixes M U hU R hR w
  refine ⟨e,ContinuousLinearMap.ext fun v ↦ ?_⟩
  exact (fixedRotationFrame_apply p₀ S hs v).symm

/-- The selected side plane in the continuous physical rotation frame. -/
def physicalSidePlane
    (R : C(closedDisc, Dt → SO₃)) (i : Fin (n + 1)) (w : d₀.val.surface) : Submodule ℝ Fibre :=
  (polygonPlanes M i w).comap (fixedRotationFrame p₀
    (fun j ↦ (polygonRotationChange M R w j : M₃))).toLinearMap

private theorem physicalSidePlane_map_rotationChange
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (i : Fin (n + 1)) (w : d₀.val.surface) :
    (physicalSidePlane M R i w).map
      (fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))).toLinearMap =
      polygonPlanes M i w := by
  obtain ⟨e,he⟩ := polygonRotationChange_isInvertible M U hU R hR w
  change ((polygonPlanes M i w).comap (fixedRotationFrame p₀
    (fun j ↦ (polygonRotationChange M R w j : M₃))).toLinearMap).map _ = _
  rw [← he]
  exact Submodule.map_comap_eq_of_surjective e.surjective (polygonPlanes M i w)

private theorem selectedPhysicalGauge_map_physicalSidePlane
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (param : ChordInterval ⊕ ChordInterval) (i : Fin (n + 1)) (w : d₀.val.surface) :
    (physicalSidePlane M R i w).map (selectedPhysicalGauge M R param w).toLinearMap =
      (polygonPlanes M i w).map
        (Sum.elim (fun t ↦ scaledExcisionGauge M t w) (fun t ↦ roundBodyGauge M t w) param).toLinearMap := by
  change (physicalSidePlane M R i w).map
      ((Sum.elim (fun t ↦ scaledExcisionGauge M t w) (fun t ↦ roundBodyGauge M t w) param).toLinearMap ∘ₗ
        (fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))).toLinearMap) = _
  rw [Submodule.map_comp, physicalSidePlane_map_rotationChange M U hU R hR]

theorem selectedPhysicalGauge_physicalSidePlane_totallyReal
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (param : ChordInterval ⊕ ChordInterval) (i : Fin (n + 1)) (w : d₀.val.surface)
    (hw : (w : ℂ) ∈ d₀.val.side i) :
    IsMaximalTotallyReal (imagUnit rk)
      ((physicalSidePlane M R i w).map (selectedPhysicalGauge M R param w).toLinearMap) := by
  rw [selectedPhysicalGauge_map_physicalSidePlane M U hU R hR]
  cases param with
  | inl t => exact scaledExcisionGauge_polygonPlanes M t hw
  | inr t => exact roundBodyGauge_polygonPlanes M t hw

private theorem physicalSideRotation_eq
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (w : d₀.val.surface) (v : Fibre) :
    graphPolygonRotationTangent p₀ (M.A.transport.rotation w)
      (fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃)) v) =
    graphPolygonRotationTangent p₀ (R ((Q).embed w)) v := by
  let A := M.A.transport.rotation w
  let S := polygonRotationChange M R w
  have hs := polygonRotationChange_fixes M U hU R hR w
  rw [fixedRotationFrame_apply p₀ S hs]
  let dRot (q : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ Iₛ (TiltedTorus.productRotation A) q
  have hc := rotationTangent_comp p₀ A S v
  change dRot (TiltedTorus.productRotation S p₀) (graphPolygonRotationTangent p₀ S v) = _ at hc
  have hd : dRot p₀ (graphPolygonRotationTangent p₀ S v) =
      graphPolygonRotationTangent p₀ (fun j ↦ A j * S j) v :=
    (congrArg (fun q : P ↦ dRot q (graphPolygonRotationTangent p₀ S v)) hs).symm.trans hc
  have hAS : (fun j ↦ A j * S j) = R ((Q).embed w) := by
    funext j
    simp [A,S,polygonRotationChange]
  calc
    _ = dRot p₀ (graphPolygonRotationTangent p₀ S v) :=
      graphPolygonRotationTangent_apply p₀ A (graphPolygonRotationTangent p₀ S v)
    _ = _ := hd.trans (congrArg (fun s : Dt → SO₃ ↦ (graphPolygonRotationTangent p₀ s v : Fibre)) hAS)

/-- A side plane in the round extending frame is the literal derivative
plane of the graph brane in the ambient complex coordinates. -/
theorem physicalSidePlane_map_roundCoordinates
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (i : Fin (n + 1))
    (w : d₀.val.surface) (hw : (w : ℂ) ∈ d₀.val.side i)
    (p : (NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).carrier)
    (hp : (NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).embedding p =
      U.map ((Q).embed w)) :
    (physicalSidePlane M R i w).map (roundPhysicalCoordinates (u := u) U R ((Q).embed w)).toLinearMap =
      graphBraneComplexPlane G φ (FloerGeometry.sideLabels X i) p := by
  let Br := NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))
  have hB := graphBranes_valid G φ (V2.decoration (FloerGeometry.sideLabels X i))
  let : IsManifold Br.model ∞ Br.carrier := hB.1
  let y := U.map ((Q).embed w)
  let e : Fibre ≃L[ℝ] (Dt → ℂ) :=
    (potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv (by simp) y
  let rot : Fibre ≃L[ℝ] Fibre := graphPolygonRotationTangent p₀ (R ((Q).embed w))
  let changeFrame := fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))
  have hy₀ : y = u.toFun w := by
    change U.map ((Q).embed w) = u.toFun w
    rw [U.map_eq, hU]
  have hy : M.A.rotatedCentre w = y :=
    (M.A.transport.rotation_base_eq w w.property).trans hy₀.symm
  have hmem (v : Fibre) : v ∈ physicalSidePlane M R i w ↔ Br.TangentAt y (rot v) := by
    change changeFrame v ∈ polygonPlanes M i w ↔ _
    rw [polygonPlanes, GraphPolygonReferenceField.planes_mem G φ (FloerGeometry.sideLabels X) M.A u.onSide hw,
      physicalSideRotation_eq M U hU R hR, hy]
    change Br.TangentAt y (rot v) ↔ Br.TangentAt y (rot v)
    rfl
  let L : Submodule ℝ Fibre := (mfderiv Br.model Iₛ Br.embedding p).range
  have hL : (physicalSidePlane M R i w).map rot.toLinearMap = L := by
    ext v
    rw [Submodule.mem_map_equiv, hmem]
    change Br.TangentAt y (rot (rot.symm v)) ↔ v ∈ L
    rw [rot.apply_symm_apply]
    exact tangentAt_iff_mem_tangent Br hB.2.1.isEmbedding.injective p hp v
  change (physicalSidePlane M R i w).map (e.toLinearMap ∘ₗ rot.toLinearMap) = _
  rw [Submodule.map_comp, hL, graphBraneComplexPlane]
  rw [(potentialSphereCoordinates Dt).range_mfderiv_diffeomorph_comp (by simp)]
  let ep : Fibre ≃L[ℝ] (Dt → ℂ) :=
    (potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv (by simp) (Br.embedding p)
  change L.map e.toLinearMap = L.map ep.toLinearMap
  let df (q : P) : Fibre →L[ℝ] (Dt → ℂ) := mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) q
  have he : e.toContinuousLinearMap = df (Br.embedding p) :=
    (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _).trans (congrArg df hp.symm)
  have hep : ep.toContinuousLinearMap = df (Br.embedding p) :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _
  exact congrArg (fun L' : Fibre →L[ℝ] (Dt → ℂ) ↦ L.map L'.toLinearMap) (he.trans hep.symm)

/-- The selected geometry has the original base end charts. -/
private theorem selectedEndChart_eq_base (i : Fin (n + 1)) : ((Dₐ).endChart i) = (Kd).endChart i := by
  rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]

private theorem originalCollar_eq_harmonic (i : Fin (n + 1)) (r t : ChordInterval) (hr : r ≠ 0) :
    (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) = ((Rh).chart i).positivePoint (-Real.log (r : ℝ)) t := by
  rw [originalEndCollar_eq_chart _ (q := (r,t)) hr]
  have hc : collarStripPoint i (r,t) ∈ Floer.closedStrip := (collarStripPoint_mem i (r,t)).2
  have h := JainFirst.Unconditional.Polygon.Recover.selected_endChart_eq_harmonic
    (G := G) (φ := φ) (X := X) (hn := hn) a d₀.val i hc
  simpa only [StripLikeEnd.positivePoint, collarStripPoint, neg_neg] using h

private theorem originalCollar_coordinate (i : Fin (n + 1)) (r t : ChordInterval) (hr : r ≠ 0) :
    (Rh).chartCoordinate i (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) = collarStripPoint i (r,t) := by
  rw [originalCollar_eq_harmonic (G := G) (φ := φ) (a := a) (X := X) (hn := hn) i r t hr]
  have hc : collarStripPoint i (r,t) ∈ Floer.closedStrip := (collarStripPoint_mem i (r,t)).2
  simpa only [StripLikeEnd.positivePoint, neg_neg, collarStripPoint] using (Rh).chartCoordinate_chart i hc

private theorem originalCollar_depth (i : Fin (n + 1)) (r t : ChordInterval) (hr : r ≠ 0) :
    (Rh).endDepth i (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) = -Real.log (r : ℝ) := by
  rw [endDepth_eq_signed, originalCollar_coordinate (hn := hn) i r t hr]
  by_cases hi : i = 0 <;> simp [collarStripPoint, signedStripTailLength, hi]

/-- The circle of the analytic cap fills the same oriented boundary plane
as the actual expanded polygon after collapsing the finite cap collars. -/
theorem exists_selectedCollapse_plane_match
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (γ : SelectedCapPaths M)
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w)
    (hE : ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t) :
    ∃ (L : ℝ) (cut : ExcisionCut M L) (b : C(Circle, Circle)), Circle.degree b.toBasedLoop = 1 ∧
      ∀ w : Circle,
        (∃ (i : Fin (n + 1)) (z : d₀.val.surface), (z : ℂ) ∈ d₀.val.side i ∧ boundaryInclusion (b w) = (Q).embed z ∧
          circlePlanes (excisionLoop M γ cut) w = (physicalSidePlane M R i z).map (F (Sum.inl 1,(Q).embed z)).toLinearMap) ∨
        (∃ i t, boundaryInclusion (b w) = (Q).endBoundary i t ∧
          circlePlanes (excisionLoop M γ cut) w =
            (((excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t).toLinearMap)).map
              (F (Sum.inl 1,(Q).endBoundary i t)).toLinearMap) := by
  let start (i : Fin (n+1)) := selectedDeepDepth M i + 2
  obtain ⟨K,_,b₀,hb₀,_,hCover,hCollapse⟩ := exists_expandedCapCollapse_of_polar Dₐ Q
    (JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_expand_embed G φ a hn X d₀.val) start
  let L₀ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.log (b₀ i))
  let L := max (L₀ + 1) (excisionThreshold M)
  let l := Real.exp (-L)
  let cut := standardCut M (le_max_right _ _ : excisionThreshold M ≤ L)
  have hl (i : Fin (n+1)) : l < b₀ i := by
    change Real.exp (-L) < b₀ i
    rw [← Real.exp_log (hb₀ i).1, Real.exp_lt_exp]
    have h := Finset.le_sup' (fun j ↦ -Real.log (b₀ j)) (Finset.mem_univ i)
    change -Real.log (b₀ i) ≤ L₀ at h
    linarith [le_max_left (L₀ + 1) (excisionThreshold M)]
  have hl₀ : 0 < l := Real.exp_pos _
  obtain ⟨f,b,hCore,hCollar,hb,hdeg⟩ := hCollapse L hl
  refine ⟨L,cut,b,hdeg,fun w ↦ ?_⟩
  have hbw : boundaryInclusion (b w) = f (boundaryInclusion w) := Subtype.ext (hb w)
  have hCapEnd (i : Fin (n+1)) (r t : ChordInterval)
      (hw : boundaryInclusion w = originalEndCollar ((Dₐ).endChart i) (r,t))
      (hr : (r : ℝ) ≤ l) :
      boundaryInclusion (b w) = (Q).endBoundary i (collapsedCollarTime l r t) := by
    rw [hbw, hw, hCollar,collapsedCollarRadius_eq_zero hl₀.le (hl i) hr, (Q).endCollar_zero]
  by_cases hp : ∃ i, (w : ℂ) = d₀.val.puncture i
  · obtain ⟨i,hi⟩ := hp
    have he : boundaryInclusion w = originalEndCollar ((Dₐ).endChart i) (0,0) :=
      Subtype.ext (hi.trans (originalEndCollar_zero ((Dₐ).endChart i) 0).symm)
    right
    refine ⟨i,capChordParameter 0,?_,(geometricCap_mapped_eq_excisionLoop_at_puncture M U R hR γ cut F hE
      (Sum.inl 1) i w hi).symm⟩
    simpa only [collapsedCollarTime_zero] using hCapEnd i 0 0 he hl₀.le
  have hwS : (w : ℂ) ∈ d₀.val.surface := ⟨circle_mem_closedDisc w, fun ⟨i,hi⟩ ↦ hp ⟨i,hi.symm⟩⟩
  let wz : d₀.val.surface := ⟨w,hwS⟩
  by_cases hdeep : ∃ i, L ≤ (Rh).endDepth i (w : ℂ)
  · obtain ⟨i,hi⟩ := hdeep
    have hd : (selectedEndModel M i).start < (Rh).endDepth i w := by
      linarith [cut.cap i, cut.start_add_four_lt i]
    have hHalf : (Rh).chartCoordinate i w ∈ endHalfStrip (decide (i = 0)) :=
      endHalfStrip_of_deep M i ((Rh).chartCoordinate_mem_closedStrip i hwS) (by rwa [← endDepth_eq_signed])
    obtain ⟨⟨r,t⟩,hr,hrw⟩ := exists_originalEndCollar_eq ((Dₐ).endChart i) hHalf
    have hw' : boundaryInclusion w = originalEndCollar ((Dₐ).endChart i) (r,t) := by
      apply Subtype.ext
      exact (hrw.trans (by rw [selectedEndChart_eq_base]; exact endChart_chartCoordinate M hwS hd)).symm
    have hs : L ≤ -Real.log (r : ℝ) := hi.trans_eq (by
      rw [show (w : ℂ) = (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) from congrArg Subtype.val hw',
        originalCollar_depth (hn := hn) i r t hr])
    have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun e ↦ hr (Subtype.ext e.symm))
    have hrl : (r : ℝ) ≤ l := by
      rw [← Real.exp_log hr', Real.exp_le_exp]
      linarith
    right
    refine ⟨i,collapsedCollarTime l r t,hCapEnd i r t hw' hrl,?_⟩
    exact (geometricCap_mapped_eq_excisionLoop M U R hR γ cut F hE (Sum.inl 1) i r t hr hrl w
      ((congrArg Subtype.val hw').trans (originalCollar_eq_harmonic (G := G) (φ := φ) (a := a) (X := X) (hn := hn) i r t hr)) hi).symm
  have hle (i : Fin (n+1)) : (Rh).endDepth i w ≤ L := (lt_of_not_ge (fun h ↦ hdeep ⟨i,h⟩)).le
  obtain ⟨j,hj⟩ := exists_side_of_mem d₀.val hwS (circle_mem_discBoundary w)
  have hSame (he : boundaryInclusion (b w) = (Q).embed wz) :
      ∃ (i : Fin (n + 1)) (z : d₀.val.surface), (z : ℂ) ∈ d₀.val.side i ∧ boundaryInclusion (b w) = (Q).embed z ∧
        circlePlanes (excisionLoop M γ cut) w = (physicalSidePlane M R i z).map (F (Sum.inl 1,(Q).embed z)).toLinearMap := by
    refine ⟨j,wz,hj,he,?_⟩
    rw [excisionLoop_polygon_of_le_cap M γ cut hj hle, hF, selectedPhysicalGauge_map_physicalSidePlane M U hU R hR,
      Sum.elim_inl, scaledExcisionGauge_one]
  rcases hCover wz with hInK | ⟨i,q,hq,hqw⟩
  · exact Or.inl (hSame (hbw.trans (hCore ⟨w,hInK⟩)))
  obtain ⟨⟨r,t⟩,hr,hrw⟩ := exists_originalEndCollar_eq ((Dₐ).endChart i) hq
  have he : boundaryInclusion w = originalEndCollar ((Dₐ).endChart i) (r,t) :=
    Subtype.ext ((hrw.trans hqw).symm)
  have hdep : (Rh).endDepth i w = -Real.log (r : ℝ) := by
    rw [show (w : ℂ) = (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) from congrArg Subtype.val he]
    exact originalCollar_depth (hn := hn) i r t hr
  have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun e ↦ hr (Subtype.ext e.symm))
  have hrl : l < (r : ℝ) := by
    rw [show l = Real.exp (-L) from rfl, ← Real.exp_log hr', Real.exp_lt_exp]
    linarith [lt_of_not_ge (fun h ↦ hdeep ⟨i,h⟩), hdep]
  by_cases hfb : b₀ i ≤ (r : ℝ)
  · apply Or.inl ∘ hSame
    rw [hbw, he, hCollar, collapsedCollarRadius_eq_self hl₀.le (hl i) hfb,
      collapsedCollarTime_of_le hl₀ hrl.le, (Q).endCollar_of_ne i hr]
    exact congrArg (Q).embed (Subtype.ext
      ((originalEndCollar_of_ne _ hr t).symm.trans (hrw.trans hqw)))
  have hrb : (r : ℝ) < b₀ i := lt_of_not_ge hfb
  let r' := collapsedCollarRadius (b₀ i) l r
  have hr'₀ : r' ≠ 0 := collapsedCollarRadius_ne_zero hl₀.le (hl i) hrl
  have hr'pos : 0 < (r' : ℝ) := lt_of_le_of_ne r'.property.1 (fun e ↦ hr'₀ (Subtype.ext e.symm))
  have ht := collarBoundary_time_end ((Dₐ).endChart i) (q := (r,t)) hr
    (hrb.trans_le ((hb₀ i).2.1.trans (by norm_num)))
    ((congrArg Subtype.val he) ▸ circle_mem_discBoundary w)
  let v : d₀.val.surface := localCollarPoint (D := Dₐ) i r' t
  have hv : (v : ℂ) = (originalEndCollar ((Dₐ).endChart i) (r',t) : ℂ) :=
    (originalEndCollar_of_ne _ hr'₀ t).symm
  have hside : (v : ℂ) ∈ discBoundary :=
    hv.symm ▸ originalEndCollar_at_side ((Dₐ).endChart i) hr'₀ ht
  obtain ⟨j',hj'⟩ := exists_side_of_mem d₀.val v.property hside
  have hNew : boundaryInclusion (b w) = (Q).embed v := by
    rw [hbw, he, hCollar,collapsedCollarTime_of_le hl₀ hrl.le, (Q).endCollar_of_ne i hr'₀]
    rfl
  have hdp : selectedDeepDepth M i + 1 ≤ (Rh).endDepth i w := by
    have hh := Real.log_le_log hr' (hrb.le.trans (hb₀ i).2.2)
    rw [Real.log_exp] at hh
    change Real.log (r : ℝ) ≤ -(selectedDeepDepth M i + 2) at hh
    linarith [hdep]
  have hdp' : selectedDeepDepth M i + 1 ≤ (Rh).endDepth i v := by
    rw [hv, originalCollar_depth (hn := hn) i r' t hr'₀]
    linarith [hdp, hdep, Real.log_le_log hr'pos (collapsedCollarRadius_le (b₀ i) l r)]
  have hp0 : (selectedEndModel M i).start < (Rh).endDepth i v :=
    selectedDeep_start_lt M i hdp'
  obtain ⟨bSide,hB,hModel⟩ := polygonPlanes_map_endC_eq_model M i hj' hp0
  have hTime : ((Rh).chartCoordinate i w).2 = if bSide then 1 else 0 := by
    rw [show (w : ℂ) = (originalEndCollar ((Dₐ).endChart i) (r,t) : ℂ) from congrArg Subtype.val he,
      originalCollar_coordinate (hn := hn) i r t hr]
    rw [hv, originalCollar_coordinate (hn := hn) i r' t hr'₀] at hB
    exact hB
  apply Or.inl
  refine ⟨j',v,hj',hNew,?_⟩
  rw [excisionLoop_neck_eq_model M γ cut hj hdp (hle i) bSide hTime, hF,
    selectedPhysicalGauge_map_physicalSidePlane M U hU R hR, Sum.elim_inl, scaledExcisionGauge_one,
    excisionGauge_deep M v.property hdp']
  let A := (excisionCapGauge M i).toLinearMap
  let C := ((selectedEndModel M i).C ((Rh).chartCoordinate i (v : ℂ))).toLinearMap
  change ((selectedEndModel M i).c.planes bSide 0).map A =
    (polygonPlanes M j' (v : ℂ)).map (A.comp C)
  have heq : (polygonPlanes M j' (v : ℂ)).map C =
      (selectedEndModel M i).c.planes bSide ((Rh).chartCoordinate i (v : ℂ)).1 := hModel
  rw [Submodule.map_comp, heq]
  cases bSide <;> rfl

end ExtendPolygonGauge
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_selectedCollapse_plane_match
