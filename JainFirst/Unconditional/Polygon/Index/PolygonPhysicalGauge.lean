module

public import JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGaugeCore
public import JainFirst.Unconditional.Polygon.Index.PolygonRoundComplexFrame
public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonRoundComplexFrame
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGaugeCore
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
import all JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.Cards.ClassInvariant3Collars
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

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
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

/-- The extending gauges are isomorphisms on the whole filled disc. -/
theorem selectedPhysicalGauge_extension_isInvertible
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w)
    (hE : ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t)
    (param : ChordInterval ⊕ ChordInterval) (w : closedDisc) : (F (param,w)).IsInvertible := by
  have hI : Injective (F (param,w)) := by
    by_cases hw : w ∈ range (Q).embed
    · obtain ⟨z,rfl⟩ := hw
      rw [hF]
      let S := polygonRotationChange M R z
      have hs := polygonRotationChange_fixes M U hU R hR z
      have hR' : Injective (fixedRotationFrame p₀ (fun j ↦ (S j : M₃))) := by
        intro v v' hv
        rw [fixedRotationFrame_apply p₀ S hs, fixedRotationFrame_apply p₀ S hs] at hv
        exact (graphPolygonRotationTangent p₀ S).injective hv
      cases param with
      | inl t => exact (scaledExcisionGauge_injective M t z.property).comp hR'
      | inr t => exact (roundBodyGauge_injective M t z).comp hR'
    · rw [(Q).range_embed, mem_compl_iff, not_not] at hw
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hw
      change Injective (F (param,(Q).endBoundary i t))
      rw [hE]
      have h := geometricCapReadout_invertible M U R hR i t
      obtain ⟨e,he⟩ := h
      rw [← he]
      exact (excisionCapGauge_injective M i).comp e.injective
  have hd : Module.finrank ℝ Fibre = Module.finrank ℝ (Fin rk → ℂ) := by
    rw [finrank_fibre, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [mul_comm]
  have hS : Surjective (F (param,w)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (F (param,w)).toLinearMap)).1 hI
  exact ⟨(LinearEquiv.ofBijective ((F (param,w)).toLinearMap) ⟨hI,hS⟩).toContinuousLinearEquiv,rfl⟩

/-- The round complex frame produced by the actual extending excision gauge. -/
theorem exists_selectedPhysicalComplexFrame
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w)
    (hE : ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t) :
    ∃ (e : (Fin rk → ℂ) ≃L[ℂ] (Dt → ℂ))
      (A : ∀ w : closedDisc, (Dt → ℂ) ≃L[ℂ] (roundComplexTangentCore Dt).Fiber (U.map w)),
      (realSubspace rk).map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = roundReferencePlane Dt ∧
      (∀ v, Continuous (fun w : closedDisc ↦ (⟨U.map w, A w v⟩ : (roundComplexTangentCore Dt).TotalSpace))) ∧
      ∀ w v, A w (e (F (Sum.inr 0,w) v)) = roundRotationCoordinates p₀ U.map R w v := by
  let g : C(closedDisc,Y) := ⟨fun w ↦ F (Sum.inr 0,w),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg (w : closedDisc) : (g w).IsInvertible :=
    selectedPhysicalGauge_extension_isInvertible M U hU R hR F hF hE (Sum.inr 0) w
  have hG (w : closedDisc) (v : Fibre) : g w ((J₀).toEndomorphism p₀ v) = Complex.I • g w v :=
    selectedPhysicalGauge_extension_round_complex M U hU R hR F hF w v
  exact exists_roundComplexFrame_of_rotationGauge p₀ U.map R hR g hg hG

end ExtendPolygonGauge
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_selectedPhysicalComplexFrame
