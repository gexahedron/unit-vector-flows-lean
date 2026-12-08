module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSectionOrdinaryPrescribed
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryExactBackground
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryGivenTube
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointSpatialTube
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain
public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundGeometry

/-! The actual retained fixed-scale completed data on each original
ordinary face, with the literal moving-plane tube and original coefficients. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 45000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := Fibre) 4
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

local notation "D" => Dart E
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Jets" => RoundGraphSpatialJetFeatures E

omit [DecidableEq E] in
private theorem ordinaryTube_uniformFrame_bound_of_heq
    {δ C : ℝ} {p q : Bool → ℝ → Submodule ℝ Fibre}
    {R : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ p}
    {T : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ q}
    (hp : p = q) (hEq : HEq R T)
    (hR : ∀ b ∈ R.region, ∀ z ∈ S,
      ∀ v : TangentSpace (sphereProductModel D) (stripMap (R.map b) z),
        ‖R.frame b z v‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (R.map b) z) v‖ ∧
        ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (R.map b) z) v‖ ≤
          C * ‖R.frame b z v‖) :
    ∀ b ∈ T.region, ∀ z ∈ S,
      ∀ v : TangentSpace (sphereProductModel D) (stripMap (T.map b) z),
        ‖T.frame b z v‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (T.map b) z) v‖ ∧
        ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (T.map b) z) v‖ ≤
          C * ‖T.frame b z v‖ := by
  subst q
  rw [← eq_of_heq hEq]
  exact hR

/-- One actual fibre radius before the node, scale and supplied frame
for this fixed original face. Output is the same physical completed
section on that exact radius; this is not a separate comparison chart. -/
theorem exists_retained_ordinary_disc_section_common_native_radius
    (a : OrdinaryFaceFibre G φ P s x upper) {δ : ℝ} (hw : StageWeight G φ P δ) :
    ∃ r₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∀ (r : ℝ), 0 < r → r ≤ r₀ →
      ∀ (node : ℝ) (ε : ℝ) (hε : 0 < ε)
        (T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened Aₓ)),
        ∃ Q : RetainedNativeDiscSection (P.data s) x B₀ (nativeStageBrane s)
          (ordinaryPreglue a node hε) δ,
          Q.tube.radius = r ∧
          Q.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore a node hε) T ∧
          Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₓ (ordinaryDiscFaceCore a node hε) T ∧
          ∀ b ∈ Q.chart.region, ∀ z ∈ S,
            ∀ (v : TangentSpace (sphereProductModel D) (stripMap (Q.chart.map b) z)),
              ‖Q.chart.frame b z v‖ ≤ C₀ *
                ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (Q.chart.map b) z) v‖ ∧
              ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (Q.chart.map b) z) v‖ ≤
                C₀ * ‖Q.chart.frame b z v‖ := by
  let reference := ordinaryDiscFaceCore a 0 (one_pos : (0:ℝ)<1)
  have hH := retainedNativeDiscAxes_hamiltonian hw x
  have href := ordinaryDiscFace_straightened_transport_midpoint a hH 0 (one_pos : (0:ℝ)<1)
  obtain ⟨U, rCap, hU, hrCap, hCommon⟩ :=
    exists_nativeDiscMidpoint_common_coefficientDomain G φ Aₓ reference
  obtain ⟨r₀, B, hr₀, hr₀Cap, hB, hGeom⟩ := exists_nativeDiscFixedMidpoint_uniform_spatialTube
    (stage := s) G φ Aₓ (x.val chordStart) rCap hrCap
  refine ⟨r₀, hr₀, B, hB, fun r hr hLe node ε hε T ↦ ?_⟩
  let m := ordinaryDiscFaceCore a node hε
  have hmid := ordinaryDiscFace_straightened_transport_midpoint a hH node hε
  obtain ⟨FibreTube, hradius, hTube, hMap, hEnds, hPlanes, hNorm⟩ :=
    hGeom r hr hLe m hmid T δ hw.1.le
  obtain ⟨hRange, hProd⟩ := hCommon m (href.trans hmid.symm) T
  have hProdR : U ×ˢ ball (0 : Fibre) FibreTube.radius ⊆
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m :=
    fun _ h ↦ hProd ⟨h.1, ball_subset_ball (hradius.trans_le (hLe.trans hr₀Cap)) h.2⟩
  obtain ⟨bg, hCompact, hJet⟩ := exists_ordinaryDisc_native_background hH a node hε T
  obtain ⟨Q, hP, hEq, hRad, hQT⟩ := exists_retained_ordinary_disc_section_on_supplied_tube
    a hw node hε T FibreTube hTube hMap hEnds hPlanes ⟨B,hB,hNorm⟩ U hU hRange hProdR bg hCompact hJet
  refine ⟨Q, hRad.trans hradius, hP, hQT.trans hTube, ?_⟩
  have hNormQ := ordinaryTube_uniformFrame_bound_of_heq hP.symm hEq.symm hNorm
  intro b hb z hz v
  have hb' : b ∈ Q.tube.region := by simpa only [Q.region_eq] using hb
  have hm : Q.tube.map b = Q.chart.map b := congrFun Q.map_eq b
  obtain ⟨hFwd, hInv⟩ := hNormQ b hb' z hz v
  -- Use model vectors explicitly so the native tangent base remains unchanged.
  have hframe := Q.frame_eq b z v
  have hVal :
      (tangentSpaceCastModel (sphereProductModel D) (stripMap (Q.tube.map b) z) v : Fibre) =
        tangentSpaceCastModel (sphereProductModel D) (stripMap (Q.chart.map b) z) v :=
    congrArg (fun f ↦ (tangentSpaceCastModel (sphereProductModel D) (stripMap f z) v : Fibre)) hm
  refine ⟨?_, ?_⟩
  · simpa only [hframe, hVal] using hFwd
  · simpa only [hframe, hVal] using hInv

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_ordinary_disc_section_common_native_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_ordinary_disc_section_common_native_radius

end JainFirst.Unconditional.DiscNonlinear
