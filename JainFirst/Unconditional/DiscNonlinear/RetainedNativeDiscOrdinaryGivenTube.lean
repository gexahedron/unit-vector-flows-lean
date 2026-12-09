module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSectionOrdinaryPrescribed
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCoefficientDomainLift
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSuppliedPairReadback
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinarySuppliedEnds
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSuppliedSpatialOffset
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSuppliedRetainedSection
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSuppliedNativeTrace

/-! The actual ordinary completed section on a fixed supplied native
tube and its original background, with full unreplaced physical data. -/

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

/-- Retain this exact S, original ordinary preglue, and its physical
coefficient functions in the completed chart and derivative. -/
theorem exists_retained_ordinary_disc_section_on_supplied_tube
    (a : OrdinaryFaceFibre G φ P s x upper) {δ : ℝ} (hw : StageWeight G φ P δ)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened Aₓ))
    (R : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore a node hε) T))
    (hTube : R.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₓ
      (ordinaryDiscFaceCore a node hε) T)
    (hMap : R.map 0 = (ordinaryDiscFaceCore a node hε).map)
    (hEnds : ∀ b t,
      R.map b (chordStart,t) = (ordinaryDiscFaceCore a node hε).map (chordStart,t) ∧
      R.map b (chordFinish,t) = (ordinaryDiscFaceCore a node hε).map (chordFinish,t))
    (hPlanes : ∀ b ∈ R.region, ∀ (side : Bool) (s₀ : ℝ)
      (v : TangentSpace (sphereProductModel D) (stripMap (R.map b) (s₀,if side then 1 else 0))),
        R.frame b (s₀, if side then 1 else 0) v ∈
          mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore a node hε) T side s₀ ↔
        (mixedStageBoundaryBrane G φ s side).TangentAt
          (stripMap (R.map b) (s₀, if side then 1 else 0)) v)
    (hNorm : ∃ B > (0 : ℝ), ∀ b ∈ R.region, ∀ z ∈ Floer.closedStrip,
      ∀ v : TangentSpace (sphereProductModel D) (stripMap (R.map b) z),
        ‖R.frame b z v‖ ≤ B * ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (R.map b) z) v‖ ∧
        ‖tangentSpaceCastModel (sphereProductModel D) (stripMap (R.map b) z) v‖ ≤ B * ‖R.frame b z v‖)
    (U : Set (RoundGraphSpatialFeature E)) (hU : IsOpen U)
    (hRange : range (mixedStageCompatibleCoreSpatialFeatures G Aₓ (ordinaryDiscFaceCore a node hε) T) ⊆ U)
    (hProdR : U ×ˢ ball (0 : Fibre) R.radius ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain
      G φ Aₓ (ordinaryDiscFaceCore a node hε))
    (bg : Point →ᵇ Jets)
    (hCompact : closure (range bg) ⊆ Prod.fst ⁻¹' range
        (mixedStageCompatibleCoreSpatialFeatures G Aₓ (ordinaryDiscFaceCore a node hε) T))
    (hJet : ∀ z ∈ Floer.closedStrip,
      bg z = mixedStageCompatibleCoreSpatialJetAt G Aₓ (ordinaryDiscFaceCore a node hε) T z) :
    ∃ Q : RetainedNativeDiscSection (P.data s) x B₀ (nativeStageBrane s)
      (ordinaryPreglue a node hε) δ,
      Q.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₓ (ordinaryDiscFaceCore a node hε) T ∧
      HEq Q.tube R ∧ Q.tube.radius = R.radius ∧ Q.tube.compactTube = R.compactTube := by
  let m := ordinaryDiscFaceCore a node hε
  have hH := retainedNativeDiscAxes_hamiltonian hw x
  obtain ⟨Uj, hUj, hG, hF, hBg⟩ :=
    exists_nativeDiscCoefficientDomainLift G φ Aₓ m T (P.data s).complexStructure
      R.radius U hU hRange hProdR bg hCompact
  have hCoe := nativeDiscSuppliedPairCoefficients G φ Aₓ m T (P.data s) δ
    hH R hTube U hRange hProdR bg hJet
  obtain ⟨hCentre, hExt, hSupp⟩ := ordinaryDiscSuppliedTube_original_centre_ends_and_support
    a node hε T R hMap hEnds
  let Gp := mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m (P.data s).complexStructure
  let Fp := mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ m (P.data s).complexStructure
  let K : Set Point := Icc (node-1/4) (node+1/4) ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨e, he⟩ := exists_supplied_spatial_weighted_centre_offset
    (P.data s) R bg Uj hBg Fp hF
    (fun z hz ↦ (hCoe z hz 0 (mem_ball_self R.radius_pos)).2) K hK hSupp
  have hBoundary b (hb : b ∈ R.region) (side : Bool) (q : ℝ) :
      stripMap (R.map b) (q, if side then 1 else 0) ∈
        (if side then nativeStageBrane s else B₀).support := by
    have hPhysical := nativeDiscSuppliedRegionalTrace R hTube hw.1.le b hb side q
    cases side
    · exact hPhysical
    · exact hPhysical
  exact exists_retained_native_disc_section_of_supplied_physical_data
    (P.data s) x B₀ (nativeStageBrane s)
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) hw.1
    (ordinaryPreglue a node hε) R hCentre hExt hBoundary
    (fun b hb q v ↦ hPlanes b (R.core_subset_region hb) false q v)
    (fun b hb q v ↦ hPlanes b (R.core_subset_region hb) true q v)
    hNorm bg Uj hUj Gp Fp hG hF hBg hCoe e he

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_ordinary_disc_section_on_supplied_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_ordinary_disc_section_on_supplied_tube

end JainFirst.Unconditional.DiscNonlinear
