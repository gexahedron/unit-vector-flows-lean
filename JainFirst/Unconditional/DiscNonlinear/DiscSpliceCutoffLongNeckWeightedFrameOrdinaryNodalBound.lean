module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameActualFeatureBound
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameFiniteGramBound
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWMarkedNodalLift
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformFeatures

/-! The actual finite nodal lift supplied by the same ordinary/base W:
its uniform frame and directional derivative bounds follow from the
original zero-fibre Gram domain and genuine compact marked lift. This
does not extend the brane-tangent lift to arbitrary interior variations. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (x : mixedStageChord G (P.data s) s) (side : Bool) (b : OrdinaryFaceFibre G φ P s x side)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => RoundGraphSpatialFeature E
local notation "Primary" => (Feature × Fibre)
local notation "Axis" => nativeDiscNeckAxisSpace G φ (stage := s) side
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B" => (if side then nativeStageBrane s else B₀)
local notation "c" => (show RetainedOrdinaryDiscCarrier P s from ⟨x,side,b⟩)
local notation "tag" => (show RetainedOrdinaryDiscTag P from ⟨s,c⟩)
local notation "p₀" => (1,sideTime side)
local notation "h₀" => (one_pos : (0 : ℝ) < 1)
local notation "m₀" => ordinaryDiscFaceCore b 0 h₀

/-- The compact zero-displacement primary range sits in the literal
retained fixed Gram domain. It is a slice of the actual scaled
feature support, not the entire reference time/disc product. -/
private theorem exists_ordinaryW_nodal_zero_feature_support
    (hw : StageWeight G φ P δ) :
    ∃ K : Set Feature, IsCompact K ∧
      (∀ q ∈ K, (q,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ m₀) ∧
      ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
        let m := ordinaryDiscFaceCore b node hε
        let T := ((W.ordinary s).frames c).transport node ε hε
        ∀ p ∈ Floer.closedStrip, mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T p ∈ K := by
  obtain ⟨r,S,hr,_,hS,hUse⟩ := W.exists_ordinary_scaled_compact_support hw
  let π := nativeDiscScaledSpatialPrimary (E := E)
  let S₀ : Set Primary := π '' S tag
  let M₀ : Set Primary := {q | q.2 = (0 : Fibre)}
  let K : Set Feature := Prod.fst '' (S₀ ∩ M₀)
  have hπ : Continuous π := by unfold π nativeDiscScaledSpatialPrimary; fun_prop
  have hS₀ : IsCompact S₀ := (hS tag).image hπ
  have hM₀ : IsClosed M₀ := isClosed_eq continuous_snd continuous_const
  have hK : IsCompact K := (hS₀.inter_right hM₀).image continuous_fst
  have hDomain : S₀ ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ m₀ :=
    Set.image_subset_iff.mpr (hUse tag 0 1 h₀ le_rfl).1
  refine ⟨K,hK,?_ ,fun node ε hε hε₁ p hp ↦ ?_⟩
  · rintro q ⟨z,⟨hz,hz₀⟩,rfl⟩
    have he : ((z.1,(0 : Fibre)) : Primary) = z := Prod.ext rfl hz₀.symm
    rw [he]
    exact hDomain hz
  · let m := ordinaryDiscFaceCore b node hε
    let T := ((W.ordinary s).frames c).transport node ε hε
    let j := mixedStageCompatibleCoreSpatialJetAt G Aₛ m T p
    let a := faceSourceFactor side node ε p
    let M : NativeDiscScaledSpatialInput E := (((j.1,(a • j.2.1,a • j.2.2)),a),0)
    have hM : M ∈ S tag :=
      (hUse tag node ε hε hε₁).2 p hp 0 (by simpa only [norm_zero] using hr.le)
    exact ⟨π M,⟨⟨M,hM,rfl⟩,rfl⟩,rfl⟩

/-- Uniform literal frame and derivative bounds for the finite nodal
lift already selected on the very same W. The source remains the
intrinsic brane tangent; the conclusion does not give the full-fibre
readback germ needed for arbitrary tails. -/
theorem exists_ordinaryWMarkNodalLift_actual_arm_frame_bounds
    (hw : StageWeight G φ P δ) (y : (B).carrier)
    (hy : (B).embedding y = x.val (sideEndpoint side)) :
    ∃ (R : (B).modelSpace →L[ℝ] Axis) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧
      (ordinaryWMarkedNodalAxes W s x side b (0,⟨1,h₀⟩,p₀)).comp R =
        ordinaryWMarkedNodalReadout W s x side b y ∧
      ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
        let m := ordinaryDiscFaceCore b node hε
        let T := ((W.ordinary s).frames c).transport node ε hε
        let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T
        let J (q : Feature) := (nativeDiscNeckFeatureTrace G φ Aₛ m₀ side q).comp R
        let A (p : Point) := (ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p)).comp R
        let DA (p : Point) := (fderiv ℝ J (χ p)).comp (fderivWithin ℝ χ Floer.closedStrip p)
        (∀ t v, A (t,sideTime side) v ∈
          (W.ordinaryMeasured s c node ε hε).native.chart.planes side t) ∧
        ∀ p ∈ Floer.closedStrip, ‖sideCoordinate side node p‖ < 1/8 →
          HasFDerivWithinAt A (DA p) Floer.closedStrip p ∧ ‖A p‖ ≤ M ∧
          ∀ dir : Point, (dir = (1,0) ∨ dir = (0,1)) →
            ‖DA p dir‖ ≤ C * (1 + ‖fderiv ℝ (discCoordinate side node ε) p (1,0)‖) ∧
            (ε ≤ radialRadius ε (sideCoordinate side node p)^2 → ‖DA p dir‖ ≤ 3*C) := by
  obtain ⟨R,hR,hTrace,_⟩ := exists_ordinaryWMarkedNodalAxisLift W s x side b hw y hy
  obtain ⟨K,hK,hDom,hUse⟩ := exists_ordinaryW_nodal_zero_feature_support W s x side b hw
  obtain ⟨M,hM,hGram⟩ := exists_markedNativeNodalLift_compact_feature_bounds G φ Aₛ m₀ side R hK hDom
  obtain ⟨C,hC,hFeature⟩ := exists_ordinaryW_markedFrame_primary_feature_derivative_bound W s c hw
  refine ⟨R,M,M*C,hM,mul_nonneg hM hC,hR,fun node ε hε hε₁ ↦ ?_⟩
  let m := ordinaryDiscFaceCore b node hε
  let T := ((W.ordinary s).frames c).transport node ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T
  let J (q : Feature) := (nativeDiscNeckFeatureTrace G φ Aₛ m₀ side q).comp R
  let A (p : Point) := (ordinaryWMarkedNodalAxes W s x side b (node,⟨ε,hε⟩,p)).comp R
  let DA (p : Point) := (fderiv ℝ J (χ p)).comp (fderivWithin ℝ χ Floer.closedStrip p)
  have hA : A = J ∘ χ := rfl
  obtain ⟨hDiffχ,hJet⟩ := hFeature node hε
  refine ⟨hTrace node ε hε,fun p hp hCore ↦ ?_⟩
  have hpK : χ p ∈ K := hUse node hε hε₁ p hp
  obtain ⟨hDiff,hVal,hDer⟩ := hGram (χ p) hpK
  have hActual : HasFDerivWithinAt A (DA p) Floer.closedStrip p := by
    rw [hA]
    exact hDiff.hasFDerivAt.comp_hasFDerivWithinAt p ((hDiffχ p hp).hasFDerivWithinAt)
  refine ⟨hActual,hVal,fun dir hDir ↦ ?_⟩
  have hDirBound : ‖DA p dir‖ ≤ M * ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ := by
    change ‖(fderiv ℝ J (χ p)) (fderivWithin ℝ χ Floer.closedStrip p dir)‖ ≤ _
    exact ((fderiv ℝ J (χ p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hDer (norm_nonneg _))
  obtain ⟨hMain,hStrip⟩ := hJet p hp hCore dir hDir
  let d : ℝ := ‖fderiv ℝ (discCoordinate side node ε) p (1,0)‖
  constructor
  · calc
      ‖DA p dir‖ ≤ M * ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ := hDirBound
      _ ≤ M * (C * (1 + d)) := mul_le_mul_of_nonneg_left hMain hM
      _ = (M * C) * (1 + d) := (mul_assoc M C (1 + d)).symm
  · intro hArm
    calc
      ‖DA p dir‖ ≤ M * ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ := hDirBound
      _ ≤ M * (3 * C) := mul_le_mul_of_nonneg_left (hStrip hArm) hM
      _ = 3 * (M * C) := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryWMarkNodalLift_actual_arm_frame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryWMarkNodalLift_actual_arm_frame_bounds
