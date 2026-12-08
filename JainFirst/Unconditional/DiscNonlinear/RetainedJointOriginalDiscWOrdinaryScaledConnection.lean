module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformNativeOperators
public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundScaledFeatures
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseAnalysis
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! The actual ordinary horizontal derivative in W's physical conformal
source frame. The held-fibre derivative is taken on the genuine closed
strip, not merely on an interior patch or on an auxiliary tube. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.StageGluing.Frames.BaseNeck (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => RoundGraphSpatialFeature E
local notation "Tg" => RetainedOrdinaryDiscTag P
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D

/-- The ordinary connection has a common bound in the very same source
frame and on the same physical fibre support as the actual native
tube operators. The literal within derivative also covers both edges. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_scaled_held_fibre_connection
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ) :
    ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
      ∀ (j : Tg) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let A := retainedNativeDiscAxes G φ axes εL j.1
        let m := ordinaryDiscFaceCore j.2.2.2 node hε
        let T := ((W.ordinary j.1).frames j.2).transport node ε hε
        let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
        let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre, ‖v‖ ≤ r →
          let f : Point → D → Vec3 := fun y ↦ ι (Q.tube.tube (y,v))
          let H := mixedStageCompatibleCoreSpatialHorizontal G φ A m (χ z,v)
          fderivWithin ℝ f Floer.closedStrip z = H.comp (fderivWithin ℝ χ Floer.closedStrip z) ∧
          ‖faceSourceFactor j.2.2.1 node ε z • fderivWithin ℝ f Floer.closedStrip z‖ ≤ C := by
  classical
  obtain ⟨r,C₀,hr,hrW,hC₀,hOps⟩ := W.exists_ordinary_uniform_native_tube_operators hw
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite Tg := by unfold RetainedOrdinaryDiscTag; infer_instance
  let _ := Fintype.ofFinite Tg
  have hJets (j : Tg) := exists_ordinaryDisc_actual_scaled_feature_derivative j.2.2.2
    (retainedNativeDiscAxes_hamiltonian hw j.2.1)
    ((W.ordinary j.1).frames j.2).fixedLift ((W.ordinary j.1).frames j.2).fixedLift_smooth
  choose B hB hJet using hJets
  let M := 1 + ∑ j : Tg, B j
  have hSum : 0 ≤ ∑ j : Tg, B j := Finset.sum_nonneg (fun j _ ↦ hB j)
  have hM : 0 < M := by dsimp [M]; linarith only [hSum]
  have hBM (j : Tg) : B j ≤ M := by
    have h : B j ≤ ∑ i : Tg, B i := Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ j)
    dsimp [M]
    linarith
  refine ⟨r,C₀*M,hr,hrW,mul_pos hC₀ hM,?_⟩
  intro j node ε hε hε₁
  dsimp only
  intro z hz v hv
  let A := retainedNativeDiscAxes G φ axes εL j.1
  let m := ordinaryDiscFaceCore j.2.2.2 node hε
  let T := ((W.ordinary j.1).frames j.2).transport node ε hε
  let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T
  let Φ := mixedStageCompatibleCoreSpatialAmbient G φ A m
  let f : Point → D → Vec3 := fun y ↦ ι (Q.tube.tube (y,v))
  let H := mixedStageCompatibleCoreSpatialHorizontal G φ A m (χ z,v)
  let d := fderivWithin ℝ χ Floer.closedStrip z
  let a := faceSourceFactor j.2.2.1 node ε z
  have hMap : EqOn f (fun y : Point ↦ Φ (χ y,v)) Floer.closedStrip := by
    intro y hy
    exact congrFun (hOps j node ε hε hε₁ y hy v hv).1 v
  have hd : HasFDerivWithinAt χ d Floer.closedStrip z :=
    (((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G A m T).differentiableOn
      (by simp)) z hz).hasFDerivWithinAt
  have hTag : HasFDerivAt (fun w : Feature ↦ (w,v))
      (ContinuousLinearMap.inl ℝ Feature Fibre) (χ z) := by
    convert (ContinuousLinearMap.inl ℝ Feature Fibre).hasFDerivAt.const_add ((0 : Feature),v) using 1
    funext w
    simp
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (χ z,v)) (χ z,v) :=
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ A m).differentiable (by simp) _).hasFDerivAt
  have hc := hΦ.comp_hasFDerivWithinAt z (hTag.comp_hasFDerivWithinAt z hd)
  have hWithin := hc.fderivWithin (uniqueDiffOn_closedStrip z hz)
  change fderivWithin ℝ (fun y : Point ↦ Φ (χ y,v)) Floer.closedStrip z =
    (fderiv ℝ Φ (χ z,v)).comp ((ContinuousLinearMap.inl ℝ Feature Fibre).comp d) at hWithin
  have hAssoc : (fderiv ℝ Φ (χ z,v)).comp
      ((ContinuousLinearMap.inl ℝ Feature Fibre).comp d) = H.comp d := by
    change _ = ((fderiv ℝ Φ (χ z,v)).comp (ContinuousLinearMap.inl ℝ Feature Fibre)).comp d
    exact (ContinuousLinearMap.comp_assoc (fderiv ℝ Φ (χ z,v))
      (ContinuousLinearMap.inl ℝ Feature Fibre) d).symm
  have hExact : fderivWithin ℝ f Floer.closedStrip z = H.comp d :=
    ((fderivWithin_congr' hMap hz).trans hWithin).trans hAssoc
  have hH : ‖H‖ ≤ C₀ := (hOps j node ε hε hε₁ z hz v hv).2.2.2.1
  have hb : a * ‖d‖ ≤ B j :=
    hJet j node ε hε hε₁ T (((W.ordinary j.1).frames j.2).matrix_readback node ε hε) z hz
  have ha : 0 ≤ a := (faceSourceFactor_pos j.2.2.1 node hε z).le
  refine ⟨hExact,?_⟩
  change ‖a • fderivWithin ℝ f Floer.closedStrip z‖ ≤ C₀*M
  rw [hExact,norm_smul,Real.norm_of_nonneg ha]
  calc
    _ ≤ a * (‖H‖ * ‖d‖) := mul_le_mul_of_nonneg_left (H.opNorm_comp_le d) ha
    _ = ‖H‖ * (a * ‖d‖) := by ring
    _ ≤ C₀ * B j := mul_le_mul hH hb (mul_nonneg ha (norm_nonneg _)) hC₀.le
    _ ≤ C₀ * M := mul_le_mul_of_nonneg_left (hBM j) hC₀.le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_scaled_held_fibre_connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_scaled_held_fibre_connection

end JainFirst.Unconditional.DiscNonlinear
