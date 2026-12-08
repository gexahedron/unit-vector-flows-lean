module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameFeatureBound
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureReadback
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-! Uniform held-scale feature jets for the same actual ordinary/base
row and its original fixed marked lift. This bound reads the primary
time, position and matrix, not a derivative of a new Gram frame. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s
local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Feature" => RoundGraphSpatialFeature E
local notation "b" => c.2.2
local notation "side" => c.2.1

/-- The actual same-W primary feature has held-scale first derivatives
bounded by C(1+dil), before the scale and attaching node. The derivative
uses the genuine physical closed strip and either actual coordinate
direction; on the strip arm the additional bound follows with 3C. -/
theorem exists_ordinaryW_markedFrame_primary_feature_derivative_bound
    (hw : StageWeight G φ P δ) :
    ∃ C ≥ (0 : ℝ), ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε),
      let m := ordinaryDiscFaceCore b node hε
      let T := ((W.ordinary s).frames c).transport node ε hε
      let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T
      let d := discCoordinate side node ε
      DifferentiableOn ℝ χ Floer.closedStrip ∧
      ∀ p ∈ Floer.closedStrip, ‖sideCoordinate side node p‖ < 1/8 →
        ∀ dir : Point, (dir = (1,0) ∨ dir = (0,1)) →
          ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ ≤ C * (1 + ‖fderiv ℝ d p (1,0)‖) ∧
          (ε ≤ radialRadius ε (sideCoordinate side node p)^2 →
            ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ ≤ 3*C) := by
  let B := (W.ordinary s).frames c
  let p₀ : ℂ := (fibreDisc b).mark
  let K := Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ)
  let H : ℝ × ℂ → Feature := fun q ↦
    (q.1,(fun d ↦ ofLp (ordinaryUnwoundDisc b q.2 d : Vec3)),fun d ↦ B.fixedLift d q.2)
  let L : ℝ × ℂ → ℝ × ℂ := fun q ↦ (q.1,p₀*q.2)
  have hp₀ : ‖p₀‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  have hL : MapsTo L K K := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change p₀*q.2 ∈ closedDisc
    rw [closedDisc,mem_closedBall_zero_iff,norm_mul,hp₀,one_mul]
    exact mem_closedBall_zero_iff.1 hq.2
  have hLs : ContDiff ℝ ∞ L := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hR : ContDiffOn ℝ ∞
      (fun q : ℂ ↦ (fun d ↦ ofLp (ordinaryUnwoundDisc b q d : Vec3))) closedDisc :=
    contDiffOn_pi.2 fun d ↦ by
      have hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
          (fun q ↦ ordinaryUnwoundDisc b q d) closedDisc :=
        (contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun y : Pt ↦ y d)).comp_contMDiffOn
          (ordinaryUnwoundDisc_smooth b)
      exact (contMDiff_unitSphere_raw.comp_contMDiffOn hC).contDiffOn
  have hSnd : MapsTo (Prod.snd : ℝ × ℂ → ℂ) K closedDisc := fun _ h ↦ h.2
  have hH : ContDiffOn ℝ ∞ H K := contDiff_fst.contDiffOn.prodMk
    ((hR.comp contDiff_snd.contDiffOn hSnd).prodMk
      ((contDiffOn_pi.2 B.fixedLift_smooth).comp contDiff_snd.contDiffOn hSnd))
  obtain ⟨C,hC,hDer⟩ := exists_markedPuncture_fixedCayleyFeature_direction_bound (H ∘ L)
    (hH.comp hLs.contDiffOn hL)
  refine ⟨C,hC,fun node ε hε ↦ ?_⟩
  let T := B.transport node ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ (ordinaryDiscFaceCore b node hε) T
  let k : Point → Feature := fun q ↦ (H ∘ L) (q.2,discCoordinate side node ε q)
  have hHam := retainedNativeDiscAxes_hamiltonian hw c.1
  have hχ : EqOn χ k Floer.closedStrip :=
    ordinary_native_feature_readback_fixedLift b hHam B.fixedLift node ε hε T
      (B.matrix_readback node ε hε)
  obtain ⟨hk,hJet⟩ := hDer side node hε
  refine ⟨hk.congr hχ,fun p hp hCore dir hd ↦ ?_⟩
  have hBoth := hJet p hp hCore dir hd
  have hEq : fderivWithin ℝ χ Floer.closedStrip p =
      fderivWithin ℝ k Floer.closedStrip p :=
    fderivWithin_congr hχ (hχ hp)
  constructor
  · rw [hEq]
    exact hBoth
  · intro hArm
    rw [hEq]
    refine hBoth.trans ?_
    calc
      _ ≤ C * (1 + 2) := mul_le_mul_of_nonneg_left
        (add_le_add_right (markedPuncture_stripCore_cayleyDilation_le_two side node hε hp hCore hArm) 1)
        hC
      _ = 3 * C := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_markedFrame_primary_feature_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_markedFrame_primary_feature_derivative_bound
