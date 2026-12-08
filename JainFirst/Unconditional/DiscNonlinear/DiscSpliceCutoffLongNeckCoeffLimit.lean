module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficients
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryMidpointCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The genuinely scaled finite symbol is continuous at a frozen background
and has zero zeroth-order derivative there. The relation to the measured
ordinary row is through its exact source derivative, not a division by a
vanishing conformal factor. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "Dom" => (nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
  mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)

theorem nativeDiscScaledSpatial_zeroJet_fibre
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) (b : Features) (v : Fibre) :
    nativeDiscScaledSpatialZeroth G φ axes u J
      (show Input from (((b,(0,0)),0),v)) = 0 := by
  simpa only [zero_smul] using
    nativeDiscScaledSpatialZeroth_eq G φ axes u J 0 (show Jets from (b,(0,0))) v

theorem continuousOn_nativeDiscScaledSpatial_fibreDerivative
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContinuousOn (fiberDerivative (nativeDiscScaledSpatialZeroth G φ axes u J)) Dom := by
  have hDom : IsOpen Dom :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u).preimage
      (by unfold nativeDiscScaledSpatialPrimary; fun_prop)
  have hC : ContinuousOn (fun _ : Input ↦ ContinuousLinearMap.inr ℝ (Jets × ℝ) Fibre) Dom :=
    continuousOn_const
  have hZ := contDiffOn_nativeDiscScaledSpatialZeroth G φ axes u J
  have hD := (hZ.continuousOn_fderivWithin hDom.uniqueDiffOn (by simp)).clm_comp hC
  apply hD.congr
  intro w hw
  change fiberDerivative (nativeDiscScaledSpatialZeroth G φ axes u J) w =
    (fderivWithin ℝ (nativeDiscScaledSpatialZeroth G φ axes u J) Dom w).comp
      (ContinuousLinearMap.inr ℝ (Jets × ℝ) Fibre)
  rw [fiberDerivative,fderivWithin_of_isOpen hDom hw]

theorem nativeDiscScaledSpatial_zeroJet_fibreDerivative
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤) (b : Features)
    (hb : (b,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :
    fiberDerivative (nativeDiscScaledSpatialZeroth G φ axes u J)
      (show Input from (((b,(0,0)),0),0)) = 0 := by
  let Z := nativeDiscScaledSpatialZeroth G φ axes u J
  let q : Input := (((b,(0,0)),0),0)
  have hDom : IsOpen Dom :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u).preimage
      (by unfold nativeDiscScaledSpatialPrimary; fun_prop)
  have hq : q ∈ Dom := hb
  have hd := ((contDiffOn_nativeDiscScaledSpatialZeroth G φ axes u J).contDiffAt
    (hDom.mem_nhds hq)).differentiableAt (by simp)
  have h := hasFDerivAt_fiberDerivative Z (p := q) hd
  have he : (fun w : Fibre ↦ Z (q.1,w)) = fun _ : Fibre ↦ (0 : Fibre) :=
    funext (nativeDiscScaledSpatial_zeroJet_fibre G φ axes u J b)
  rw [he] at h
  exact h.fderiv.symm.trans (fderiv_const_apply _)

/-- Arbitrarily small scaled zeroth-order operator and principal difference
near the genuine frozen input, in the very same finite-coordinate model. -/
theorem nativeDiscScaledSpatial_frozen_slots_near
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (b : Features) (hb : (b,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u)
    {c : ℝ} (hc : 0 < c) :
    let q₀ : Input := (((b,(0,0)),0),0)
    ∀ᶠ q in 𝓝[Dom] q₀,
      ‖nativeDiscScaledSpatialPrincipal G φ axes u J q -
        nativeDiscScaledSpatialPrincipal G φ axes u J q₀‖ < c ∧
      ‖fiberDerivative (nativeDiscScaledSpatialZeroth G φ axes u J) q‖ < c := by
  let P := nativeDiscScaledSpatialPrincipal G φ axes u J
  let Z := nativeDiscScaledSpatialZeroth G φ axes u J
  let q₀ : Input := (((b,(0,0)),0),0)
  have hq : q₀ ∈ Dom := hb
  have hP : ContinuousWithinAt (fun q ↦ ‖P q - P q₀‖) Dom q₀ :=
    (((contDiffOn_nativeDiscScaledSpatialPrincipal G φ axes u J).continuousOn q₀ hq).sub
      continuousWithinAt_const).norm
  have hZ := (continuousOn_nativeDiscScaledSpatial_fibreDerivative G φ axes u J q₀ hq).norm
  have hP₀ : ‖P q₀ - P q₀‖ < c := by simpa only [sub_self,norm_zero] using hc
  have hZ₀ : ‖fiberDerivative Z q₀‖ < c := by
    change ‖fiberDerivative Z (show Input from (((b,(0,0)),0),0))‖ < c
    rw [nativeDiscScaledSpatial_zeroJet_fibreDerivative G φ axes u J b hb,norm_zero]
    exact hc
  exact (hP.eventually_lt continuousWithinAt_const hP₀).and
    (hZ.eventually_lt continuousWithinAt_const hZ₀)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscScaledSpatial_frozen_slots_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscScaledSpatial_frozen_slots_near

