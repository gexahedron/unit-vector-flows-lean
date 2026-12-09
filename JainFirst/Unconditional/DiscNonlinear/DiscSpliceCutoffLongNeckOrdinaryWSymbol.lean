module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatures
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWReference
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckCoeffLimit
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckCoeffFibreAlgebra
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain

/-! Freeze both coefficient slots of the *actual* chosen ordinary and
base W derivative at one original node. The reference is already
realized on the original physical attaching edge, and the proof keeps
the same coefficient-domain objects as its derivative formula. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000

local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "J" => (P.data s).complexStructure
local notation "side" => c.2.1
local notation "b" => c.2.2
local notation "k₀" => frozenOrdinaryWFeature s c
local notation "m₀" => ordinaryDiscFaceCore b 0 (show (0 : ℝ) < 1 by norm_num)

def ordinaryW_frozen_middle_principal : Fibre →L[ℝ] Fibre :=
  mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m₀ J ((k₀,(0,0)),0)

theorem ordinaryW_middleAnnulus_actual_symbols_freeze
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ Floer.closedStrip,
      Real.exp (-2 * R) ≤ ‖sideCoordinate side 0 p‖ →
      ‖sideCoordinate side 0 p‖ ≤ Real.exp (-R) →
      let ε := Real.exp (-3 * R)
      ∀ hε : 0 < ε,
      let m := ordinaryDiscFaceCore b 0 hε
      let T := ((W.ordinary s).frames c).transport 0 ε hε
      let j := mixedStageCompatibleCoreSpatialJetAt G Aₓ m T p
      let a := faceSourceFactor side 0 ε p
      ‖mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m J (j,0) -
        ordinaryW_frozen_middle_principal s c‖ < η ∧
      ‖a • fderiv ℝ (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual
        G φ Aₓ m J (j,v)) 0‖ < η := by
  let Dom₀ := nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m₀
  let q₀ : Input := (((k₀,(0,0)),0),0)
  let P₀ := nativeDiscScaledSpatialPrincipal G φ Aₓ m₀ J
  let Z₀ := nativeDiscScaledSpatialZeroth G φ Aₓ m₀ J
  have hq₀ := ordinaryW_frozen_attaching_feature_mem_native_domain W s c hw hDomains
    (show (0 : ℝ) < 1 by norm_num)
  let S₀ : Set Input := {q | ‖P₀ q - P₀ q₀‖ < η ∧ ‖fiberDerivative Z₀ q‖ < η}
  have hNear : S₀ ∈ 𝓝[Dom₀] q₀ :=
    nativeDiscScaledSpatial_frozen_slots_near G φ Aₓ m₀ J k₀ hq₀ hη
  obtain ⟨ρ,hρ,hS₀⟩ := Metric.mem_nhdsWithin_iff.1 hNear
  obtain ⟨C,hC,hFeatures⟩ := exists_ordinaryW_discMiddleAnnulus_feature_freeze W s c hw
  let K := max C 2
  have hK : 0 ≤ K := le_trans (by norm_num) (le_max_right _ _)
  have hdec : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hgate : ∀ᶠ R : ℝ in atTop, Real.exp (-R) < 1 / 8 :=
    hdec.eventually (gt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ R : ℝ in atTop, K * Real.exp (-R) < ρ := by
    have ht : Tendsto (fun R : ℝ ↦ K * Real.exp (-R)) atTop (𝓝 (K*0)) :=
      tendsto_const_nhds.mul hdec
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds hρ)
  have hPos : ∀ᶠ R : ℝ in atTop, 0 < R :=
    (eventually_ge_atTop (1 : ℝ)).mono (fun _ ↦ lt_of_lt_of_le zero_lt_one)
  filter_upwards [hPos,hgate,hsmall] with R hR hgate hsmall
  intro p hp hin hout
  dsimp only
  intro hε
  let ε := Real.exp (-3 * R)
  let m := ordinaryDiscFaceCore b 0 hε
  let T := ((W.ordinary s).frames c).transport 0 ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T
  let dχ := fderivWithin ℝ χ Floer.closedStrip p
  let a := faceSourceFactor side 0 ε p
  let j := mixedStageCompatibleCoreSpatialJetAt G Aₓ m T p
  let q : Input := (((j.1,(a • j.2.1,a • j.2.2)),a),0)
  obtain ⟨hV,hD⟩ := hFeatures 0 R hR hgate p hp hin hout hε
  have hHam := retainedNativeDiscAxes_hamiltonian hw c.1
  have hmid := (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 hε).trans
    (ordinaryDiscFace_straightened_transport_midpoint b hHam 0 (show (0 : ℝ) < 1 by norm_num)).symm
  have hA : 0 < a := faceSourceFactor_pos side 0 hε p
  have ha : a ≤ 2 * Real.exp (-R) := by
    have hεr : ε ≤ ‖sideCoordinate side 0 p‖ := (Real.exp_le_exp.mpr (by linarith)).trans hin
    have he := (discAnnulus_faceSourceFactor_div_radius side 0 hε hεr (hout.trans hgate.le)).2
    exact ((div_le_iff₀ (hε.trans_le hεr)).1 he).trans (mul_le_mul_of_nonneg_left hout (by norm_num))
  have hds : ‖a • j.2.1‖ ≤ K * Real.exp (-R) := by
    change ‖a • dχ (1,0)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hA]
    have hd := dχ.le_opNorm (1,0)
    rw [show ‖((1,0) : Point)‖ = 1 by simp, mul_one] at hd
    exact (mul_le_mul_of_nonneg_left hd hA.le).trans
      (hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hdt : ‖a • j.2.2‖ ≤ K * Real.exp (-R) := by
    change ‖a • dχ (0,1)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hA]
    have hd := dχ.le_opNorm (0,1)
    rw [show ‖((0,1) : Point)‖ = 1 by simp, mul_one] at hd
    exact (mul_le_mul_of_nonneg_left hd hA.le).trans
      (hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hv : ‖j.1 - k₀‖ ≤ K * Real.exp (-R) :=
    hV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hDist : dist q q₀ ≤ K * Real.exp (-R) := by
    rw [dist_eq_norm]
    change ‖(((j.1,(a • j.2.1,a • j.2.2)),a),(0 : Fibre)) -
      (((k₀,(0,0)),0),0)‖ ≤ _
    have hScaledPair : ‖(a • j.2.1,a • j.2.2)‖ ≤ K * Real.exp (-R) := by
      rw [Prod.norm_def]
      exact max_le hds hdt
    have hJetPair : ‖(j.1 - k₀,(a • j.2.1,a • j.2.2))‖ ≤ K * Real.exp (-R) := by
      rw [Prod.norm_def]
      exact max_le hv hScaledPair
    have hScale : ‖a‖ ≤ K * Real.exp (-R) := by
      simpa only [Real.norm_eq_abs,abs_of_pos hA] using
        ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hPrimary : ‖((j.1 - k₀,(a • j.2.1,a • j.2.2)),a)‖ ≤ K * Real.exp (-R) := by
      rw [Prod.norm_def]
      exact max_le hJetPair hScale
    simp only [Prod.mk_sub_mk,sub_zero]
    rw [Prod.norm_def,norm_zero]
    exact max_le hPrimary (mul_nonneg hK (Real.exp_pos _).le)
  obtain ⟨U,_,hU⟩ := hDomains.1 s
  obtain ⟨hRange,hDom⟩ := hU c 0 ε hε
  have hDomM : (j.1,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m :=
    hDom ⟨hRange (mem_range_self (stripParameter p.1,chordParameter p.2)),mem_ball_self W.radius_pos⟩
  have hq : q ∈ Dom₀ := by
    change (j.1,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m₀
    exact (nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ Aₓ m m₀ hmid) ▸ hDomM
  have hqNear : q ∈ S₀ := hS₀ ⟨Metric.mem_ball.2 (hDist.trans_lt hsmall),hq⟩
  obtain ⟨hPc,hZc⟩ := nativeDiscScaledSpatialCoefficients_eq_of_midpoint G φ Aₓ m m₀ J hmid
  have hqP : P₀ q = mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m J (j,0) := by
    unfold P₀
    rw [← hPc]
    exact nativeDiscScaledSpatialPrincipal_eq G φ Aₓ m J a j 0
  have hqZ : fiberDerivative Z₀ q =
      a • fderiv ℝ (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ m J
        (j,v)) 0 := by
    have hOpen : IsOpen Dom₀ :=
      (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m₀).preimage
        (by unfold nativeDiscScaledSpatialPrimary; fun_prop)
    have hDiff : DifferentiableAt ℝ Z₀ q :=
      ((contDiffOn_nativeDiscScaledSpatialZeroth G φ Aₓ m₀ J).contDiffAt
        (hOpen.mem_nhds hq)).differentiableAt (by simp)
    rw [← (hasFDerivAt_fiberDerivative Z₀ hDiff).fderiv]
    change fderiv ℝ (fun v : Fibre ↦ Z₀ (q.1,v)) 0 = _
    unfold Z₀
    rw [← hZc]
    exact nativeDiscScaledSpatial_fderiv_fibre_eq G φ Aₓ m J a j 0
  have hRef : P₀ q₀ = ordinaryW_frozen_middle_principal s c := rfl
  change ‖P₀ q - P₀ q₀‖ < η ∧ ‖fiberDerivative Z₀ q‖ < η at hqNear
  simpa only [hqP,hqZ,hRef] using hqNear

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_middleAnnulus_actual_symbols_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_middleAnnulus_actual_symbols_freeze
