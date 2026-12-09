module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalCancellation
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Exact forcing under an invertible linear change in the original fibre
on the literal signed neck. The equation uses the original three physical
slots. No coefficient bound or reflection estimate is made here. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi

/-- At each point of the original closed log rectangle, transform the
original measured slots by the exact pointwise intertwiner. In the actual
ordinary caller `g` is the held full frame composed with its fixed reference
inverse. The only required equations for that field hold on the physical
sheet itself; `R⁻¹ • ∂t` denotes the centred longitudinal derivative.
The forcing is the literal smooth-slot representative, not a pointwise
claim for an arbitrary representative of a completed target. -/
theorem discNeckOriginalCore_actualGauge_forcing
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (side : Bool) (node δ : ℝ) {R : ℝ} (hR : 0 < R)
    (g J Z : Point → E →L[ℝ] E) (J₀ : E →L[ℝ] E)
    (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (hg : DifferentiableOn ℝ (g ∘ discNeckLogPolar side node R) K)
    (hInv : ∀ q ∈ K, IsUnit (g (discNeckLogPolar side node R q)))
    (hInter : ∀ q ∈ K, ∀ v,
      J (discNeckLogPolar side node R q) (g (discNeckLogPolar side node R q) v) =
        g (discNeckLogPolar side node R q) (J₀ v))
    {q : Point} (hq : q ∈ K) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar side node R
    let H := g ∘ p
    let z := p q
    let v (y : Point) := Ring.inverse (H y) (ξ (p y))
    let dv := fderivWithin ℝ v K q
    let dH := fderivWithin ℝ H K q
    let a := faceSourceFactor side node ε z
    let r := discNeckLogRadius R q.1
    let w := discNeckWeight δ z
    let j := originalDiscNeckCoreJets side node ε δ ξ z
    let f := j.2.1 + J z j.2.2 + Z z j.1
    R⁻¹ • dv (1,0) + J₀ (dv (0,1)) =
      Ring.inverse (H q)
        ((sideSign side * (r/(a*w))) •
          discNeckPolarGauge (J z) (Real.cos q.2) (Real.sin q.2) (f - Z z j.1)) -
      Ring.inverse (H q)
        (R⁻¹ • (dH (1,0) (v q)) + J z (dH (0,1) (v q))) := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar side node R
  let H := g ∘ p
  let z := p q
  let u := ξ ∘ p
  let v (y : Point) := Ring.inverse (H y) (u y)
  let du := fderivWithin ℝ u K q
  let dv := fderivWithin ℝ v K q
  let dH := fderivWithin ℝ H K q
  let dξ := fderivWithin ℝ ξ Floer.closedStrip z
  let a := faceSourceFactor side node ε z
  let r := discNeckLogRadius R q.1
  let w := discNeckWeight δ z
  let σ := sideSign side
  let B := J z
  let C := discNeckPolarGauge B (Real.cos q.2) (Real.sin q.2)
  let j := originalDiscNeckCoreJets side node ε δ ξ z
  let f := j.2.1 + B j.2.2 + Z z j.1
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc Real.pi_pos)
  have hUnit (y : Point) (hy : y ∈ K) : IsUnit (H y) := hInv y hy
  have hRight (y : Point) (hy : y ∈ K) (l : E) : H y (Ring.inverse (H y) l) = l := by
    have hh := congrArg (fun L : E →L[ℝ] E ↦ L l)
      (Ring.mul_inverse_cancel (H y) (hUnit y hy))
    exact hh
  have hLeft (l : E) : Ring.inverse (H q) (H q l) = l := by
    have hh := congrArg (fun L : E →L[ℝ] E ↦ L l)
      (Ring.inverse_mul_cancel (H q) (hUnit q hq))
    exact hh
  have hComm (l : E) : B (H q l) = H q (J₀ l) := hInter q hq l
  have hB (l : E) : B (B l) = -l := by
    let k := Ring.inverse (H q) l
    have hk : H q k = l := hRight q hq l
    calc
      B (B l) = B (B (H q k)) := by rw [hk]
      _ = -l := by rw [hComm k,hComm (J₀ k),hJ₀,map_neg,hk]
  have hu : ContDiffOn ℝ 1 u K :=
    discNeckLogPolar_pullback_contDiffOn ξ hξ side node hR
  have hHg : DifferentiableWithinAt ℝ H K q := hg q hq
  have hInvDiff : DifferentiableWithinAt ℝ (fun y : Point ↦ Ring.inverse (H y)) K q :=
    DifferentiableAt.comp_differentiableWithinAt q
      (differentiableAt_inverse (𝕜 := ℝ) (hUnit q hq)) hHg
  have hv : DifferentiableWithinAt ℝ v K q :=
    hInvDiff.clm_apply (hu.differentiableOn one_ne_zero q hq)
  have hRead : EqOn u (fun y ↦ H y (v y)) K := fun y hy ↦
    (hRight y hy (u y)).symm
  have hProd (h : Point) : du h = H q (dv h) + dH h (v q) := by
    have hD := (fderivWithin_congr hRead (hRead hq)).trans
      (fderivWithin_clm_apply (hK q hq) hHg hv)
    have hh := congrArg (fun D : Point →L[ℝ] E ↦ D h) hD
    exact hh
  have hDcoord :
      du (1,0) = (σ * R * r) • (Real.cos q.2 • dξ (1,0) + Real.sin q.2 • dξ (0,1)) ∧
      du (0,1) = (σ * r) • (-Real.sin q.2 • dξ (1,0) + Real.cos q.2 • dξ (0,1)) :=
    discNeckLogPolar_pullback_within_firstJets ξ hξ side node hR hq
  have hRcancel : R⁻¹ * (σ * R * r) = σ * r := by
    calc
      _ = (R⁻¹ * R) * (σ * r) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hR.ne',one_mul]
  have ha : 0 < a := faceSourceFactor_pos side node (Real.exp_pos _) z
  have hw : 0 < w := Real.exp_pos _
  have haw : a*w ≠ 0 := mul_ne_zero ha.ne' hw.ne'
  have hScale : (σ * (r/(a*w))) * (a*w) = σ*r := by
    rw [mul_assoc,div_mul_cancel₀ _ haw]
  have hf : f - Z z j.1 = (a*w) • (dξ (1,0) + B (dξ (0,1))) := by
    change ((a*w) • dξ (1,0) + B ((a*w) • dξ (0,1)) + Z z j.1) - Z z j.1 = _
    rw [add_sub_cancel_right,B.map_smul,smul_add]
  let e₁ := Real.cos q.2 • dξ (1,0) + Real.sin q.2 • dξ (0,1)
  let e₂ := -Real.sin q.2 • dξ (1,0) + Real.cos q.2 • dξ (0,1)
  have hRadial : du (1,0) = (σ * R * r) • e₁ := hDcoord.1
  have hAngular : du (0,1) = (σ * r) • e₂ := hDcoord.2
  have hRotate : C (dξ (1,0) + B (dξ (0,1))) = e₁ + B e₂ :=
    discNeckPolarGauge_frozen_symbol B hB _ _ _ _
  have hJetScale : (σ * (r/(a*w))) • C (f - Z z j.1) =
      (σ*r) • C (dξ (1,0) + B (dξ (0,1))) := by
    rw [hf,C.map_smul,smul_smul,hScale]
  have hPolar : R⁻¹ • du (1,0) + B (du (0,1)) =
      (σ * (r/(a*w))) • C (f - Z z j.1) := by
    calc
      _ = (σ*r) • e₁ + (σ*r) • B e₂ := by
        rw [hRadial,hAngular,B.map_smul,smul_smul,hRcancel]
      _ = (σ*r) • (e₁ + B e₂) := (smul_add _ _ _).symm
      _ = (σ*r) • C (dξ (1,0) + B (dξ (0,1))) := by rw [hRotate]
      _ = _ := hJetScale.symm
  have hExpand : R⁻¹ • du (1,0) + B (du (0,1)) =
      H q (R⁻¹ • dv (1,0) + J₀ (dv (0,1))) +
        (R⁻¹ • (dH (1,0) (v q)) + B (dH (0,1) (v q))) := by
    rw [hProd (1,0),hProd (0,1)]
    simp only [smul_add,map_add,map_smul,hComm]
    abel
  have hSolve := congrArg ((Ring.inverse (H q) : E →L[ℝ] E) : E → E) (hExpand.symm.trans hPolar)
  rw [map_add,hLeft] at hSolve
  exact eq_sub_of_add_eq hSolve

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_actualGauge_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_actualGauge_forcing
