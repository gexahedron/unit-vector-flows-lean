module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackImage
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Reverse readback on the literal cylindrical splice

The finite feature ball is opened in its target, not merely proved
injective in its source. Reverse traces use an estimate on both actual
branches. Actual strip tails are only used to produce regional
Sobolev membership: the tail constants and thresholds may depend on
the given strip and on its translation. There is deliberately no assertion
of uniform convergence in the growing weighted norm and no phase choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Pointwise Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Trace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reverse trace for the actual slice with a controlled linearization.
The projection is on the fixed Darboux plane, and the transported
projection uses the literal invertible vertical map. A converse is not
deduced from forward invariance alone: it uses the strict estimate on
the complement. -/
theorem reverseTrace_mem_comap_of_linearization
    (B : Submodule ℝ E) (P : E →L[ℝ] E)
    (hPB : ∀ y, P y ∈ B) (hP : ∀ y ∈ B, P y = y)
    (L : E ≃L[ℝ] E) (F : E → E) {r ε : ℝ}
    (hε : 0 ≤ ε)
    (hContract : ‖(1 : E →L[ℝ] E) - P‖ * ε * ‖L.symm.toContinuousLinearMap‖ < 1)
    (hApprox : ∀ a ∈ ball (0 : E) r, ∀ b ∈ ball (0 : E) r,
      ‖F a - F b - L (a-b)‖ ≤ ε * ‖a-b‖)
    (hForward : ∀ a ∈ ball (0 : E) r, L a ∈ B → F a ∈ B)
    {x : E} (hx : x ∈ ball (0 : E) r)
    (hxP : L.symm (P (L x)) ∈ ball (0 : E) r)
    (hFx : F x ∈ B) :
    x ∈ B.comap L.toLinearMap := by
  let y := L.symm (P (L x))
  let C := (1 : E →L[ℝ] E) - P
  have hy : L y ∈ B := by simpa [y] using hPB (L x)
  have hΔ : F x - F y ∈ B := B.sub_mem hFx (hForward y hxP hy)
  have hZero : C (F x - F y) = 0 := by
    dsimp only [C]
    rw [sub_apply,one_apply_eq_self,hP _ hΔ,sub_self]
  have hId : C (L (x-y)) = L (x-y) := by
    have hPX : P (L y) = P (L x) := by
      have hyEq : L y = P (L x) := by simp [y]
      rw [hyEq,hP _ (hPB (L x))]
    simp only [C,sub_apply,one_apply_eq_self,map_sub,hPX]
    abel
  have hC := C.le_opNorm (F x - F y - L (x-y))
  rw [map_sub,hZero,hId,zero_sub,norm_neg] at hC
  have hBound := hC.trans
    (mul_le_mul_of_nonneg_left (hApprox x hx y hxP) (norm_nonneg C))
  have hInv := L.symm.toContinuousLinearMap.le_opNorm (L (x-y))
  have hInv' : ‖x-y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L (x-y)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using hInv
  have hBound' : ‖L (x-y)‖ ≤ (‖C‖ * ε) * ‖x-y‖ := by
    simpa only [mul_assoc] using hBound
  have hSmall := hBound'.trans (mul_le_mul_of_nonneg_left hInv'
    (mul_nonneg (norm_nonneg C) hε))
  have hSmall' : ‖L (x-y)‖ ≤
      (‖C‖ * ε * ‖L.symm.toContinuousLinearMap‖) * ‖L (x-y)‖ := by
    simpa only [mul_assoc] using hSmall
  have hEq : L (x-y) = 0 := by
    by_contra hn
    have hPos : 0 < ‖L (x-y)‖ := norm_pos_iff.mpr hn
    have hlt : (‖C‖ * ε * ‖L.symm.toContinuousLinearMap‖) * ‖L (x-y)‖ < ‖L (x-y)‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hContract hPos
    exact (not_lt_of_ge hSmall') hlt
  have hxy : x = y := sub_eq_zero.mp (L.injective (hEq.trans (map_zero L).symm))
  change L x ∈ B
  rw [hxy]
  exact hy

/-- Quantitative mean value on the genuine source ball. The centre
linearization is exactly the vertical frame for this fibre. -/
theorem reverseTrace_remainder_of_vertical_deriv
    (F : E → E) (L : E →L[ℝ] E) {r ε : ℝ}
    (hF : ∀ v ∈ ball (0:E) r, DifferentiableAt ℝ F v)
    (hD : ∀ v ∈ ball (0:E) r, ‖fderiv ℝ F v - L‖ ≤ ε)
    {a b : E} (ha : a ∈ ball (0:E) r) (hb : b ∈ ball (0:E) r) :
    ‖F a - F b - L (a-b)‖ ≤ ε * ‖a-b‖ := by
  let G (x : E) := F x - L x
  have hG (x : E) (hx : x ∈ ball (0:E) r) :
      HasFDerivAt G (fderiv ℝ F x - L) x :=
    (hF x hx).hasFDerivAt.sub L.hasFDerivAt
  have h := (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hG x hx).differentiableAt)
    (fun x hx ↦ by rw [(hG x hx).fderiv]; exact hD x hx) hb ha
  have he : G a - G b = F a - F b - L (a-b) := by
    dsimp only [G]
    rw [map_sub]
    abel
  rwa [he] at h

/-- A centre frame within one half of identity has norm and inverse
norm at most two, in the actual native norm. -/
theorem reverseTrace_norms_of_near_id
    (L : E ≃L[ℝ] E) (hL : ‖L.toContinuousLinearMap - 1‖ < 1 / 2) :
    ‖L.toContinuousLinearMap‖ ≤ 2 ∧ ‖L.symm.toContinuousLinearMap‖ ≤ 2 := by
  let D := L.toContinuousLinearMap - 1
  have hD (x : E) : ‖L x-x‖ ≤ (1/2:ℝ) * ‖x‖ := by
    have h := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL.le (norm_nonneg x))
    simpa only [D,sub_apply,ContinuousLinearEquiv.coe_coe,
      one_apply_eq_self] using h
  have hUp (x : E) : ‖L x‖ ≤ 2 * ‖x‖ := by
    have he : L x = (L x-x) + x := (sub_add_cancel _ _).symm
    calc
      ‖L x‖ = ‖(L x-x)+x‖ := congrArg norm he
      _ ≤ ‖L x-x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 2 * ‖x‖ := by linarith only [hD x,norm_nonneg x]
  have hDown (x : E) : ‖x‖ ≤ 2 * ‖L x‖ := by
    have he : x = L x - (L x-x) := (sub_sub_cancel _ _).symm
    have hu : ‖x‖ ≤ ‖L x‖ + ‖L x-x‖ := (congrArg norm he).le.trans (norm_sub_le _ _)
    linarith only [hu,hD x]
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hUp,
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun y ↦ by
      simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
        using hDown (L.symm y))⟩

/-- Quantitative reverse-trace radius, chosen before the value and
uniform over the actual nearly aligned vertical maps. The bound is
linear in the available geometric source radius. -/
theorem exists_reverseTrace_radii [FiniteDimensional ℝ E] (B : Submodule ℝ E) :
    ∃ ε > (0:ℝ), ∃ k > (0:ℝ), k ≤ 1 ∧
      ∀ (L : E ≃L[ℝ] E) (F : E → E) {r : ℝ},
        ‖L.toContinuousLinearMap - 1‖ < 1/2 →
        (∀ v ∈ ball (0:E) r, DifferentiableAt ℝ F v) →
        (∀ v ∈ ball (0:E) r, ‖fderiv ℝ F v - L.toContinuousLinearMap‖ ≤ ε) →
        (∀ v ∈ ball (0:E) r, L v ∈ B → F v ∈ B) →
        ∀ x ∈ ball (0:E) (k*r), 0 < r →
          F x ∈ B → x ∈ B.comap L.toLinearMap := by
  obtain ⟨C,hC⟩ := B.exists_isCompl
  let P := (B.projection C hC).toContinuousLinearMap
  have hPB (y : E) : P y ∈ B := Submodule.projection_apply_mem hC y
  have hP (y : E) (hy : y ∈ B) : P y = y := Submodule.projection_apply_of_mem_left hC hy
  let A : ℝ := ‖P‖ + 1
  let D : ℝ := ‖(1 : E →L[ℝ] E)-P‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let k := (4*A)⁻¹
  let ε := (4*D)⁻¹
  have hk : 0 < k := inv_pos.mpr (by positivity)
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hk₁ : k ≤ 1 := by
    change (4*A)⁻¹ ≤ 1
    rw [inv_le_one₀ (by positivity)]
    dsimp only [A]
    linarith [norm_nonneg P]
  refine ⟨ε,hε,k,hk,hk₁,?_⟩
  intro L F r hL hFD hRem hForward x hx hr hFx
  obtain ⟨hLn,hLi⟩ := reverseTrace_norms_of_near_id L hL
  have hxFull : x ∈ ball (0:E) r := ball_subset_ball
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hr.le) hx
  have hContract : ‖(1 : E →L[ℝ] E) - P‖ * ε * ‖L.symm.toContinuousLinearMap‖ < 1 := by
    calc
      _ ≤ D * ε * 2 := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le)
        hLi (norm_nonneg _) (by positivity)
      _ = 1/2 := by dsimp only [ε]; field_simp [ne_of_gt hD]; norm_num
      _ < 1 := by norm_num
  have hY : L.symm (P (L x)) ∈ ball (0:E) r := by
    have hu : ‖L x‖ ≤ 2 * ‖x‖ :=
      (L.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hLn (norm_nonneg x))
    have hPu : ‖P (L x)‖ ≤ A * (2 * ‖x‖) :=
      (P.le_opNorm (L x)).trans (mul_le_mul
        (le_add_of_nonneg_right zero_le_one) hu (norm_nonneg _) hA.le)
    have hOut : ‖L.symm (P (L x))‖ ≤ 2 * (A * (2 * ‖x‖)) :=
      (L.symm.toContinuousLinearMap.le_opNorm (P (L x))).trans
        (mul_le_mul hLi hPu (norm_nonneg _) (by norm_num))
    have hx' := mem_ball_zero_iff.mp hx
    apply mem_ball_zero_iff.mpr
    calc
      _ ≤ (4*A) * ‖x‖ := hOut.trans_eq (by ring)
      _ < (4*A) * (k*r) := mul_lt_mul_of_pos_left hx' (by positivity)
      _ = r := by dsimp only [k]; field_simp
  exact reverseTrace_mem_comap_of_linearization B P hPB hP L F hε.le hContract
    (fun a ha b hb ↦ reverseTrace_remainder_of_vertical_deriv F _ hFD hRem ha hb)
    hForward hxFull hY hFx

end Trace

section LiteralTrace

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reverse trace for the exact finite splice; `L` is the actual
vertical derivative, identified geometrically with the retained
`DirectSplice.movingFrame`. The open feature neighbourhood and the
smaller radius are chosen before a displaced value is given. -/
theorem CompactNeckBall.exists_literal_reverseTrace
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      fiberDerivative (compactChordSplice F₀ F₁ eL eR)
        ((a (chordFinish,t),b (chordStart,t),β),(0:E)) = 1)
    (B : Submodule ℝ E) {rCap : ℝ} (hCap : 0 < rCap) :
    ∃ (V : Set (X × Y × ℝ)) (r r' T : ℝ),
      IsOpen V ∧ 0 < r' ∧ r' ≤ r ∧ r ≤ N.radius ∧ r ≤ rCap ∧ 0 ≤ T ∧
      (∀ q ∈ V, ∀ L : E ≃L[ℝ] E,
        L.toContinuousLinearMap = fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,0) →
        (∀ v ∈ ball (0:E) r, L v ∈ B → compactChordSplice F₀ F₁ eL eR (q,v) ∈ B) →
        ∀ x ∈ ball (0:E) r', compactChordSplice F₀ F₁ eL eR (q,x) ∈ B →
          x ∈ B.comap L.toLinearMap) ∧
      ∀ (ℓ s : ℝ) (t : ChordInterval), |s| ≤ ℓ-T →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ V := by
  obtain ⟨ε,hε,k,hk,hk₁,hTrace⟩ := exists_reverseTrace_radii B
  obtain ⟨V,r,T,hV,hVN,hr,hrN,hrCap,hT,hLib,hTrim⟩ := N.exists_reverseTrace_control hEnd hε hCap
  refine ⟨V,r,k*r,T,hV,mul_pos hk hr,?_,hrN,hrCap,hT,?_,hTrim⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hr.le
  · intro q hq L hL hForward x hx hValue
    obtain ⟨hNear,hDeriv⟩ := hLib q hq
    have hO : IsOpen (N.features ×ˢ ball (0:E) N.radius) :=
      N.features_isOpen.prod isOpen_ball
    have hFD (v : E) (hv : v ∈ ball (0:E) r) :
        DifferentiableAt ℝ (fun w : E ↦ compactChordSplice F₀ F₁ eL eR (q,w)) v := by
      have hp : (q,v) ∈ N.features ×ˢ ball (0:E) N.radius :=
        ⟨hVN hq,ball_subset_ball hrN hv⟩
      exact (hasFDerivAt_fiberDerivative _ (p := (q,v))
        ((N.smooth _ hp).contDiffAt (hO.mem_nhds hp) |>.differentiableAt (by simp))).differentiableAt
    exact hTrace L _ (by rw [hL]; exact hNear) hFD (fun v hv ↦ by rw [hL]; exact hDeriv v hv)
      hForward x hx hr hValue

end LiteralTrace

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_mem_comap_of_linearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_mem_comap_of_linearization

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_remainder_of_vertical_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_remainder_of_vertical_deriv

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_norms_of_near_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTrace_norms_of_near_id

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseTrace_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseTrace_radii

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_literal_reverseTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_literal_reverseTrace
