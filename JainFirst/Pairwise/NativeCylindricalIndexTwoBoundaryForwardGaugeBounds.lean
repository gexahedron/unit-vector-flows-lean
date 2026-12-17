module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardResidualTransport
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.StripGluingNewton

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact original gauge keeps each native source/target norm and
nonlinear ball comparable to one fixed local source. Constants in the
original forward correction remain adequate after an explicit fixed
shrink, uniformly at long reference lengths. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.StripGluing
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local instance forwardGaugeBoundsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace α]
  {a₀ : α} {P : α → Bool → ℝ → Submodule ℝ E} {δ : ℝ}

local notation "Source" p:max => (StripW1p δ (P p) 4)
local notation "Target" => (StripLp (E := E) 4)

/-- At every reference length shrink its original gauge neighbourhood
so both Sobolev equivalences have norm at most two, and the forward
physical value multiplier has norm at most two. This bound uses
closeness to the exact identity gauge, hence is independent of the
reference length and of the two phase tests. -/
theorem eventually_cylindrical_sourceGauge_norms
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ) :
    ∀ᶠ p in 𝓝 (⟨a₀,G.base_mem⟩ : G.neighborhood),
      let s := (G.gauge p).sourceEquiv δ hδ 4
      ‖s.toContinuousLinearMap‖ ≤ 2 ∧ ‖s.symm.toContinuousLinearMap‖ ≤ 2 ∧
        ‖BoundedContinuousFunction.applyCLM (G.forwardField p)‖ ≤ 2 := by
  let q : G.neighborhood := ⟨a₀,G.base_mem⟩
  let I₀ := (Source a₀).subtypeL
  let s (p : G.neighborhood) := (G.gauge p).sourceEquiv δ hδ 4
  let R (p : G.neighborhood) := rawReader G (δ := δ) p
  let F (p : G.neighborhood) := BoundedContinuousFunction.applyCLM (G.forwardField p)
  have hRq : R q = I₀ := by
    change rawReader G q = _
    rw [rawReader_eq G hδ q,G.sourceEquiv_base δ hδ 4]
    ext x
    rfl
  have hFq : F q = ContinuousLinearMap.id ℝ (Point →ᵇ E) := by
    ext x z
    simp only [F,BoundedContinuousFunction.applyCLM_apply,ContinuousLinearMap.id_apply,
      G.forward_apply]
    have hBase : (G.gauge q).forward.toFun = fun _ ↦ 1 := G.base_forward
    rw [hBase]
    rfl
  let : SeminormedAddCommGroup (Source a₀ →L[ℝ] Lp (E × E × E) 4 (volume.restrict openStrip)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hNear₁ : ∀ᶠ p in 𝓝 q, ‖R p-I₀‖ < 1/2 := by
    have hCont : Continuous (fun p ↦ ‖R p-I₀‖) :=
      ((continuous_rawReader G (δ := δ)).sub continuous_const).norm
    exact hCont.continuousAt.eventually (gt_mem_nhds (by change ‖R q-I₀‖ < (1:ℝ)/2; rw [hRq,sub_self,norm_zero]; norm_num))
  have hNear₂ : ∀ᶠ p in 𝓝 q, ‖F p‖ < 2 := by
    have hCont : Continuous (fun p ↦ ‖F p‖) :=
      (BoundedContinuousFunction.applyCLM.continuous.comp G.continuous_forward).norm
    exact hCont.continuousAt.eventually (gt_mem_nhds
      (by change ‖F q‖ < (2:ℝ); rw [hFq]; exact ContinuousLinearMap.norm_id_le.trans_lt (by norm_num)))
  filter_upwards [hNear₁,hNear₂] with p hp hF
  have hNorm (x : Source a₀) : ‖R p x‖ = ‖s p x‖ := by
    rw [show R p = _ from rawReader_eq G hδ p]
    rfl
  have hDiff (x : Source a₀) : ‖R p x-I₀ x‖ ≤ (1/2)*‖x‖ := by
    exact (R p-I₀).le_of_opNorm_le hp.le x
  have hBoth (x : Source a₀) : ‖s p x‖ ≤ 2*‖x‖ ∧ ‖x‖ ≤ 2*‖s p x‖ := by
    have hT₁ := norm_sub_le (R p x-I₀ x) (-I₀ x)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hT₁
    have hT₂ := norm_sub_le (I₀ x-R p x) (-R p x)
    rw [sub_neg_eq_add,sub_add_cancel,norm_sub_rev (I₀ x) (R p x),norm_neg] at hT₂
    change ‖R p x‖ ≤ _ + ‖x‖ at hT₁
    change ‖x‖ ≤ ‖R p x-I₀ x‖ + ‖R p x‖ at hT₂
    rw [hNorm] at hT₁ hT₂
    exact ⟨by linarith [hDiff x,norm_nonneg x],by linarith [hDiff x]⟩
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x ↦ (hBoth x).1),
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun y ↦ ?_),hF.le⟩
  change ‖(s p).symm y‖ ≤ 2*‖y‖
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hBoth ((s p).symm y)).2

/-- The same retained tube value bound produces an honest common
fixed-source ball and admissible finite displacement after gauge
transport. A transport bound of two is sufficient. -/
theorem cylindrical_commonBall_region_and_value
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀)) (p : G.neighborhood)
    (T : SpatialStripTube I (M := M) δ (P p.val)) {C r ρ : ℝ}
    (hC : 0 ≤ C) (hValue₀ : ‖T₀.fullBoundedValue‖ ≤ C) (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hRad : T.radius = ρ) (hr : 2*C*r < ρ)
    (hGauge : ‖((G.gauge p).sourceEquiv δ hδ 4).toContinuousLinearMap‖ ≤ 2)
    (hField : ‖BoundedContinuousFunction.applyCLM (G.forwardField p)‖ ≤ 2)
    (x : Source a₀) (hx : x ∈ closedBall (0 : Source a₀) r) :
    (G.gauge p).sourceEquiv δ hδ 4 x ∈ T.region ∧ ‖valueReader G T₀ p x‖ < ρ := by
  let s := (G.gauge p).sourceEquiv δ hδ 4
  have hX : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have hS : ‖s x‖ ≤ 2*‖x‖ := s.toContinuousLinearMap.le_of_opNorm_le hGauge x
  constructor
  · rw [T.region_eq_fullBoundedValue_preimage]
    change T.fullBoundedValue (s x) ∈ ball 0 T.radius
    rw [hRad, mem_ball_zero_iff]
    exact ((T.fullBoundedValue.le_of_opNorm_le hValue _).trans
      ((mul_le_mul_of_nonneg_left hS hC).trans (by
        calc
          C*(2*‖x‖) = (2*C)*‖x‖ := by ring
          _ ≤ (2*C)*r := mul_le_mul_of_nonneg_left hX (by positivity)))).trans_lt hr
  · change ‖BoundedContinuousFunction.applyCLM (G.forwardField p) (T₀.fullBoundedValue x)‖ < ρ
    refine (((BoundedContinuousFunction.applyCLM (G.forwardField p)).le_of_opNorm_le hField _).trans
      ((mul_le_mul_of_nonneg_left (T₀.fullBoundedValue.le_of_opNorm_le hValue₀ x) (by norm_num)).trans
        ?_)).trans_lt hr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hX (by positivity)

section Quadratic

variable {X X' Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pulling the exact original correction problem through the real
source equivalence does not change its solution or choose a new slice.
The uniform original quadratic bound grows by at most four, and the
actual right-inverse bound by at most two. -/
theorem cylindrical_transport_selected_correction_bounds
    (s : X ≃L[ℝ] X') (hs : ‖s.toContinuousLinearMap‖ ≤ 2) (hs' : ‖s.symm.toContinuousLinearMap‖ ≤ 2)
    (f : X' → Y) (D : X' →L[ℝ] Y) (Q : Y →L[ℝ] X')
    {M C R r : ℝ} (_hM : 0 ≤ M) (hC : 0 ≤ C) (hr : 2*r ≤ R)
    (hD : D.comp Q = ContinuousLinearMap.id ℝ Y) (hQ : ‖Q‖ ≤ M)
    (hQuad : ∀ u ∈ closedBall (0 : X') R, ∀ v ∈ closedBall (0 : X') R,
      ‖remainder f D u-remainder f D v‖ ≤ C*(‖u‖+‖v‖)*‖u-v‖)
    (x : X') (hx : x ∈ Q.range) (hx0 : f x = 0)
    (hSmall : ‖x‖ ≤ r/4) :
    let f' := f ∘ s
    let D' := D.comp s.toContinuousLinearMap
    let Q' := s.symm.toContinuousLinearMap.comp Q
    D'.comp Q' = ContinuousLinearMap.id ℝ Y ∧ ‖Q'‖ ≤ 2*M ∧
      (∀ u ∈ closedBall (0 : X) r, ∀ v ∈ closedBall (0 : X) r,
        ‖remainder f' D' u-remainder f' D' v‖ ≤ (4*C)*(‖u‖+‖v‖)*‖u-v‖) ∧
      s.symm x ∈ Q'.range ∧ f' (s.symm x) = 0 ∧ ‖s.symm x‖ ≤ r/2 := by
  intro f' D' Q'
  have hsOp (u : X) : ‖s u‖ ≤ 2*‖u‖ := s.toContinuousLinearMap.le_of_opNorm_le hs u
  have hxOp := s.symm.toContinuousLinearMap.le_of_opNorm_le hs' x
  have hS (u : X) (hu : u ∈ closedBall (0 : X) r) : s u ∈ closedBall (0 : X') R :=
    mem_closedBall_zero_iff.mpr ((hsOp u).trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hu) (by norm_num)).trans hr))
  have hD' : D'.comp Q' = ContinuousLinearMap.id ℝ Y := by
    ext y
    change D (s (s.symm (Q y))) = y
    rw [s.apply_symm_apply]
    exact DFunLike.congr_fun hD y
  have hQ' : ‖Q'‖ ≤ 2*M := (s.symm.toContinuousLinearMap.opNorm_comp_le Q).trans
    (mul_le_mul hs' hQ (norm_nonneg Q) (by norm_num))
  have hX : s.symm x ∈ Q'.range := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨a, congrArg s.symm ha⟩
  have h0 : f' (s.symm x) = 0 := by
    change f (s (s.symm x)) = 0
    rw [s.apply_symm_apply,hx0]
  have hSize : ‖s.symm x‖ ≤ r/2 := by
    change ‖s.symm x‖ ≤ 2*‖x‖ at hxOp
    linarith only [hxOp,hSmall]
  refine ⟨hD',hQ',?_,hX,h0,hSize⟩
  intro u hu v hv
  have hRem (w : X) : remainder f' D' w = remainder f D (s w) := by
    unfold remainder D' f'
    simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_zero]
  have hSub : ‖s u-s v‖ ≤ 2*‖u-v‖ := by rw [← map_sub]; exact hsOp _
  rw [hRem,hRem]
  refine (hQuad (s u) (hS u hu) (s v) (hS v hv)).trans ?_
  calc
    C*(‖s u‖+‖s v‖)*‖s u-s v‖ ≤ C*(2*‖u‖+2*‖v‖)*(2*‖u-v‖) := by
      gcongr
      · exact hsOp u
      · exact hsOp v
    _ = _ := by ring

end Quadratic

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_sourceGauge_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_sourceGauge_norms

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_commonBall_region_and_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_commonBall_region_and_value

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_transport_selected_correction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_transport_selected_correction_bounds
