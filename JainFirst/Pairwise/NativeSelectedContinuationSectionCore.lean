module

public import JainFirst.Native.SpatialRelativeSection
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedSection
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockC2Geometry

/-! The exact full Hilbert-parameter continuation section on a native spatial tube.

The weighted state space is the completion in the tube's original boundary planes.
The Banach superposition uses the entire retained Hilbert parameter, not finite
subfamilies. The cutoff is used only to construct a weighted multiplication map;
the exact continuations have identical end collars, so the resulting section agrees
with the literal continuation equation on the entire native smooth core. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (closedStrip_subset_closure)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)

omit [ProperSpace E] in
private theorem zeroth_residual_eq_of_exactCollar
    {D D' : ContinuationData form} {P : StripData form} {C : Set ℝ}
    (hD : D.ExactOnStripData P C) (hD' : D'.ExactOnStripData P C)
    (z : Point) (hz : z.1 ∈ C) (x : E) :
    S.continuationZerothResidualInFrame D z x =
      S.continuationZerothResidualInFrame D' z x := by
  classical
  by_cases hx : x ∈ ball 0 S.radius
  · have hJ := (hD.complexStructure _ hz z.2 (S.tube (z, x))).trans
      (hD'.complexStructure _ hz z.2 (S.tube (z, x))).symm
    have hH : (fun y ↦ D.hamiltonian (z, y)) = (fun y ↦ D'.hamiltonian (z, y)) :=
      funext fun y ↦ (hD.hamiltonian _ hz z.2 y).trans (hD'.hamiltonian _ hz z.2 y).symm
    simp only [continuationZerothResidualInFrame, dite_eq_left hx]
    rw [show (z.1, z.2) = z from Prod.eta z] at hJ
    rw [hJ, hH]
  · simp only [continuationZerothResidualInFrame, dite_eq_right hx]

omit [ProperSpace E] in
/-- At the undisplaced center of any original continuation chart, the zeroth
coefficient is the original framed residual. Moving boundary tracks cause no
change to the first chain rule; no fixed-support replacement is made. -/
theorem continuationZerothResidualInFrame_eq_framed_origin
    (D : ContinuationData form) {z : Point} (hz : z ∈ openStrip) :
    S.continuationZerothResidualInFrame D z 0 =
      S.frame 0 z (continuationNativeResidual D (S.map 0) z) := by
  have hjet : ((0 : W).val : Point → E × E × E) =ᵐ[ν] stripJet δ (fun _ : Point ↦ (0 : E)) :=
    (Lp.coeFn_zero (E × E × E) 4 ν).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have he := S.frame_continuationResidual_eq_coefficients D S.zero_mem_core
    (fun _ ↦ 0) contDiffOn_const hjet hz
  simpa only [fderivWithin_const_apply, zero_apply, _root_.map_zero, zero_add] using he.symm

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (A : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  (param₀ : Λ)
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (A.data param₀) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ a z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    G (a, background z, x) = S.continuationPrincipalInFrame (A.data a) z x)
  (hFnative : ∀ a z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = S.continuationZerothResidualInFrame (A.data a) z x)

omit [ProperSpace E] [ProperSpace Z] in
include u hMap hF hBg hFnative in
private theorem nativeContinuation_centerCoefficient_zero :
    ∀ z ∈ closedStrip, F (param₀, background z, 0) = 0 := by
  have hzero : EqOn (fun z ↦ F (param₀, background z, 0)) (fun _ ↦ 0) openStrip := by
    intro z hz
    change F (param₀, background z, 0) = 0
    have hres : continuationNativeResidual (A.data param₀) (S.map 0) z = 0 := by
      rw [hMap]
      exact u.equation z hz
    rw [hFnative param₀ z hz 0 (mem_ball_self S.radius_pos),
      S.continuationZerothResidualInFrame_eq_framed_origin (A.data param₀) hz, hres, _root_.map_zero]
  have hc : ContinuousOn (fun z ↦ F (param₀, background z, 0)) closedStrip :=
    hF.continuousOn.comp
      (continuousOn_const.prodMk (background.continuous.continuousOn.prodMk continuousOn_const))
      (fun z _ ↦ ⟨mem_univ _, hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩)
  exact hzero.of_subset_closure hc continuousOn_const
    (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure

omit [ProperSpace E] [NormedSpace ℝ Z] [ProperSpace Z] in
include hFnative in
private theorem nativeContinuation_coefficient_freeze
    (param : Λ) {z : Point} (hz : z ∈ openStrip) (hfar : (1 : ℝ) ≤ |z.1|)
    {x : E} (hx : x ∈ ball 0 S.radius) :
    F (param, background z, x) = F (param₀, background z, x) := by
  rw [hFnative param z hz x hx, hFnative param₀ z hz x hx]
  by_cases hz₀ : z.1 ≤ 0
  · exact S.zeroth_residual_eq_of_exactCollar (A.exact_negative param)
      (A.exact_negative param₀) z hz₀ x
  · exact S.zeroth_residual_eq_of_exactCollar (A.exact_positive param)
      (A.exact_positive param₀) z (by
        change (1 : ℝ) ≤ z.1
        simpa only [abs_of_pos (lt_of_not_ge hz₀)] using hfar) x

include u hMap hBg hGnative hFnative in
/-- Joint smooth realization of the original full continuation residual on the
completed state space and the entire retained Hilbert parameter space. Exact
fixed-parameter state derivative and exact (uncut) parameter derivative are
recorded in the same frame and at the same center, with the original weight. -/
theorem nativeContinuation_relativeSection_realizes :
    let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF 1
    let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
    ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
    HasFDerivAt (fun b ↦ Ψ (b, param₀)) L 0 ∧
    (∀ b ∈ S.core, ∀ a : Λ,
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip ∧
      Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        S.frame b z (continuationNativeResidual (A.data a) (S.map b) z)) ∧
    (∀ b : W, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (param₀, background z, 0) (b.val z).2.2 +
        fderiv ℝ (fun x : E ↦ F (param₀, background z, x)) 0 (b.val z).1) ∧
    (∃ dParam : Λ →L[ℝ] Y, HasFDerivAt (fun a ↦ Ψ (0, a)) dParam param₀ ∧
      ∀ a : Λ, dParam a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ (S.frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (A.data a') (S.map 0) z)) param₀ a) := by
  dsimp only
  refine ⟨S.spatialRelativeSection_contDiffOn background U hU param₀ G F hG hF 1 hBg,
    S.spatialRelativeSection_state_at_center background U hU param₀ G F hG hF 1 hBg,
    ?_, S.spatialLinearization_ae background U hU _ _ _ _ hBg, ?_⟩
  · intro b hb a
    refine ⟨S.map_smooth_on_core hb, ?_⟩
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
    let hb' := S.core_subset_region hb
    have hx (z : Point) (hz : z ∈ openStrip) : ξ z ∈ ball 0 S.radius :=
      S.value_smooth ξ b hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
        S.value_ball hb' ⟨z, Ioo_subset_Icc_self hz⟩
    have hzero := S.nativeContinuation_centerCoefficient_zero A param₀ u hMap background U F hF hBg hFnative
    have hAE := S.spatialRelativeSection_smoothCore background U hU param₀ G F hG hF
      1 hBg hzero ξ b hb' a hξ hjet
      (fun z hz hfar ↦ S.nativeContinuation_coefficient_freeze A param₀ background F hFnative a hz hfar (hx z hz))
    filter_upwards [hAE, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
    have hNative := S.frame_continuationResidual_eq_coefficients (A.data a) hb ξ hξ hjet hz
    rw [hGnative a z hz (ξ z) (hx z hz), hFnative a z hz (ξ z) (hx z hz)] at hFormula
    exact hFormula.trans (congrArg (Real.exp (δ * |z.1|) • ·) hNative.symm)
  · obtain ⟨dParam, hd, he⟩ :=
      S.spatialRelativeSection_parameter_at_center_uncut background U hU param₀ G F hG hF 1 hBg
        (fun z hz hfar a ↦
          S.nativeContinuation_coefficient_freeze A param₀ background F hFnative a hz hfar
            (mem_ball_self S.radius_pos))
    refine ⟨dParam, hd, fun a ↦ ?_⟩
    filter_upwards [he a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h hz
    have heq : (fun a' ↦ F (a', background z, 0)) =
        (fun a' ↦ (S.frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (A.data a') (S.map 0) z)) :=
      funext fun a' ↦ (hFnative a' z hz 0 (mem_ball_self S.radius_pos)).trans
        (S.continuationZerothResidualInFrame_eq_framed_origin (A.data a') hz)
    rwa [heq] at h


include u hMap hBg hGnative hFnative in
/-- The actual joint derivative, at the literal zero, is the coproduct of
the actual frozen-state derivative and the uncut admissible-family derivative.
This identifies the operator needed by the continuation universal-surjectivity
and regular-value consumers, not a derivative of a finite model family. -/
theorem nativeContinuation_relativeSection_jointAtCenter :
    let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF 1
    let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
    Ψ (0, param₀) = 0 ∧
    ∃ B : Λ →L[ℝ] Y, HasFDerivAt Ψ (L.coprod B) (0, param₀) ∧
      ∀ a : Λ, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ (S.frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (A.data a') (S.map 0) z)) param₀ a := by
  let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF 1
  obtain ⟨hSmooth, hL, hCore, _, B, hB, hBformula⟩ :=
    S.nativeContinuation_relativeSection_realizes A param₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  let center : W × Λ := (0, param₀)
  have hc : center ∈ S.region ×ˢ (univ : Set Λ) := ⟨S.zero_mem_region, mem_univ _⟩
  have hd : HasFDerivAt Ψ (fderiv ℝ Ψ center) center :=
    ((hSmooth.contDiffAt ((S.region_isOpen.prod isOpen_univ).mem_nhds hc)).differentiableAt
      (by simp)).hasFDerivAt
  have hSL : HasFDerivAt (fun b : W ↦ (b, param₀)) (ContinuousLinearMap.inl ℝ W Λ) 0 :=
    hasFDerivAt_prodMk_left 0 param₀
  have hPL : HasFDerivAt (fun a : Λ ↦ ((0 : W), a)) (ContinuousLinearMap.inr ℝ W Λ) param₀ :=
    hasFDerivAt_prodMk_right 0 param₀
  have hdState : HasFDerivAt (fun b : W ↦ Ψ (b, param₀))
      ((fderiv ℝ Ψ center).comp (ContinuousLinearMap.inl ℝ W Λ)) 0 :=
    hd.comp (0 : W) hSL
  have hdParam : HasFDerivAt (fun a : Λ ↦ Ψ (0, a))
      ((fderiv ℝ Ψ center).comp (ContinuousLinearMap.inr ℝ W Λ)) param₀ :=
    hd.comp param₀ hPL
  let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
    (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
  have hAeq : (fderiv ℝ Ψ center).comp (ContinuousLinearMap.inl ℝ W Λ) = L :=
    hdState.unique hL
  have hBeq : (fderiv ℝ Ψ center).comp (ContinuousLinearMap.inr ℝ W Λ) = B :=
    hdParam.unique hB
  refine ⟨?_, B, ?_, hBformula⟩
  · apply Lp.ext
    filter_upwards [(hCore 0 S.zero_mem_core param₀).2, Lp.coeFn_zero E 4 ν,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hzero hz
    have hres : continuationNativeResidual (A.data param₀) (S.map 0) z = 0 := by
      rw [hMap]
      exact u.equation z hz
    rw [hFormula, hzero, hres, _root_.map_zero, smul_zero]
    rfl
  · rwa [← ContinuousLinearMap.coprod_comp_inl_inr (fderiv ℝ Ψ center), hAeq, hBeq] at hd

end JainFirst.NativeInterface.V2.SpatialStripTube

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.nativeContinuation_relativeSection_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.nativeContinuation_relativeSection_realizes

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.nativeContinuation_relativeSection_jointAtCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.nativeContinuation_relativeSection_jointAtCenter
