module

public import JainFirst.Native.SpatialRelativeWeakEquation
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCore
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2TraceBound

/-! Exact smooth-core zero recognition and original weak equation on the
entire completed zero set. The family parameter and physical map are not
changed. Completion-to-smooth regularity, finite energy, and local weighted
inverse continuity remain separate obligations. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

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
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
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

include u hMap hBg hGnative hFnative in
/-- At every represented smooth-core state and the very same parameter, a
section zero is equivalent to the pointwise original full s-dependent
continuation equation of its literal physical map. -/
theorem nativeContinuation_core_zero_iff_nativeEquation
    {b : StripW1p δ planes 4} (hb : b ∈ S.core) (a : Λ) :
    S.spatialRelativeSection background U hU param₀ G F hG hF 1 (b, a) = 0 ↔
      ∀ z ∈ openStrip, continuationNativeResidual (A.data a) (S.map b) z = 0 := by
  obtain ⟨_, _, hCore, _, _⟩ :=
    S.nativeContinuation_relativeSection_realizes A param₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  have hFormula := (hCore b hb a).2
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hMem : ∀ᵐ z ∂ν, z ∈ openStrip := ae_restrict_mem hOpen.measurableSet
  constructor
  · intro hZero
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
    let ψ (z : Point) :=
      fderivWithin ℝ ξ closedStrip z (1, 0) +
        G (a, background z, ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) +
        F (a, background z, ξ z)
    have hx (z : Point) (hz : z ∈ openStrip) : ξ z ∈ ball 0 S.radius :=
      S.value_smooth ξ b hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
        S.value_ball (S.core_subset_region hb) ⟨z, Ioo_subset_Icc_self hz⟩
    have hψ (z : Point) (hz : z ∈ openStrip) :
        S.frame b z (continuationNativeResidual (A.data a) (S.map b) z) = ψ z := by
      have h := S.frame_continuationResidual_eq_coefficients (A.data a) hb ξ hξ hjet hz
      rwa [← hGnative a z hz _ (hx z hz), ← hFnative a z hz _ (hx z hz)] at h
    have hAE : ψ =ᵐ[ν] (fun _ ↦ 0) := by
      rw [hZero] at hFormula
      filter_upwards [hFormula, hMem, Lp.coeFn_zero E 4 ν] with z hFormula hz h₀
      rw [h₀, Pi.zero_apply, hψ z hz] at hFormula
      exact (smul_eq_zero.mp hFormula.symm).resolve_left (Real.exp_ne_zero _)
    have hFeat : ContinuousOn (fun z ↦ (a, background z, ξ z)) openStrip :=
      continuousOn_const.prodMk
        (background.continuous.continuousOn.prodMk
          (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)))
    have hdom : MapsTo (fun z ↦ (a, background z, ξ z)) openStrip
        (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)) :=
      fun z hz ↦ ⟨mem_univ _, hBg (subset_closure (mem_range_self z)), hx z hz⟩
    have hξ₁ : ContDiffOn ℝ 1 ξ closedStrip := hξ.of_le (by simp)
    have hdc : ContinuousOn (fderivWithin ℝ ξ closedStrip) openStrip :=
      (hξ₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono
        (fun _ hz ↦ Ioo_subset_Icc_self hz)
    have hcp : ContinuousOn ψ openStrip :=
      ((hdc.clm_apply continuousOn_const).add
        ((hG.continuousOn.comp hFeat hdom).clm_apply (hdc.clm_apply continuousOn_const))).add
        (hF.continuousOn.comp hFeat hdom)
    have he := Measure.eqOn_open_of_ae_eq hAE hOpen hcp continuousOn_const
    intro z hz
    apply (S.frame b z).injective
    rw [hψ z hz, he hz, _root_.map_zero]
  · intro hZero
    apply Lp.ext
    filter_upwards [hFormula, hMem, Lp.coeFn_zero E 4 ν] with z hFormula hz h₀
    rw [hFormula, h₀, hZero z hz, _root_.map_zero, smul_zero]
    rfl

include u hMap hBg hGnative hFnative in
/-- A zero in the full completed chart, without a smoothness hypothesis on
its state, satisfies the actual continuation equation in the original
coordinate frame and with its represented weak derivatives. The affine
term is uncut, including the moving physical tube derivatives. -/
theorem nativeContinuation_completed_zero_weakEquation
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) (a : Λ)
    (hZero : S.spatialRelativeSection background U hU param₀ G F hG hF 1 (b, a) = 0) :
    ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
      coordinateWeakDerivative b z (1, 0) +
        S.continuationPrincipalInFrame (A.data a) z ξ (coordinateWeakDerivative b z (0, 1)) +
        S.continuationZerothResidualInFrame (A.data a) z ξ = 0 := by
  have hzero := S.nativeContinuation_centerCoefficient_zero A param₀ u hMap background U F hF hBg hFnative
  have hx (z : Point) : S.fullBoundedValue b z ∈ ball 0 S.radius :=
    S.value_ball hb (closedStripValuePoint z)
  have hWeak := S.spatialRelativeSection_zero_weakEquation background U hU param₀ G F hG hF
    1 hBg hzero b hb a (fun z hz hfar ↦
      S.nativeContinuation_coefficient_freeze A param₀ background F hFnative a hz hfar (hx z)) hZero
  filter_upwards [hWeak, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hWeak hz
  simpa only [hGnative a z hz _ (hx z), hFnative a z hz _ (hx z)] using hWeak

end JainFirst.NativeInterface.V2.SpatialStripTube
