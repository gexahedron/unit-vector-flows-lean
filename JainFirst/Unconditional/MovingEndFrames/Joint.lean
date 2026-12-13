module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionFamily
public import JainFirst.Unconditional.ContinuationBreakingFrames.Offset
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! Restore the relative section at a centre whose residual need not vanish.
The subtraction is made once at the reference parameter, so the complete
parameter derivative of the physical equation is retained. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance movingEndJointLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)

variable (D : Λ → ContinuationData form) (param₀ : Λ)
  (g : Λ → ContinuationTubeGauge I (M := M))
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (V : Set Λ) (hV : V ∈ 𝓝 param₀)
  (hGnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    G (a, background z, x) =
      (S.postcomposeContinuationGauge (g a)).continuationPrincipalInFrame (D a) z x)
  (hFnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) =
      (S.postcomposeContinuationGauge (g a)).continuationZerothResidualInFrame (D a) z x)


variable (R : ℝ)
  (hfreeze : ∀ a ∈ V, ∀ z ∈ openStrip, R ≤ |z.1| → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = F (param₀, background z, x))

include hU hG hF hBg hGnative hFnative hfreeze in
/-- The window supporting the centre defect may depend on the preglue. The
window controlling variation of the parameter is independent of it. -/
theorem exists_restored_gauge_family
    (offset : Y)
    (hOff : (offset : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • F (param₀, background z, 0)) :
    ∃ Ψ : W × Λ → Y, ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
      ∀ b ∈ S.core, ∀ a ∈ V,
        (Ψ (b,a) : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (S.postcomposeContinuationGauge (g a)).frame b z
            (continuationNativeResidual (D a) ((S.postcomposeContinuationGauge (g a)).map b) z) := by
  let F' : Λ × (Z × E) → E := fun y ↦ F y - F (param₀,y.2.1,0)
  have hF' : ContDiffOn ℝ ∞ F' (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)) := by
    refine hF.sub (hF.comp (f := fun y : Λ × (Z × E) ↦ (param₀,y.2.1,0))
      (contDiff_const.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffOn ?_)
    exact fun y hy ↦ ⟨mem_univ _,hy.2.1,mem_ball_self S.radius_pos⟩
  let Φ := S.spatialRelativeSection background U hU param₀ G F' hG hF' R
  refine ⟨fun v ↦ Φ v + offset,
    (S.spatialRelativeSection_contDiffOn background U hU param₀ G F' hG hF' R hBg).add (contDiffOn_const (c := offset)),?_⟩
  intro b hb a ha
  obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
  have hb' := S.core_subset_region hb
  have hx (z : Point) (hz : z ∈ openStrip) : ξ z ∈ ball 0 S.radius :=
    S.value_smooth ξ b hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
      S.value_ball hb' ⟨z, Ioo_subset_Icc_self hz⟩
  have hAE := S.spatialRelativeSection_smoothCore background U hU param₀ G F' hG hF'
    R hBg (fun _ _ ↦ sub_self _) ξ b hb' a hξ hjet
    (fun z hz hfar ↦ congrArg (· - F (param₀,background z,0))
      (hfreeze a ha z hz hfar (ξ z) (hx z hz)))
  filter_upwards [hAE,hOff,Lp.coeFn_add (Φ (b,a)) offset,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hoff hadd hz
  have hNative := (S.postcomposeContinuationGauge (g a)).frame_continuationResidual_eq_coefficients
    (D a) hb ξ hξ hjet hz
  change ((Φ (b,a) + offset : Y) : Point → E) z = _
  rw [hadd, Pi.add_apply, hoff]
  unfold Φ
  rw [hFormula, ← smul_add, hNative, ← hGnative a ha z hz (ξ z) (hx z hz),
    ← hFnative a ha z hz (ξ z) (hx z hz)]
  unfold F'
  congr 1
  abel

end JainFirst.NativeInterface.V2.SpatialStripTube
