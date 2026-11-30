module

public import JainFirst.Unconditional.Polygon.Torus.FrameReduction
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Native.StripAnalysis.DecayingMembership

/-!
# Frame realization from pointwise identities (gate2-torus2, package G5, abstract part)

Let `D = S.spatialLinearization b U hU G F hG hF` be the literal linearization of a spatial strip
tube, whose action on a weighted jet `j` is the symbol `j₂ + G(b z, 0) j₃ + ∂_ξF(b z, 0) j₁`
(`spatialLinearization_ae`). If two fields `σ τ`, smooth on the closed strip, satisfy at every
point of the open strip

* `symbol(jet σ) = 0`, `symbol(jet τ) = 0` (the kernel identities), and
* `G(b z, 0) σ = τ`, `G(b z, 0) τ = −σ` (the complex structure identities),

and the field `Re(c)σ + Im(c)τ` of every test function `c` has its boundary values in the planes,
then `(σ, τ)` is a realized frame of `D` (`frameRealized_of_symbol`): the weighted jet of
`Re(c)σ + Im(c)τ` lies in `StripW1p` and `D` maps it to `e^{δ|s|}(Re(∂̄c)σ + Im(∂̄c)τ)`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set Metric
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The literal symbol of the linearization at `z`. -/
@[expose] def linearizationSymbol (background : Point →ᵇ Z) (G : Z × E → E →L[ℝ] E)
    (F : Z × E → E) (z : Point) (j : E × E × E) : E :=
  j.2.1 + G (background z, 0) j.2.2 + fderiv ℝ (fun q : E ↦ F (background z, q)) 0 j.1

private theorem closedStrip_mem_nhds₄ {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

private theorem openStrip_ae₄ : ∀ᵐ z ∂μStrip, z ∈ Floer.openStrip :=
  ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet

omit [ProperSpace E] in
/-- The re/im frame field of a smooth complex test field is smooth. -/
theorem contDiffOn_frameField {σ τ : Point → E} (hσ : ContDiffOn ℝ ∞ σ Floer.closedStrip)
    (hτ : ContDiffOn ℝ ∞ τ Floer.closedStrip) {c : Point → ℂ}
    (hc : ContDiffOn ℝ ∞ c Floer.closedStrip) :
    ContDiffOn ℝ ∞ (frameField σ τ c) Floer.closedStrip := by
  have hre : ContDiffOn ℝ ∞ (fun z ↦ (c z).re) Floer.closedStrip :=
    reCLM.contDiff.comp_contDiffOn hc
  have him : ContDiffOn ℝ ∞ (fun z ↦ (c z).im) Floer.closedStrip :=
    imCLM.contDiff.comp_contDiffOn hc
  exact (hre.smul hσ).add (him.smul hτ)

omit [ProperSpace E] in
theorem hasCompactSupport_frameField (σ τ : Point → E) {c : Point → ℂ}
    (hc : HasCompactSupport c) : HasCompactSupport (frameField σ τ c) := by
  refine hc.mono fun z hz ↦ ?_
  rw [Function.mem_support] at hz ⊢
  intro h0
  apply hz
  simp [frameField, h0]

/-- **Frame realization from the pointwise identities.** -/
theorem frameRealized_of_symbol (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hbg : background ∈ boundedCompositionDomain U) (L₀ L₁ : Submodule ℝ ℂ) {σ τ : Point → E}
    (hσ : ContDiffOn ℝ ∞ σ Floer.closedStrip) (hτ : ContDiffOn ℝ ∞ τ Floer.closedStrip)
    (hsσ : ∀ z ∈ Floer.openStrip,
      linearizationSymbol background G F z (σ z, fderiv ℝ σ z (1, 0), fderiv ℝ σ z (0, 1)) = 0)
    (hsτ : ∀ z ∈ Floer.openStrip,
      linearizationSymbol background G F z (τ z, fderiv ℝ τ z (1, 0), fderiv ℝ τ z (0, 1)) = 0)
    (hGσ : ∀ z ∈ Floer.openStrip, G (background z, 0) (σ z) = τ z)
    (hGτ : ∀ z ∈ Floer.openStrip, G (background z, 0) (τ z) = -σ z)
    (hbd : ∀ c, StripTest L₀ L₁ c → ∀ s,
      frameField σ τ c (s, 0) ∈ planes false s ∧ frameField σ τ c (s, 1) ∈ planes true s) :
    FrameRealized (S.spatialLinearization background U hU G F hG hF) L₀ L₁ σ τ := by
  intro c hc
  have hc' := hc
  obtain ⟨hcs, hcC, -⟩ := hc'
  let ζ := frameField σ τ c
  have hζ : ContDiffOn ℝ ∞ ζ Floer.closedStrip := contDiffOn_frameField hσ hτ hcs
  have hζC : HasCompactSupport ζ := hasCompactSupport_frameField σ τ hcC
  obtain ⟨R, hR⟩ := hζC.isBounded.subset_closedBall (0 : Point)
  obtain ⟨x, hx⟩ := exists_stripW1p_of_exp_decay (lt_add_one δ) planes 4 (by norm_num) ζ hζ
    (hbd c hc) (C := 0) (R := R + 1) (by
      intro z hz hzR
      rw [zero_mul]
      have hzs : z ∉ tsupport ζ := by
        intro hm
        have h := hR hm
        rw [Metric.mem_closedBall, dist_zero_right] at h
        have : |z.1| ≤ ‖z‖ := by
          rw [Prod.norm_def]
          exact (le_max_left _ _).trans_eq' (Real.norm_eq_abs _).symm
        linarith
      have hnhds : (tsupport ζ)ᶜ ∈ 𝓝 z := (isClosed_tsupport ζ).isOpen_compl.mem_nhds hzs
      have hzero : ζ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hnhds] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hd : fderivWithin ℝ ζ Floer.closedStrip z = 0 := by
        rw [(hzero.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (hzero.eq_of_nhds)]
        exact fderivWithin_const_apply _
      rw [hzero.eq_of_nhds, hd]
      simp)
  refine ⟨x, ?_⟩
  filter_upwards [S.spatialLinearization_ae background U hU G F hG hF hbg x, hx, openStrip_ae₄]
    with z hz hxz hzo
  rw [hz, hxz]
  have hN := closedStrip_mem_nhds₄ hzo
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hzo
  have hσd : DifferentiableAt ℝ σ z := ((hσ z hzC).contDiffAt hN).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ τ z := ((hτ z hzC).contDiffAt hN).differentiableAt (by simp)
  have hcd : DifferentiableAt ℝ c z := ((hcs z hzC).contDiffAt hN).differentiableAt (by simp)
  have hre : HasFDerivAt (fun w ↦ (c w).re) (reCLM.comp (fderiv ℝ c z)) z :=
    reCLM.hasFDerivAt.comp z hcd.hasFDerivAt
  have him : HasFDerivAt (fun w ↦ (c w).im) (imCLM.comp (fderiv ℝ c z)) z :=
    imCLM.hasFDerivAt.comp z hcd.hasFDerivAt
  have hζd : HasFDerivAt ζ (((c z).re • fderiv ℝ σ z +
      ((reCLM.comp (fderiv ℝ c z)).smulRight (σ z))) +
      ((c z).im • fderiv ℝ τ z + ((imCLM.comp (fderiv ℝ c z)).smulRight (τ z)))) z :=
    (hre.smul hσd.hasFDerivAt).add (him.smul hτd.hasFDerivAt)
  have hfw : ∀ a : Point, fderivWithin ℝ ζ Floer.closedStrip z a =
      (c z).re • fderiv ℝ σ z a + (fderiv ℝ c z a).re • σ z +
        ((c z).im • fderiv ℝ τ z a + (fderiv ℝ c z a).im • τ z) := by
    intro a
    rw [fderivWithin_of_mem_nhds hN, hζd.fderiv]
    simp
  have hsσz := hsσ z hzo
  have hsτz := hsτ z hzo
  unfold linearizationSymbol at hsσz hsτz
  have hGσz := hGσ z hzo
  have hGτz := hGτ z hzo
  simp only [stripJet, Prod.smul_fst, Prod.smul_snd, map_smul, hfw, frameField, stripDbar]
  rw [← smul_add, ← smul_add]
  congr 1
  have hcw : fderivWithin ℝ c Floer.closedStrip z = fderiv ℝ c z := fderivWithin_of_mem_nhds hN
  simp only [ζ, frameField, map_add, map_smul, hGσz, hGτz, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add, hcw]
  linear_combination (norm := module) (c z).re • hsσz + (c z).im • hsτz

end JainFirst.Unconditional.Polygon.Torus
