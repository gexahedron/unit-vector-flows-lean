module

public import JainFirst.Unconditional.Polygon.Torus.FrameReduction
public import JainFirst.Native.StripAnalysis.DecayingMembership

/-!
# Positive control for Theorem A (gate2-torus)

The hypotheses of `surjective_of_frames` are inhabited by a concrete operator: the constant angled
scalar strip operator `∂ₛ + J∂ₜ` (lower line real, upper line `span{e^{-iθ}}`) at a weight inside
its modal gap carries the angled frame `σ = 1`, `τ = i`, which spans `ℂ` everywhere
(`angledControlFrame`, `surjective_angledControl`). Every compactly supported smooth test field `c`
is realized by its own weighted jet: `D(e^{δ|s|} jet c) = e^{δ|s|} ∂̄c`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "J" => scalarStripComplexStructure
local notation "Pθ" θ:max => scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ θ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The weighted jet of a compactly supported smooth angled test field lies in the completion. -/
theorem exists_stripW1p_of_angledTest (θ δ : ℝ) {c : Point → ℂ}
    (hc : StripTest scalarStripRealLine (Submodule.span ℝ {scalarStripAngleVector θ}) c) :
    ∃ x : StripW1p δ (Pθ θ) 4, (x.val : Point → ℂ × ℂ × ℂ) =ᵐ[μStrip] stripJet δ c := by
  obtain ⟨hcs, hcC, hcb⟩ := hc
  let f (z : Point) : ℝ :=
    ‖(c z, fderivWithin ℝ c Floer.closedStrip z (1, 0), fderivWithin ℝ c Floer.closedStrip z (0, 1))‖
  obtain ⟨R, hR⟩ := hcC.isBounded.subset_closedBall (0 : Point)
  refine exists_stripW1p_of_exp_decay (lt_add_one δ) (Pθ θ) 4 (by norm_num) c hcs
    (fun s ↦ ⟨(hcb s).1, by simpa using (hcb s).2⟩) (C := 0) (R := R + 1) ?_
  intro z hz hzR
  rw [zero_mul]
  have hzs : z ∉ tsupport c := by
    intro hm
    have h := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at h
    have : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact (le_max_left _ _).trans_eq' (Real.norm_eq_abs _).symm
    linarith
  have hnhds : (tsupport c)ᶜ ∈ 𝓝 z := (isClosed_tsupport c).isOpen_compl.mem_nhds hzs
  have hzero : c =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hnhds] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hd : fderivWithin ℝ c Floer.closedStrip z = 0 := by
    rw [(hzero.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (hzero.eq_of_nhds)]
    exact fderivWithin_const_apply _
  rw [hzero.eq_of_nhds, hd]
  simp

/-- **Positive control**: the constant angled operator carries the angled frame `(1, i)`. -/
def angledControlFrame (θ : ℝ) {δ : ℝ} (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + θ|) :
    AngledFrame (stripConstantPrincipal J δ (Pθ θ) 4) where
  σ := fun _ ↦ 1
  τ := fun _ ↦ I
  measurable_σ := aestronglyMeasurable_const
  measurable_τ := aestronglyMeasurable_const
  angle := θ
  gap := hGap
  const := 2
  bound := ae_of_all _ fun _ ↦ by norm_num
  realized := by
    intro c hc
    obtain ⟨x, hx⟩ := exists_stripW1p_of_angledTest θ δ hc
    refine ⟨x, ?_⟩
    filter_upwards [stripConstantPrincipal_ae J δ (Pθ θ) 4 x, hx] with z hz hxz
    rw [hz, hxz]
    have hJ (w : ℂ) : J w = I * w := TauCeti.AlmostComplexStructure.ofComplexModule_apply w
    simp only [stripJet, Prod.smul_snd, Prod.smul_fst, hJ, frameField, stripDbar]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, Complex.one_re, Complex.one_im] <;> ring

/-- The control operator is onto by Theorem A (it is also invertible directly). -/
theorem surjective_angledControl (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + θ|) :
    Surjective (stripConstantPrincipal J δ (Pθ θ) 4) := by
  refine surjective_of_frames hδ
    (isInvertible_scalarStripAngled_const_of_weight_gap θ hδ hGap).isFredholm
    (ι := Empty) (κ := Unit) (fun e ↦ e.elim) (fun _ ↦ angledControlFrame θ hGap)
    (ae_of_all _ fun z ℓ _ hA ↦ ?_)
  obtain ⟨h1, hI⟩ := hA ()
  change ℓ 1 = 0 at h1
  change ℓ I = 0 at hI
  ext w
  rw [zero_apply, show w = w.re • (1 : ℂ) + w.im • I by
    apply Complex.ext <;> simp, map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero,
    add_zero]

end JainFirst.Unconditional.Polygon.Torus
