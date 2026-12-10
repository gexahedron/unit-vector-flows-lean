module

public import JainFirst.NativeInterface.V2.Strips
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth weighted jets in the native completion

Scalar expanding cutoffs preserve arbitrary curved boundary planes. Their raw
weighted jets converge in the declared norm, so a smooth field with integrable
weighted first jet belongs to the actual closed-span completion.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

private theorem closedStrip_uniqueDiff : UniqueDiffOn ℝ Floer.closedStrip := by
  have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

private theorem stripJet_continuousOn {ξ : Point → V}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (δ : ℝ) :
    ContinuousOn (stripJet δ ξ) Floer.closedStrip := by
  have hd := hξ.continuousOn_fderivWithin closedStrip_uniqueDiff le_rfl
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).continuousOn.smul
    (hξ.continuousOn.prodMk
      ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const)))

private theorem stripJet_smul_cutoff {ξ : Point → V} {χ : Point → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (hχ : ContDiff ℝ 1 χ)
    (δ : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (fun w ↦ χ w • ξ w) z =
      (χ z • (stripJet δ ξ z).1,
        χ z • (stripJet δ ξ z).2.1 + fderiv ℝ χ z (1, 0) • (stripJet δ ξ z).1,
        χ z • (stripJet δ ξ z).2.2 + fderiv ℝ χ z (0, 1) • (stripJet δ ξ z).1) := by
  have hd := fderivWithin_fun_smul (closedStrip_uniqueDiff z hz)
    (hχ.differentiable one_ne_zero z).differentiableWithinAt
    (hξ.differentiableOn one_ne_zero z hz)
  rw [(hχ.differentiable one_ne_zero z).fderivWithin (closedStrip_uniqueDiff z hz)] at hd
  simp only [stripJet, hd, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Prod.smul_mk, smul_add, smul_smul]
  simp only [mul_comm]

private theorem norm_stripJet_smul_cutoff_le {ξ : Point → V} {χ : Point → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (hχ : ContDiff ℝ 1 χ)
    {C : ℝ} (hC : 0 ≤ C) (hχb : ∀ z, ‖χ z‖ ≤ 1)
    (hDb : ∀ z, ‖fderiv ℝ χ z‖ ≤ C) (δ : ℝ)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    ‖stripJet δ (fun w ↦ χ w • ξ w) z‖ ≤ (1 + C) * ‖stripJet δ ξ z‖ := by
  rw [stripJet_smul_cutoff hξ hχ δ hz]
  let j := stripJet δ ξ z
  have hv : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hs : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have ht : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hdir (v : Point) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ z v‖ ≤ C := by
    exact ((fderiv ℝ χ z).le_opNorm v).trans (by simpa [hv] using hDb z)
  have hscalar (w : V) (hw : ‖w‖ ≤ ‖j‖) : ‖χ z • w‖ ≤ ‖j‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχb z)).trans hw
  have hder (v : Point) (hvn : ‖v‖ = 1) : ‖fderiv ℝ χ z v • j.1‖ ≤ C * ‖j‖ := by
    rw [norm_smul]
    exact mul_le_mul (hdir v hvn) hv (norm_nonneg _) hC
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact (hscalar j.1 hv).trans (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith))
  · exact (norm_add_le _ _).trans ((add_le_add (hscalar j.2.1 hs)
      (hder (1, 0) (by simp [Prod.norm_def]))).trans_eq (by ring))
  · exact (norm_add_le _ _).trans ((add_le_add (hscalar j.2.2 ht)
      (hder (0, 1) (by simp [Prod.norm_def]))).trans_eq (by ring))

/-- Every smooth curved-boundary field whose growing weighted jet is in `Lᵖ`
is approximated by the literal compactly supported native core. -/
theorem exists_stripCore_approximation (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (ξ : Point → V) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    (hLp : MemLp (stripJet δ ξ) p μ) :
    ∃ f : ℕ → Lp (V × V × V) p μ, (∀ n, f n ∈ stripCore δ planes p) ∧
      Tendsto f atTop (𝓝 (hLp.toLp (stripJet δ ξ))) := by
  let χ : ContDiffBump (0 : Point) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ 1 χ z‖ ≤ C :=
    ((χ.contDiff : ContDiff ℝ ∞ (fun z : Point ↦ χ z)).continuous_iteratedFDeriv
      (m := 1) (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv 1)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  let cutoff (n : ℕ) (z : Point) : ℝ := χ ((r n)⁻¹ • z)
  let η (n : ℕ) (z : Point) : V := cutoff n z • ξ z
  have hr (n : ℕ) : 1 ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcut (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
    χ.contDiff.comp (contDiff_const_smul _)
  have hcutb (n : ℕ) (z : Point) : ‖cutoff n z‖ ≤ 1 := by
    exact (Real.norm_of_nonneg χ.nonneg).trans_le χ.le_one
  have hcutD (n : ℕ) (z : Point) : ‖fderiv ℝ (cutoff n) z‖ ≤ C := by
    simpa only [sub_zero, norm_zero, add_zero, norm_iteratedFDeriv_one] using
      norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm hC (hr n) (0 : ℝ) z
  have hη (n : ℕ) : ContDiffOn ℝ ∞ (η n) Floer.closedStrip :=
    (hcut n).contDiffOn.smul hξ
  have hηc (n : ℕ) : HasCompactSupport (η n) :=
    (χ.hasCompactSupport.comp_smul (by
      exact inv_ne_zero (ne_of_gt (zero_lt_one.trans_le (hr n))))).smul_right
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hsub : Floer.openStrip ⊆ Floer.closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hmeas (n : ℕ) : AEStronglyMeasurable (stripJet δ (η n)) μ :=
    ((stripJet_continuousOn ((hη n).of_le (by simp)) δ).mono hsub).aestronglyMeasurable
      hopen.measurableSet
  have hbound (n : ℕ) : ∀ᵐ z ∂μ,
      ‖stripJet δ (η n) z‖ ≤ (1 + C) * ‖stripJet δ ξ z‖ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact norm_stripJet_smul_cutoff_le (hξ.of_le (by simp))
      ((hcut n).of_le (by simp)) hC₀ (hcutb n) (hcutD n) δ (hsub hz)
  have hmem (n : ℕ) : MemLp (stripJet δ (η n)) p μ := by
    refine (hLp.const_smul (1 + C)).of_le (hmeas n) ?_
    filter_upwards [hbound n] with z hz
    simpa only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + C)] using hz
  have hlocal (z : Point) : ∀ᶠ n in atTop, stripJet δ (η n) z = stripJet δ ξ z := by
    have ht : Tendsto (fun n : ℕ ↦ (r n)⁻¹ • z) atTop (𝓝 0) := by
      have hrTop : Tendsto r atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by dsimp [r]; linarith)
          tendsto_natCast_atTop_atTop
      simpa only [zero_smul, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp hrTop).smul_const z
    filter_upwards [ht.eventually (eventually_eventually_nhds.2 χ.eventuallyEq_one)] with n hn
    have heq : η n =ᶠ[𝓝 z] ξ := by
      filter_upwards [(continuous_const_smul ((r n)⁻¹ : ℝ)).continuousAt.eventually hn]
        with w hw
      simp only [η, cutoff, hw, Pi.one_apply, one_smul]
    simp only [stripJet, heq.self_of_nhds, heq.fderivWithin_eq_of_nhds]
  have hlimit : Tendsto (fun n ↦ eLpNorm
      (stripJet δ (η n) - stripJet δ ξ) p μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 + C).toNNReal) hp
      (Eventually.of_forall hmeas) hLp (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun z ↦ (tendsto_congr' (hlocal z)).mpr tendsto_const_nhds)
    filter_upwards [hbound n] with z hz
    have hb : ‖stripJet δ (η n) z - stripJet δ ξ z‖ ≤ (2 + C) * ‖stripJet δ ξ z‖ := by
      calc
        _ ≤ ‖stripJet δ (η n) z‖ + ‖stripJet δ ξ z‖ := norm_sub_le _ _
        _ ≤ (1 + C) * ‖stripJet δ ξ z‖ + ‖stripJet δ ξ z‖ := add_le_add hz le_rfl
        _ = _ := by ring
    simpa only [ofReal_norm, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + C)] using ENNReal.ofReal_le_ofReal hb
  refine ⟨fun n ↦ (hmem n).toLp (stripJet δ (η n)), ?_, ?_⟩
  · intro n
    refine ⟨η n, hη n, hηc n, ?_, (hmem n).coeFn_toLp⟩
    intro s
    exact ⟨(planes false s).smul_mem _ (hplanes s).1,
      (planes true s).smul_mem _ (hplanes s).2⟩
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ hLp).mpr hlimit

/-- Smooth integrable weighted jets lie in the original closed-span completion;
the varying boundary planes are preserved by the scalar cutoffs. -/
theorem mem_stripW1p_of_smooth (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (ξ : Point → V) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    (hLp : MemLp (stripJet δ ξ) p μ) :
    hLp.toLp (stripJet δ ξ) ∈ StripW1p δ planes p := by
  obtain ⟨f, hf, ht⟩ := exists_stripCore_approximation δ planes p hp ξ hξ hplanes hLp
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span (hf n)))

end JainFirst.Native.StripAnalysis
