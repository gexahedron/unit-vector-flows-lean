module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.StripGluingChartBounds
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Uniform closed-strip first-jet estimates under finite-dimensional composition

The end rates hold for every transverse parameter including both endpoints.
Smooth maps near the limiting value preserve the same rate. Finite affine
samples of the same strip retain this estimate with the native strip derivative.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Composition with a map differentiable with continuous first derivative
near the limiting vector preserves a genuine uniform end first-jet bound. -/
theorem exists_closedStrip_tail_C1_comp {f : Point → V} (g : V → W) {a : V}
    (hg : ContDiffAt ℝ 1 g a) {ℓ : Filter ℝ} {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ ℓ (𝓝 0)) {C : ℝ} (hC : 0 < C)
    (hTail : ∀ᶠ s in ℓ, ∀ t ∈ Width, DifferentiableWithinAt ℝ f S (s, t) ∧
      ‖f (s, t) - a‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ C * ρ s) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ t ∈ Width,
      ‖g (f (s, t)) - g a‖ + ‖fderivWithin ℝ (g ∘ f) S (s, t)‖ ≤ B * ρ s := by
  let h := fun q : V ↦ g (q + a) - g a
  have hh : ContDiffAt ℝ 1 h 0 := by
    have ha : ContDiffAt ℝ 1 (fun q : V ↦ q + a) 0 := contDiffAt_id.add contDiffAt_const
    have hg' : ContDiffAt ℝ 1 g ((0 : V) + a) := by simpa only [zero_add] using hg
    exact (hg'.comp (0 : V) ha).sub contDiffAt_const
  obtain ⟨B, hB, r, hr, hlocal⟩ := StripGluing.exists_local_C1_bound hh
    (show h 0 = 0 by simp [h])
  have hsmall : ∀ᶠ s in ℓ, C * ρ s < r := by
    have hrate := hρ.const_mul C
    rw [mul_zero] at hrate
    exact hrate.eventually (gt_mem_nhds hr)
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  filter_upwards [hTail, hsmall] with s hs hsr
  intro t ht
  let z : Point := (s, t)
  let q := f z - a
  let D := fderivWithin ℝ f S z
  have hq : q ∈ ball 0 r := mem_ball_zero_iff.mpr
    ((le_add_of_nonneg_right (norm_nonneg D)).trans_lt ((hs t ht).2.trans_lt hsr))
  obtain ⟨hd, hv, hD⟩ := hlocal q hq
  have hqf : q + a = f z := sub_add_cancel _ _
  have hd' : DifferentiableAt ℝ g (f z) := by
    let k := fun v : V ↦ v - a
    have hk : DifferentiableAt ℝ k (f z) := differentiableAt_id.sub_const a
    have hfun : h ∘ k + (fun _ : V ↦ g a) = g := by
      funext v
      simp [h, k, Function.comp_apply, Pi.add_apply]
    rw [← hfun]
    exact (hd.comp (f z) hk).add (differentiableAt_const _)
  have hD' : ‖fderiv ℝ g (f z)‖ ≤ B := by
    simpa only [h, fderiv_sub_const, fderiv_comp_add_right, hqf] using hD
  have hderiv : fderivWithin ℝ (g ∘ f) S z = (fderiv ℝ g (f z)).comp D :=
    (hd'.hasFDerivAt.comp_hasFDerivWithinAt z (hs t ht).1.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip z ht)
  have hderivB : ‖fderivWithin ℝ (g ∘ f) S z‖ ≤ B * ‖D‖ := by
    rw [hderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hD' (norm_nonneg D))
  have hv' : ‖g (f z) - g a‖ ≤ B * ‖f z - a‖ := by
    simpa only [h, hqf] using hv
  calc
    _ ≤ B * ‖f z - a‖ + B * ‖D‖ := add_le_add hv' hderivB
    _ = B * (‖f z - a‖ + ‖D‖) := (mul_add _ _ _).symm
    _ ≤ B * (C * ρ s) := mul_le_mul_of_nonneg_left (hs t ht).2 hB.le
    _ = _ := (mul_assoc _ _ _).symm

/-- The affine transverse sample uses the same longitudinal coordinate. -/
def stripAffineSample (a : ℝ) (z : Point) : Point := (z.1, (1 - a) * (1 / 2) + a * z.2)

private theorem stripAffineSample_mapsTo {a : ℝ} (ha : a ∈ Width) : MapsTo (stripAffineSample a) S S := by
  intro z hz
  change z.2 ∈ Width at hz
  change (1 - a) * (1 / 2) + a * z.2 ∈ Width
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (by norm_num)) (mul_nonneg ha.1 hz.1), ?_⟩
  have hle : a * z.2 ≤ a * 1 := mul_le_mul_of_nonneg_left hz.2 ha.1
  linarith [ha.2]

private theorem hasFDerivAt_stripAffineSample (a : ℝ) (z : Point) :
    HasFDerivAt (stripAffineSample a)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_smul a).const_add ((1 - a) * (1 / 2)))

/-- A finite family of affine transverse samples retains the original
longitudinal bound, since all sample derivatives have norm at most one. -/
theorem closedStrip_tail_C1_affineSamples {f : Point → V} {a : V}
    {ι : Type} [Fintype ι] (t₀ : ι → ℝ) (ht₀ : ∀ i, t₀ i ∈ Width)
    {ℓ : Filter ℝ} {C : ℝ} {ρ : ℝ → ℝ}
    (hTail : ∀ᶠ s in ℓ, ∀ t ∈ Width, DifferentiableWithinAt ℝ f S (s, t) ∧
      ‖f (s, t) - a‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ C * ρ s)
    (hNonneg : ∀ᶠ s in ℓ, 0 ≤ C * ρ s) :
    let F := fun z i ↦ f (stripAffineSample (t₀ i) z)
    ∀ᶠ s in ℓ, ∀ t ∈ Width, DifferentiableWithinAt ℝ F S (s, t) ∧
      ‖F (s, t) - (fun _ ↦ a)‖ + ‖fderivWithin ℝ F S (s, t)‖ ≤ (2 * C) * ρ s := by
  let F := fun z i ↦ f (stripAffineSample (t₀ i) z)
  let L := fun i ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (t₀ i • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (i : ι) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change max ‖z.1‖ ‖t₀ i * z.2‖ ≤ 1 * max ‖z.1‖ ‖z.2‖
    rw [one_mul, norm_mul, Real.norm_of_nonneg (ht₀ i).1]
    exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) (ht₀ i).2).trans (le_max_right _ _))
  filter_upwards [hTail, hNonneg] with s hs hnon
  intro t ht
  let z : Point := (s, t)
  let q := fun i ↦ stripAffineSample (t₀ i) z
  let D := fun i ↦ (fderivWithin ℝ f S (q i)).comp (L i)
  have hq (i : ι) : (q i).2 ∈ Width := stripAffineSample_mapsTo (ht₀ i) ht
  have hderiv (i : ι) : HasFDerivWithinAt (fun w ↦ F w i) (D i) S z :=
    (hs (q i).2 (hq i)).1.hasFDerivWithinAt.comp z
      (hasFDerivAt_stripAffineSample (t₀ i) z).hasFDerivWithinAt (stripAffineSample_mapsTo (ht₀ i))
  have hF : HasFDerivWithinAt F (ContinuousLinearMap.pi D) S z :=
    hasFDerivWithinAt_pi.2 hderiv
  have hv : ‖F z - (fun _ ↦ a)‖ ≤ C * ρ s := by
    apply (pi_norm_le_iff_of_nonneg hnon).2
    intro i
    exact (le_add_of_nonneg_right (norm_nonneg (fderivWithin ℝ f S (q i)))).trans (hs (q i).2 (hq i)).2
  have hd : ‖fderivWithin ℝ F S z‖ ≤ C * ρ s := by
    rw [hF.fderivWithin (uniqueDiffOn_closedStrip z ht)]
    apply ContinuousLinearMap.opNorm_le_bound _ hnon
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hnon (norm_nonneg v))).2
    intro i
    change ‖D i v‖ ≤ _
    have hDi : ‖D i‖ ≤ C * ρ s := by
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      calc ‖fderivWithin ℝ f S (q i)‖ * ‖L i‖ ≤ ‖fderivWithin ℝ f S (q i)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hL i)
      _ ≤ _ := (le_add_of_nonneg_left (norm_nonneg (f (q i) - a))).trans (hs (q i).2 (hq i)).2
    exact ((D i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hDi (norm_nonneg v))
  exact ⟨hF.differentiableWithinAt, (add_le_add hv hd).trans (by ring_nf; exact le_rfl)⟩

end JainFirst.Native.StripAnalysis
