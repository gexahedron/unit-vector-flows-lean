/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

public import TauCeti.Analysis.Sobolev.Local.Reflection
public import TauCeti.Analysis.Sobolev.Local.HalfPlane
import all TauCeti.Analysis.Sobolev.Local.Reflection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Reflection support for the boundary elliptic bootstrap

This file backports the cutoff-layer identity, continuity of higher reflection, and
local smooth extension for coefficients depending on both the source and target.
Existing pinned reflection and integration-by-parts proofs are reused.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter Complex
open scoped ContDiff Topology Distributions ENNReal Polynomial ComplexConjugate

/-- The smooth transition has derivative zero on the negative closed half-line. -/
private theorem Real.smoothTransition.deriv_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with y
  rw [Real.smoothTransition.zero_of_nonpos hx]
  exact Real.smoothTransition.nonneg y

/-- The smooth transition has derivative zero beyond one. -/
private theorem Real.smoothTransition.deriv_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  filter_upwards with y
  rw [Real.smoothTransition.one_of_one_le hx]
  exact Real.smoothTransition.le_one y

/-- Closed upper half-planes are closed. -/
theorem Complex.isClosed_setOfPred_le_im (a : ℝ) : IsClosed {z : ℂ | a ≤ z.im} :=
  isClosed_le continuous_const continuous_im

/-- The intersection of an open set with a closed upper half-plane is locally closed. -/
theorem IsOpen.isLocallyClosed_inter_setOfPred_le_im {U : Set ℂ} (hU : IsOpen U) (a : ℝ) :
    IsLocallyClosed (U ∩ {z : ℂ | a ≤ z.im}) :=
  hU.isLocallyClosed.inter (Complex.isClosed_setOfPred_le_im a).isLocallyClosed

namespace TauCeti

open Metric

/-- A function continuous on `Ω ∩ {0 ≤ im}` and zero on `Ω ∩ ℝ` is uniformly small near the axis
on every compact subset of `Ω ∩ {0 ≤ im}`. -/
theorem exists_forall_norm_lt_of_im_lt {E : Type*} [NormedAddCommGroup E] {Ω : Opens ℂ}
    {g : ℂ → E}
    (hgc : ContinuousOn g ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) (hg0 : ∀ x : ℝ, (x : ℂ) ∈ Ω → g x = 0)
    {T : Set ℂ} (hT : IsCompact T) (hTΩ : T ⊆ Ω) (hT0 : T ⊆ {z | 0 ≤ z.im}) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ z ∈ T, z.im < δ → ‖g z‖ < ε := by
  have hclosed : IsClosed {z : ℂ | 0 ≤ z.im} := Complex.isClosed_setOfPred_le_im 0
  obtain ⟨r, hr, hrΩ⟩ := hT.exists_cthickening_subset_open Ω.isOpen hTΩ
  have hC : IsCompact (cthickening r T ∩ {z : ℂ | 0 ≤ z.im}) := hT.cthickening.inter_right hclosed
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous
    (hgc.mono fun z hz => ⟨hrΩ hz.1, hz.2⟩)) ε hε
  refine ⟨min δ r, lt_min hδ hr, fun z hzT hzδ => ?_⟩
  have hz0 : 0 ≤ z.im := hT0 hzT
  have hdist : dist (z.re : ℂ) z = z.im := by
    rw [Complex.dist_eq_re_im]
    simp [Real.sqrt_sq hz0]
  have hz' : (z.re : ℂ) ∈ cthickening r T ∩ {z : ℂ | 0 ≤ z.im} :=
    ⟨mem_cthickening_of_dist_le _ z r T hzT (by linarith [min_le_right δ r]), by simp⟩
  have h := hgδ z ⟨self_subset_cthickening T hzT, hz0⟩ _ hz'
    (by rw [dist_comm, hdist]; linarith [min_le_left δ r])
  rwa [hg0 _ (hrΩ hz'.1), dist_zero_right] at h


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {d : Fin k → ℝ} {g : ℂ → F}

/-- The node dilations map the lower part of `Ω` into its upper part, provided they map the open
lower part of `Ω` into `Ω`: points of the real axis are fixed. -/
private theorem mapsTo_imDilation_higherReflectionNode {Ω : Set ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → ∀ j : Fin k, imDilation (higherReflectionNode j) z ∈ Ω)
    (j : Fin k) :
    MapsTo (imDilation (higherReflectionNode j)) (Ω ∩ {z | z.im ≤ 0}) (Ω ∩ {z | 0 ≤ z.im}) := by
  rintro z ⟨hzΩ, hz : z.im ≤ 0⟩
  refine ⟨?_, ?_⟩
  · rcases hz.lt_or_eq with hz | hz
    · exact hΩ z hzΩ hz j
    · rwa [imDilation_of_im_eq_zero _ hz]
  · simpa [imDilation_apply_im] using
      mul_nonneg_of_nonpos_of_nonpos (higherReflectionNode_neg j).le hz

/-- **Continuity of the reflection.** If the node dilations map the lower part of `Ω` into `Ω` and
the weights sum to one, the reflection of a map `g` continuous on `Ω ∩ {0 ≤ im}` is continuous on
`Ω`: on the real axis every reflected copy takes the value of `g` itself. -/
theorem continuousOn_planarReflection (hd : ∑ j, d j = 1) {Ω : Set ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → ∀ j : Fin k, imDilation (higherReflectionNode j) z ∈ Ω)
    (hg : ContinuousOn g (Ω ∩ {z | 0 ≤ z.im})) :
    ContinuousOn (planarReflection d g) Ω := by
  have heq : planarReflection d g = fun z => if 0 ≤ z.im then g z else
      ∑ j, d j • g (imDilation (higherReflectionNode j) z) := by
    funext z
    split_ifs with hz
    · exact planarReflection_of_nonneg _ _ hz
    · exact planarReflection_of_neg _ _ (not_le.1 hz)
  rw [heq]
  refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
  · rw [Complex.frontier_setOfPred_le_im] at hz
    simp only [imDilation_of_im_eq_zero _ hz.2, ← Finset.sum_smul, hd, one_smul]
  · rwa [(isClosed_le continuous_const Complex.continuous_im).closure_eq]
  · simp_rw [not_le, Complex.closure_setOfPred_im_lt]
    exact continuousOn_finsetSum _ fun j _ =>
      (hg.comp (imDilation (higherReflectionNode j)).continuous.continuousOn
        (mapsTo_imDilation_higherReflectionNode hΩ j)).const_smul _

/-- A continuous factor supported in the support of a compactly supported `χ` makes a function
that is locally integrable up to the real axis integrable on the open upper half-plane. -/
private theorem MemLpLoc.integrableOn_smul_setOf_im_pos {Ω : Opens ℂ} {h : ℂ → F}
    (hh : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) h) {β : Type*} [Zero β] {χ : ℂ → β}
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ∩ {z : ℂ | 0 ≤ z.im} ⊆ Ω) {f : ℂ → ℝ}
    (hf : Continuous f) (hfχ : tsupport f ⊆ tsupport χ) :
    IntegrableOn (fun z ↦ f z • h z) {z : ℂ | 0 < z.im} :=
  (hh.integrableOn_smul hf (hχc.mono' ((subset_tsupport f).trans hfχ))
    (Complex.isClosed_setOfPred_le_im 0) fun _ hz ↦ ⟨hχΩ ⟨hfχ hz.1, hz.2⟩, hz.2⟩).mono_set
    (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)

/-- Multiplying an integrable function on the upper half-plane by the boundary-layer cutoffs does
not change its integral in the limit. -/
private theorem tendsto_setIntegral_imCutoff_smul {f : ℂ → F}
    (hf : IntegrableOn f {z : ℂ | 0 < z.im}) :
    Tendsto (fun n : ℕ => ∫ z in {z : ℂ | 0 < z.im}, imCutoff n z • f z) atTop
      (𝓝 (∫ z in {z : ℂ | 0 < z.im}, f z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => ((contDiff_imCutoff n).continuous.aestronglyMeasurable).smul
      hf.aestronglyMeasurable) hf.norm (fun n => Eventually.of_forall fun z => ?_)
    ((ae_restrict_iff' (measurableSet_lt measurable_const measurable_im)).2
      (Eventually.of_forall fun z hz => ?_))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_imCutoff_le n z)
  · exact tendsto_const_nhds.congr' <| (eventually_imCutoff_arg hz).mono fun n hn => by
      have h2 : 2 ≤ ((n : ℝ) + 1) * ((imReCLM z).fst - 0) := by
        rw [imReCLM_fst]
        linarith
      simp only [imCutoff, normalCutoff_eq_one h2, one_smul]

/-- The **boundary layer** of the integration by parts up to the real axis: the derivative, in a
direction with imaginary part `a`, of the cutoff `smoothTransition ((n + 1) im z - 1)` that
vanishes where `(n + 1) im z ≤ 1` and is one where `(n + 1) im z ≥ 2`. -/
def imCutoffLayer (n : ℕ) (a : ℝ) (z : ℂ) : ℝ :=
  deriv Real.smoothTransition (((n : ℝ) + 1) * z.im - 1) * (((n : ℝ) + 1) * a)

/-- The defining formula of `TauCeti.imCutoffLayer`. -/
theorem imCutoffLayer_def (n : ℕ) (a : ℝ) (z : ℂ) :
    imCutoffLayer n a z =
      deriv Real.smoothTransition (((n : ℝ) + 1) * z.im - 1) * (((n : ℝ) + 1) * a) :=
  (rfl)

/-- The boundary layer is continuous. -/
theorem continuous_imCutoffLayer (n : ℕ) (a : ℝ) : Continuous (imCutoffLayer n a) :=
  (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    ((continuous_const.mul continuous_im).sub continuous_const)).mul continuous_const

/-- The boundary layer vanishes off the open upper half-plane. -/
theorem imCutoffLayer_of_im_nonpos {n : ℕ} {a : ℝ} {z : ℂ} (hz : z.im ≤ 0) :
    imCutoffLayer n a z = 0 := by
  rw [imCutoffLayer_def, Real.smoothTransition.deriv_of_nonpos (imCutoff_arg_neg hz).le, zero_mul]

/-- The boundary layer vanishes where `(n + 1) im z ≥ 2`, where the cutoff is one. -/
theorem imCutoffLayer_of_two_le {n : ℕ} {a : ℝ} {z : ℂ} (hz : 2 ≤ ((n : ℝ) + 1) * z.im) :
    imCutoffLayer n a z = 0 := by
  rw [imCutoffLayer_def, Real.smoothTransition.deriv_of_one_le (by linarith), zero_mul]

/-- The boundary layer in a tangential direction vanishes. -/
@[simp]
theorem imCutoffLayer_zero_right (n : ℕ) (z : ℂ) : imCutoffLayer n 0 z = 0 := by
  simp [imCutoffLayer_def]

/-- The boundary layer of slope `n + 1` in a direction with imaginary part `a` is at most
`B (n + 1) |a|`, for a constant `B` bounding the derivative of the transition function. -/
theorem exists_abs_imCutoffLayer_le :
    ∃ B, 0 ≤ B ∧ ∀ (n : ℕ) (a : ℝ) (z : ℂ), |imCutoffLayer n a z| ≤ B * (((n : ℝ) + 1) * |a|) := by
  obtain ⟨B, hB⟩ := (Real.smoothTransition.contDiff.continuous_deriv le_rfl).norm
    |>.bddAbove_range_of_hasCompactSupport Real.smoothTransition.hasCompactSupport_deriv.norm
  refine ⟨B, (norm_nonneg _).trans (hB ⟨0, rfl⟩), fun n a z => ?_⟩
  have hBz : |deriv Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)| ≤ B := by
    simpa [Real.norm_eq_abs] using hB ⟨((n : ℝ) + 1) * z.im - 1, rfl⟩
  rw [imCutoffLayer_def, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  gcongr

/-- A function locally integrable up to the real axis, times `χ` and the boundary layer, is
integrable on the open upper half-plane, for `χ` continuous with compact support meeting
`{0 ≤ im}` inside `Ω`. -/
theorem MemLpLoc.integrableOn_mul_imCutoffLayer_smul {Ω : Opens ℂ} {g : ℂ → F}
    (hg : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ∩ {z : ℂ | 0 ≤ z.im} ⊆ Ω) (n : ℕ) (a : ℝ) :
    IntegrableOn (fun z => (χ z * imCutoffLayer n a z) • g z) {z : ℂ | 0 < z.im} :=
  hg.integrableOn_smul_setOf_im_pos hχc hχΩ (hχ.mul (continuous_imCutoffLayer n a))
    tsupport_mul_subset_left

/-- The weak derivative identity tested against `imCutoff n * χ`, which is supported in the open
upper part of `Ω`: the bulk terms plus the boundary layer. -/
private theorem setIntegral_imCutoff_identity {Ω : Opens ℂ} {g g' : ℂ → F} {v : ℂ}
    (hgW : HasWeakLineDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) g g' v)
    (hg : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ∩ {z : ℂ | 0 ≤ z.im} ⊆ Ω) (n : ℕ) :
    (∫ z in {z : ℂ | 0 < z.im}, (imCutoff n z * fderiv ℝ χ z v) • g z) +
      ∫ z in {z : ℂ | 0 < z.im}, (χ z * imCutoffLayer n v.im z) • g z =
        -∫ z in {z : ℂ | 0 < z.im}, (imCutoff n z * χ z) • g' z := by
  set H := {z : ℂ | 0 < z.im}
  have hdχ : Continuous fun z => fderiv ℝ χ z v :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hθs : tsupport (imCutoff n * χ) ⊆
      (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) : Set ℂ) := by
    intro z hz
    have h1 := tsupport_imCutoff_subset n (tsupport_mul_subset_left hz)
    rw [Opens.coe_interior, interior_inter_setOf_im_nonneg Ω.isOpen]
    exact ⟨hχΩ ⟨tsupport_mul_subset_right hz, (le_of_lt h1 : (0 : ℝ) ≤ z.im)⟩, h1⟩
  let θ : 𝓓(Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), ℝ) :=
    ⟨imCutoff n * χ, (contDiff_imCutoff n).mul hχ, hχc.mul_left, hθs⟩
  have hθ := hgW.integral_lineDeriv_smul_eq_neg_integral_smul θ
  have hcoe : ((θ : 𝓓(Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), ℝ)) : ℂ → ℝ) =
      imCutoff n * χ := by
    simp [θ, TestFunction.coe_mk]
  have hld (z : ℂ) : lineDeriv ℝ (imCutoff n * χ) z v =
      imCutoff n z * fderiv ℝ χ z v + χ z * imCutoffLayer n v.im z := by
    rw [((hasFDerivAt_imCutoff n z).mul (hχ.differentiable (by simp) z).hasFDerivAt
      ).hasLineDerivAt v |>.lineDeriv]
    simp only [imCutoffLayer_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, imCLM_apply]
    ring
  simp only [hcoe, hld, Pi.mul_apply] at hθ
  have hzero (z : ℂ) (hz : z ∉ H) : imCutoff n z = 0 ∧ imCutoffLayer n v.im z = 0 := by
    have hz' : z.im ≤ 0 := not_lt.1 hz
    refine ⟨imCutoff_eq_zero ?_, ?_⟩
    · nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    · exact imCutoffLayer_of_im_nonpos hz'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
      (f := fun z => (imCutoff n z * fderiv ℝ χ z v + χ z * imCutoffLayer n v.im z) • g z)
      fun z hz => by simp [hzero z hz],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
      (f := fun z => (imCutoff n z * χ z) • g' z) fun z hz => by simp [hzero z hz]] at hθ
  rw [← integral_add (hg.integrableOn_smul_setOf_im_pos (f := fun z => imCutoff n z *
    fderiv ℝ χ z v) hχc hχΩ ((contDiff_imCutoff n).continuous.mul hdχ)
    (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ v)))
    (hg.integrableOn_mul_imCutoffLayer_smul hχ.continuous hχc hχΩ n v.im)]
  simpa only [add_smul] using hθ

/-- **Integration by parts up to the real axis, given a vanishing boundary layer.** Let `g'` be a
weak derivative of `g` in the direction `v` on the upper part of `Ω`, with `g` and `g'` integrable
on compact subsets of `Ω ∩ {0 ≤ im}`, and let `χ` be smooth with compact support meeting
`{0 ≤ im}` inside `Ω`. If the boundary-layer integrals `∫_{0 < im} χ imCutoffLayer n v.im • g`
(`TauCeti.imCutoffLayer`) tend to `0`, the integration-by-parts identity holds on the upper
half-plane. -/
theorem HasWeakLineDerivOn.setIntegral_fderiv_smul_eq_neg_of_tendsto {Ω : Opens ℂ}
    {g g' : ℂ → F} {v : ℂ}
    (hgW : HasWeakLineDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) g g' v)
    (hg : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g)
    (hg' : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g')
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ∩ {z : ℂ | 0 ≤ z.im} ⊆ Ω)
    (hlayer : Tendsto (fun n : ℕ => ∫ z in {z : ℂ | 0 < z.im},
      (χ z * imCutoffLayer n v.im z) • g z) atTop (𝓝 0)) :
    ∫ z in {z : ℂ | 0 < z.im}, fderiv ℝ χ z v • g z =
      -∫ z in {z : ℂ | 0 < z.im}, χ z • g' z := by
  have := hgW.completeSpace
  have h1 := tendsto_setIntegral_imCutoff_smul (hg.integrableOn_smul_setOf_im_pos hχc hχΩ
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (tsupport_fderiv_apply_subset ℝ v))
  have h3 := tendsto_setIntegral_imCutoff_smul
    (hg'.integrableOn_smul_setOf_im_pos hχc hχΩ hχ.continuous subset_rfl)
  simp only [smul_smul] at h1 h3
  have hlim := h1.add hlayer
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (hlim.congr (setIntegral_imCutoff_identity hgW hg hχ hχc hχΩ))
    h3.neg

/-- Integration by parts along the real edge, with tangential direction or vanishing test. -/
theorem HasWeakLineDerivOn.setIntegral_fderiv_smul_eq_neg {Ω : Opens ℂ}
    {g g' : ℂ → F} {v : ℂ}
    (hgW : HasWeakLineDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) g g' v)
    (hg : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g)
    (hg' : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g')
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ∩ {z : ℂ | 0 ≤ z.im} ⊆ Ω)
    (hv : v.im = 0 ∨ ∀ x : ℝ, χ x = 0) :
    ∫ z in {z : ℂ | 0 < z.im}, fderiv ℝ χ z v • g z =
      -∫ z in {z : ℂ | 0 < z.im}, χ z • g' z :=
  TauCeti.setIntegral_fderiv_smul_eq_neg hgW hg hg' hχ hχc hχΩ hv

/-- At order one the node dilation of the reflection is conjugation, as a continuous linear map. -/
theorem imDilation_higherReflectionNode_fin_one_eq_conjCLE (j : Fin 1) :
    imDilation (higherReflectionNode j) = (conjCLE : ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.ext fun z => by
    rw [imDilation_higherReflectionNode_fin_one, ContinuousLinearEquiv.coe_coe, conjCLE_apply]

/-- If conjugation maps the lower part of a set into the set, so does the node dilation of the
order-one reflection, which is conjugation: the stability hypothesis of the
`TauCeti.planarReflection` lemmas with a single weight. -/
theorem imDilation_higherReflectionNode_fin_one_mem {Ω : Set ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → conj z ∈ Ω) :
    ∀ z ∈ Ω, z.im < 0 → ∀ j : Fin 1, imDilation (higherReflectionNode j) z ∈ Ω :=
  fun z hz hneg j => by
    rw [imDilation_higherReflectionNode_fin_one]
    exact hΩ z hz hneg

/-- Every weak derivative on the open upper part of a member of `W^{m+1,p}_loc(Ω ∩ {0 ≤ im})` is in
`W^{m,p}_loc(Ω ∩ {0 ≤ im})`, not only the one supplied by the definition: the two agree off the
axis, which is a null set. -/
theorem MemWkpLoc.memWkpLoc_of_hasWeakFDerivOn_inter_setOf_im_nonneg {p : ℝ≥0∞} {m : ℕ}
    {Ω : Opens ℂ} {u : ℂ → F} (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) u)
    {D : ℂ → ℂ →L[ℝ] F}
    (hD : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) u D) :
    MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) m D := by
  obtain ⟨-, D', hD', hD'm⟩ := memWkpLoc_succ_iff.1 hu
  exact hD'm.congr_ae
    (by rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior Ω)]
        exact hD'.ae_eq hD)

section Product

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

variable (E) in
/-- The real coordinates `(im z, (re z, y))` of `ℂ × E`, with the normal coordinate first, as used
by the half-space extension. -/
private def imReProdEquiv : (ℂ × E) ≃L[ℝ] (ℝ × (ℝ × E)) :=
  ((Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ E)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ E)

private theorem imReProdEquiv_apply (q : ℂ × E) :
    imReProdEquiv E q = (q.1.im, (q.1.re, q.2)) :=
  rfl

private theorem im_fst_imReProdEquiv_symm (w : ℝ × (ℝ × E)) :
    ((imReProdEquiv E).symm w).1.im = w.1 := by
  obtain ⟨q, rfl⟩ := (imReProdEquiv E).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply, imReProdEquiv_apply]

/-- Near every point of a relatively open subset `W ∩ {q | 0 ≤ q.1.im}` of `ℂ × E`, a `Cᵏ` map on
it agrees with a map that is `Cᵏ` on an open neighbourhood of the point. The only hypothesis on `E`
is that `ℝ × (ℝ × E)` has smooth bump functions, as it does for finite-dimensional `E`. At a point
with `q.1.im = 0` the extension reflects across `{q | q.1.im = 0}`. This is the form of
`TauCeti.exists_contDiffOn_eqOn_inter_setOf_im_nonneg` for maps that also depend on a point of `E`,
such as the coefficients of a Cauchy-Riemann operator in a boundary chart. -/
theorem exists_contDiffOn_eqOn_inter_setOf_fst_im_nonneg [HasContDiffBump (ℝ × (ℝ × E))]
    {g : ℂ × E → G} {W : Set (ℂ × E)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ k g (W ∩ {q | 0 ≤ q.1.im})) {q₀ : ℂ × E} (hq₀ : q₀ ∈ W ∩ {q | 0 ≤ q.1.im}) :
    ∃ T : Set (ℂ × E), IsOpen T ∧ q₀ ∈ T ∧ ∃ G' : ℂ × E → G, ContDiffOn ℝ k G' T ∧
      EqOn G' g ((W ∩ {q | 0 ≤ q.1.im}) ∩ T) := by
  rcases (mem_ofPred.1 hq₀.2).lt_or_eq with hpos | hzero
  · exact ⟨W ∩ {q | 0 < q.1.im},
      hW.inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)),
      ⟨hq₀.1, hpos⟩, g, hg.mono fun q hq => ⟨hq.1, (mem_ofPred.1 hq.2).le⟩, fun _ _ => rfl⟩
  · have hge : ContDiffOn ℝ k (g ∘ (imReProdEquiv E).symm)
        (HalfSpaceExtension.upperHalfSpace (ℝ × E) ∩ (imReProdEquiv E).symm ⁻¹' W) := by
      refine hg.comp (imReProdEquiv E).symm.contDiff.contDiffOn fun w hw => ⟨hw.2, ?_⟩
      simpa only [mem_ofPred_eq, im_fst_imReProdEquiv_symm] using
        HalfSpaceExtension.mem_upperHalfSpace.1 hw.1
    have hq₀W : ((0 : ℝ), (q₀.1.re, q₀.2)) ∈ (imReProdEquiv E).symm ⁻¹' W := by
      rw [mem_preimage, hzero, ← imReProdEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hq₀.1
    obtain ⟨G', hG', hGg⟩ := HalfSpaceExtension.exists_local_contDiff_extension_halfSpace k
      (g ∘ (imReProdEquiv E).symm) (hW.preimage (imReProdEquiv E).symm.continuous) hge _ hq₀W
    obtain ⟨T, hT, hTo, hq₀T⟩ := _root_.eventually_nhds_iff.1 hGg
    refine ⟨imReProdEquiv E ⁻¹' T, hTo.preimage (imReProdEquiv E).continuous, ?_,
      G' ∘ imReProdEquiv E, (hG'.comp (imReProdEquiv E).contDiff).contDiffOn, fun q hq => ?_⟩
    · rw [mem_preimage, imReProdEquiv_apply, ← hzero]
      exact hq₀T
    · simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
        hT _ hq.2 (by simpa only [imReProdEquiv_apply] using mem_ofPred.1 hq.1.2)

end Product

end TauCeti
