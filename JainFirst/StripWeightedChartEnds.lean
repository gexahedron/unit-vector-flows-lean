module

public import JainFirst.StripGluingMorrey
public import JainFirst.StripRegularityEnds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform chord ends in weighted strip charts

GLU3's strip Morrey estimate turns membership of an exponentially weighted classical jet
in `Lᵖ`, for `p > 2`, into a uniform exponential estimate, including the boundary lines.
Consequently weighted charts have uniform limits at their prescribed, possibly nonconstant,
chords. The proof applies to arbitrary maps in these charts and so allows varying `J`.
It does not assert that every finite-energy geometric solution belongs to such a chart.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A classical representative with an `Lᵖ` jet, `p > 2`, is uniformly bounded on the
closed strip. This reuses GLU3's Morrey constant, which is independent of position. -/
theorem exists_uniform_strip_bound_of_jet_memLp [CompleteSpace V]
    {p : ℝ≥0} (hp : 2 < p) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn ξ (univ ×ˢ Icc 0 1)) (hLp : MemLp (jet ξ) p stripMeasure) :
    ∃ C ≥ 0, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := JainFirst.StripGluing.Sobolev.exists_enorm_le_mul_eLpNorm_jet
    (V := V) hp
  refine ⟨((C : ℝ≥0∞) * eLpNorm (jet ξ) p stripMeasure).toReal,
    ENNReal.toReal_nonneg, fun z hz ↦ ?_⟩
  have hfin : (C : ℝ≥0∞) * eLpNorm (jet ξ) p stripMeasure ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hLp.eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin (hC hξ hc z hz)
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] using h

/-- A weighted error with an `Lᵖ` jet has an actual uniform exponential estimate.
The sign of `rate` is arbitrary; positive and negative end weights are both covered. -/
theorem exists_exp_strip_bound_of_weighted_jet [CompleteSpace V]
    {p : ℝ≥0} (hp : 2 < p) {ξ : ℝ × ℝ → V} (rate : ℝ)
    (hξ : ContDiffOn ℝ 1 ξ (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn ξ (univ ×ˢ Icc 0 1))
    (hLp : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (rate * z.1) • ξ z))
      p stripMeasure) :
    ∃ C ≥ 0, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖ξ z‖ ≤ C * Real.exp (-rate * z.1) := by
  have hw : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp (rate * z.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_strip_bound_of_jet_memLp hp
    (hw.contDiffOn.smul hξ) (hw.continuous.continuousOn.smul hc) hLp
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h := hbound z hz
  change ‖Real.exp (rate * z.1) • ξ z‖ ≤ C at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have h' : ‖ξ z‖ ≤ C / Real.exp (rate * z.1) :=
    (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)
  simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using h'

/-- A positive exponential weight on the positive-end error gives uniform convergence
to the full time-dependent chord, with no equation or fixed-`J` assumption. -/
theorem tendstoUniformlyOn_atTop_of_weighted_jet [CompleteSpace V]
    {p : ℝ≥0} (hp : 2 < p) {u : ℝ × ℝ → V} {x : ℝ → V} {δ : ℝ}
    (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z - x z.2) (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn (fun z : ℝ × ℝ ↦ u z - x z.2) (univ ×ˢ Icc 0 1))
    (hLp : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (δ * z.1) • (u z - x z.2)))
      p stripMeasure) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1) := by
  obtain ⟨C, -, hC⟩ := exists_exp_strip_bound_of_weighted_jet hp δ hu hc hLp
  exact tendstoUniformlyOn_atTop_of_exp_bound hδ
    (Eventually.of_forall fun s t ht ↦ hC (s, t) ⟨mem_univ _, ht⟩)

/-- A negative exponential weight on the negative-end error gives uniform chord convergence. -/
theorem tendstoUniformlyOn_atBot_of_weighted_jet [CompleteSpace V]
    {p : ℝ≥0} (hp : 2 < p) {u : ℝ × ℝ → V} {x : ℝ → V} {δ : ℝ}
    (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z - x z.2) (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn (fun z : ℝ × ℝ ↦ u z - x z.2) (univ ×ˢ Icc 0 1))
    (hLp : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-δ * z.1) • (u z - x z.2)))
      p stripMeasure) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x atBot (Icc 0 1) := by
  obtain ⟨C, -, hC⟩ := exists_exp_strip_bound_of_weighted_jet hp (-δ) hu hc hLp
  apply tendstoUniformlyOn_atBot_of_exp_bound hδ
  exact Eventually.of_forall fun s t ht ↦ by
    simpa only [neg_neg] using hC (s, t) ⟨mem_univ _, ht⟩

/-- Weighted errors at both ends bound the entire coordinate image by a compact set.
This supplies the spatial compact set for UREG2's uniform parameter support construction. -/
theorem exists_compact_stripImage_of_weighted_jets [FiniteDimensional ℝ V]
    {p : ℝ≥0} (hp : 2 < p) {u : ℝ × ℝ → V} {xm xp : ℝ → V} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 1 u (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn u (univ ×ˢ Icc 0 1)) (hxm : ContDiff ℝ 1 xm)
    (hxp : ContDiff ℝ 1 xp)
    (hm : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-δ * z.1) • (u z - xm z.2)))
      p stripMeasure)
    (hp' : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (δ * z.1) • (u z - xp z.2)))
      p stripMeasure) :
    ∃ C : Set V, IsCompact C ∧ ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, u z ∈ C := by
  have hmc : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ xm z.2) := hxm.comp contDiff_snd
  have hpc : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ xp z.2) := hxp.comp contDiff_snd
  exact exists_compact_stripImage isCompact_Icc hc hxm.continuous.continuousOn
    hxp.continuous.continuousOn
    (tendstoUniformlyOn_atBot_of_weighted_jet hp hδ (hu.sub hmc.contDiffOn)
      (hc.sub hmc.continuous.continuousOn) hm)
    (tendstoUniformlyOn_atTop_of_weighted_jet hp hδ (hu.sub hpc.contDiffOn)
      (hc.sub hpc.continuous.continuousOn) hp')

end JainFirst.UREG
