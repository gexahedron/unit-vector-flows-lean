module

public import JainFirst.StripGluingMorrey
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Sequences
import all JainFirst.StripGluingSobolev

/-!
# Continuous strip corrections, boundary traces and ends

The Morrey embedding of the completed boundary jet space gives a canonical continuous
representative. It agrees almost everywhere with the value component of the jet, satisfies
the closed boundary planes everywhere, and tends uniformly to zero along both ends. These
statements apply to actual completed corrections, without assuming a smooth representative.

The extension and approximation proofs follow newer Tau Ceti's strip `W1p` module, adapted
to GLU2's existing completion. Elliptic smoothness and weighted finite energy remain separate.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F₀ F₁ : Submodule ℝ V}

private theorem testSection_bounded (ξ : testSection F₀ F₁) :
    ∃ C : ℝ, ∀ z : ℝ × unitInterval, ‖ξ.1 (z.1, z.2)‖ ≤ C := by
  obtain ⟨hξ, -, -, R, hR⟩ := mem_testSection_iff.mp ξ.2
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -|R|) (b := |R|)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hξ.continuous.continuousOn
  refine ⟨max C 0, fun z ↦ ?_⟩
  by_cases hz : |z.1| ≤ |R|
  · exact (hC _ ⟨abs_le.mp hz, z.2.property⟩).trans (le_max_left _ _)
  · rw [hR _ _ ((le_abs_self R).trans (not_le.mp hz).le), norm_zero]
    exact le_max_right _ _

private def testSectionToBCF : testSection F₀ F₁ →ₗ[ℝ] (ℝ × unitInterval →ᵇ V) where
  toFun ξ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ ξ.1 (z.1, z.2))
    ((mem_testSection_iff.mp ξ.2).1.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (testSection_bounded ξ).choose (testSection_bounded ξ).choose_spec
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem testSectionToBCF_apply (ξ : testSection F₀ F₁) (z : ℝ × unitInterval) :
    testSectionToBCF ξ z = ξ.1 (z.1, z.2) := rfl

variable [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem exists_norm_testSectionToBCF_le (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ, ∀ ξ : testSection F₀ F₁,
      ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p F₀ F₁ p ξ‖ := by
  lift p to ℝ≥0 using hpt
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_jet (V := V) (p := p) (by exact_mod_cast hp)
  refine ⟨C, fun ξ ↦ ?_⟩
  have hξ := contDiff_one_of_mem_testSection ξ.2
  have hfin := (memLp_testJet F₀ F₁ p ξ).eLpNorm_ne_top
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z ↦ ?_
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
    (hC hξ.contDiffOn hξ.continuous.continuousOn (z.1, z.2) ⟨mem_univ _, z.2.property⟩)
  rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal] at h
  change ‖ξ.1 (z.1, z.2)‖ ≤ (C : ℝ) * ‖testJet F₀ F₁ p ξ‖
  rwa [testJet_apply, Lp.norm_toLp]

variable (F₀ F₁ p) in
/-- The strip Sobolev embedding into bounded continuous functions on the entire closed
strip. For `2 < p < ∞` it is the continuous representative of the value component. -/
def representativeL : W1p F₀ F₁ p →L[ℝ] (ℝ × unitInterval →ᵇ V) :=
  testSectionToBCF.extendOfNorm (toW1p F₀ F₁ p)

/-- The representative of the jet of a boundary test section is that section everywhere
on the closed strip. -/
theorem representativeL_toW1p (hp : 2 < p) (hpt : p ≠ ∞)
    (ξ : testSection F₀ F₁) (z : ℝ × unitInterval) :
    representativeL F₀ F₁ p (toW1p F₀ F₁ p ξ) z = ξ.1 (z.1, z.2) := by
  have he := LinearMap.extendOfNorm_eq (f := testSectionToBCF) (e := toW1p F₀ F₁ p)
    (denseRange_toW1p F₀ F₁ p) (exists_norm_testSectionToBCF_le hp hpt) ξ
  exact congrArg (fun f : ℝ × unitInterval →ᵇ V ↦ f z) he

omit [CompleteSpace V] in
private theorem exists_seq_toW1p (x : W1p F₀ F₁ p) :
    ∃ ξ : ℕ → testSection F₀ F₁, Tendsto (fun n ↦ toW1p F₀ F₁ p (ξ n)) atTop (𝓝 x) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_toW1p F₀ F₁ p x)
  choose ξ hξ using hy
  exact ⟨ξ, by simpa only [hξ] using hlim⟩

/-- The representative agrees almost everywhere with the value component of the completed
jet. `projIcc` merely reads the representative on the plane carrying the strip measure. -/
theorem representativeL_ae (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    (fun z ↦ (x.1 z).1) =ᵐ[stripMeasure] fun z ↦
      representativeL F₀ F₁ p x (z.1, projIcc 0 1 zero_le_one z.2) := by
  obtain ⟨ξ, hξ⟩ := exists_seq_toW1p x
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtype_val.tendsto x).comp hξ)).exists_seq_tendsto_ae
  have hT := (((representativeL F₀ F₁ p).continuous.tendsto x).comp hξ).comp
    hmono.tendsto_atTop
  have htest (n : ℕ) : (fun z ↦ ((toW1p F₀ F₁ p (ξ n)).1 z).1) =ᵐ[stripMeasure]
      fun z ↦ representativeL F₀ F₁ p (toW1p F₀ F₁ p (ξ n))
        (z.1, projIcc 0 1 zero_le_one z.2) := by
    filter_upwards [testJet_ae F₀ F₁ p (ξ n),
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hj hz
    change (testJet F₀ F₁ p (ξ n) z).1 = _
    rw [hj, representativeL_toW1p hp hpt, projIcc_of_mem zero_le_one hz.2]
    simp only [jet_apply]
  filter_upwards [hns, ae_all_iff.mpr fun n ↦ htest (ns n)] with z hz hzn
  refine tendsto_nhds_unique ((continuous_fst.tendsto _).comp hz) ?_
  exact (((continuous_eval_const (z.1, projIcc 0 1 zero_le_one z.2)).tendsto _).comp
    hT).congr fun n ↦ (hzn n).symm

/-- The continuous correction satisfies the lower closed boundary plane everywhere. -/
theorem representativeL_zero_mem (hp : 2 < p) (hpt : p ≠ ∞)
    (hF₀ : IsClosed (F₀ : Set V)) (x : W1p F₀ F₁ p) (s : ℝ) :
    representativeL F₀ F₁ p x (s, 0) ∈ F₀ := by
  refine (denseRange_toW1p F₀ F₁ p).induction_on x
    (hF₀.preimage ((BoundedContinuousFunction.evalCLM ℝ (s, 0)).continuous.comp
      (representativeL F₀ F₁ p).continuous)) ?_
  intro ξ
  rw [representativeL_toW1p hp hpt]
  exact (mem_testSection_iff.mp ξ.2).2.1 s

/-- The continuous correction satisfies the upper closed boundary plane everywhere. -/
theorem representativeL_one_mem (hp : 2 < p) (hpt : p ≠ ∞)
    (hF₁ : IsClosed (F₁ : Set V)) (x : W1p F₀ F₁ p) (s : ℝ) :
    representativeL F₀ F₁ p x (s, 1) ∈ F₁ := by
  refine (denseRange_toW1p F₀ F₁ p).induction_on x
    (hF₁.preimage ((BoundedContinuousFunction.evalCLM ℝ (s, 1)).continuous.comp
      (representativeL F₀ F₁ p).continuous)) ?_
  intro ξ
  rw [representativeL_toW1p hp hpt]
  exact (mem_testSection_iff.mp ξ.2).2.2.1 s

/-- Every completed strip correction tends to zero along both ends, uniformly in time.
This supplies end preservation for a correction in a boundary chart. -/
theorem tendsto_representativeL_ends (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    Tendsto (representativeL F₀ F₁ p x) (comap Prod.fst (cocompact ℝ)) (𝓝 0) := by
  obtain ⟨ξ, hξ⟩ := exists_seq_toW1p x
  have ht (n : ℕ) : Tendsto (representativeL F₀ F₁ p (toW1p F₀ F₁ p (ξ n)))
      (comap Prod.fst (cocompact ℝ)) (𝓝 0) := by
    obtain ⟨-, -, -, R, hR⟩ := mem_testSection_iff.mp (ξ n).2
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ z : ℝ × unitInterval in comap Prod.fst (cocompact ℝ), R < |z.1| :=
      tendsto_comap.eventually ((tendsto_norm_cocompact_atTop.eventually_gt_atTop R).mono
        fun s hs ↦ by rwa [Real.norm_eq_abs] at hs)
    filter_upwards [hev] with z hz
    rw [representativeL_toW1p hp hpt, hR _ _ hz.le]
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (((representativeL F₀ F₁ p).continuous.tendsto x).comp hξ)
  exact hu.tendsto_of_eventually_tendsto (L := fun _ ↦ (0 : V))
    (Eventually.of_forall ht) tendsto_const_nhds

end JainFirst.StripGluing.Sobolev
