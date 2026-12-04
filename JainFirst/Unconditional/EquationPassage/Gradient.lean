module

public import JainFirst.Unconditional.EquationPassage.Interfaces
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.StripCompactnessRescaling

/-!
# Uniform first-derivative bounds on a window without concentration

The input is the first conclusion of the small-energy estimate (`small-energy`,
`ordinaryStageFamily_exists_smallEnergy_strip`): on a real disc of radius `r ≤ 1/4` whose energy plus
`r²` is below `δ₀`, the ambient first derivative at the centre is bounded by `C (r² + E) / r²`. If the
strips have energy below `δ₀ / 2` on a complex disc around every point of `complexStrip \ Z`, then the
ambient first derivatives of their complex maps are bounded on every compact subset of the window,
uniformly in the index.

The real disc of the estimate (sup metric on `ℝ × ℝ`) of radius `ρ` lies in the complex disc of radius
`2ρ`, and its energy is the complex energy of its preimage.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Em Hm M W : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

variable (A L₀ L₁) in
/-- The first conclusion of the small-energy estimate for the strip datum `A`, its two branes and
the ambient map `e`, with threshold `δ₀` and constant `C`. -/
def SmallEnergyGradient (e : M → W) (δ₀ C : ℝ) : Prop :=
  ∀ (x y : HamiltonianChord A L₀ L₁) (u : Strip A x y) ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄,
    z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
    r ^ 2 + ∫ q in ball z r ∩ Floer.closedStrip, stripDensity A u.map q < δ₀ →
    r ^ 2 * ‖fderivWithin ℝ (e ∘ stripMap u.map) Floer.closedStrip z‖ ^ 2 ≤
      C * (r ^ 2 + ∫ q in ball z r ∩ Floer.closedStrip, stripDensity A u.map q)

/-- A sequence bounded for large indices and bounded for each index is bounded uniformly. -/
theorem exists_bound_forall_of_eventually {α : Type*} {P : ℕ → α → ℝ} {K : Set α}
    (hev : ∃ B, ∀ᶠ n in atTop, ∀ z ∈ K, P n z ≤ B)
    (hall : ∀ n, ∃ B, ∀ z ∈ K, P n z ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ K, P n z ≤ B := by
  obtain ⟨B, hB⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  choose b hb using hall
  refine ⟨max B (∑ i ∈ Finset.range N, |b i|), fun n z hz ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn z hz).trans (le_max_left _ _)
  · have hsum : |b n| ≤ ∑ i ∈ Finset.range N, |b i| :=
      Finset.single_le_sum (f := fun i ↦ |b i|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (not_le.1 hn))
    exact (hb n z hz).trans ((le_abs_self _).trans (hsum.trans (le_max_right _ _)))

theorem norm_equivRealProdCLM_le :
    ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
    Complex.equivRealProd_apply_le' z

/-- The complex derivative within the strip is the real derivative within the real strip, composed
with the coordinate identification. -/
theorem fderivWithin_comp_complexMap (e : M → W) (u : Strip A x y) {z : ℂ} (hz : z ∈ complexStrip) :
    fderivWithin ℝ (e ∘ u.complexMap) complexStrip z =
      (fderivWithin ℝ (e ∘ stripMap u.map) Floer.closedStrip (Complex.equivRealProdCLM z)).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hpre : Complex.equivRealProdCLM ⁻¹' Floer.closedStrip = complexStrip := rfl
  have h := Complex.equivRealProdCLM.comp_right_fderivWithin (f := e ∘ stripMap u.map)
    (s := Floer.closedStrip) (x := z)
    (by rw [hpre]; exact JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip z hz)
  rw [hpre] at h
  exact h

theorem norm_fderivWithin_comp_complexMap_le (e : M → W) (u : Strip A x y) {z : ℂ}
    (hz : z ∈ complexStrip) :
    ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ≤
      ‖fderivWithin ℝ (e ∘ stripMap u.map) Floer.closedStrip (Complex.equivRealProdCLM z)‖ := by
  rw [fderivWithin_comp_complexMap e u hz]
  calc _ ≤ _ * ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left norm_equivRealProdCLM_le (norm_nonneg _)
    _ = _ := mul_one _

/-- A real disc of radius `ρ` lies in the complex disc of radius `2ρ`. -/
theorem equivRealProdCLM_symm_mem_ball {z : ℂ} {ρ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ ball (Complex.equivRealProdCLM z) ρ) :
    Complex.equivRealProdCLM.symm q ∈ ball z (2 * ρ) := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have h1 : |q.1 - z.re| < ρ := by
    have := hq.1
    rwa [Real.dist_eq, Complex.equivRealProdCLM_apply] at this
  have h2 : |q.2 - z.im| < ρ := by
    have := hq.2
    rwa [Real.dist_eq, Complex.equivRealProdCLM_apply] at this
  rw [mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im]
  linarith

/-- The energy of a real disc in the closed strip is the complex energy of its preimage, hence at most
the complex energy of any complex disc containing that preimage. -/
theorem real_energy_le_complex_energy (u : Strip A x y) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hTS : T ⊆ Floer.closedStrip) {U : Set ℂ}
    (hTU : Complex.equivRealProdCLM ⁻¹' T ⊆ U) :
    ∫ q in T, stripDensity A u.map q ≤ ∫ ζ in U, u.complexDensity ζ := by
  let L := Complex.equivRealProdCLM
  have hmp : MeasurePreserving L := Complex.volume_preserving_equiv_real_prod
  have h1 : ∫ q in T, stripDensity A u.map q = ∫ q in T, u.complexDensity (L.symm q) := by
    refine setIntegral_congr_ae hT ?_
    filter_upwards [JainFirst.Unconditional.Extraction.SmallEnergy.closedStrip_ae_le_openStrip hTS]
      with q hq hqT
    have hqo : q ∈ Floer.openStrip := hq hqT
    have hpre : L.symm q ∈ L ⁻¹' Floer.openStrip := by
      change L (L.symm q) ∈ Floer.openStrip
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hqo
    rw [Strip.complexDensity, indicator_of_mem hpre]
    change stripDensity A u.map q = stripDensity A u.map (L (L.symm q))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have h2 : ∫ q in T, u.complexDensity (L.symm q) = ∫ ζ in L ⁻¹' T, u.complexDensity ζ := by
    rw [← hmp.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun (hT.preimage L.continuous.measurable) fun ζ _ ↦ ?_
    change u.complexDensity ζ = u.complexDensity (L.symm (L ζ))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [h1, h2]
  exact setIntegral_mono_set u.integrable_complexDensity.integrableOn
    (Eventually.of_forall fun ζ ↦ u.complexDensity_nonneg ζ)
    (Eventually.of_forall fun ζ hζ ↦ hTU hζ)

/-- **Local bound.** Energy below `δ₀ / 2` on a complex disc of radius `r` eventually bounds the
complex first derivatives on the concentric disc of radius `r / 2`. -/
theorem eventually_gradient_bound_near {e : M → W} {δ₀ C : ℝ}
    (hsmall : SmallEnergyGradient A L₀ L₁ e δ₀ C) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (w : ℕ → Strip A x y) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hE : ∀ᶠ n in atTop, ∫ ζ in ball z₀ r ∩ complexStrip, (w n).complexDensity ζ < δ₀ / 2) :
    ∃ B, ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball z₀ (r / 2),
      ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖ ≤ B := by
  set ρ := min (r / 4) (min (1 / 4) (δ₀ / 4)) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρsq : ρ ^ 2 < δ₀ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ₀ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  refine ⟨C * δ₀ / ρ ^ 2 + 1, ?_⟩
  filter_upwards [hE] with n hn z hz
  set p := Complex.equivRealProdCLM z
  have hp : p ∈ Floer.closedStrip := hz.1
  set E := ∫ q in ball p ρ ∩ Floer.closedStrip, stripDensity A (w n).map q
  have hEle : E ≤ ∫ ζ in ball z₀ r ∩ complexStrip, (w n).complexDensity ζ := by
    refine real_energy_le_complex_energy (w n)
      (measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet)
      inter_subset_right ?_
    intro ζ hζ
    refine ⟨?_, hζ.2⟩
    have hq : Complex.equivRealProdCLM ζ ∈ ball p ρ := hζ.1
    have h1 := equivRealProdCLM_symm_mem_ball hq
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [mem_ball] at h1 ⊢
    have h2 : dist z z₀ < r / 2 := hz.2
    calc dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle _ _ _
      _ < 2 * ρ + r / 2 := add_lt_add h1 h2
      _ ≤ r := by linarith
  have hm : ρ ^ 2 + E < δ₀ := by linarith
  have h := hsmall x y (w n) hp hρ hρ4 hm
  set D := ‖fderivWithin ℝ (e ∘ stripMap (w n).map) Floer.closedStrip p‖
  have hCm : C * (ρ ^ 2 + E) ≤ C * δ₀ := mul_le_mul_of_nonneg_left hm.le hC
  have hD2 : D ^ 2 ≤ C * δ₀ / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hD : D ≤ D ^ 2 + 1 := by nlinarith [sq_nonneg (D - 1 / 2)]
  exact (norm_fderivWithin_comp_complexMap_le e (w n) hz.1).trans (hD.trans (by linarith))

/-- **Compact bounds.** If the strips have energy below `δ₀ / 2` near every point of the window
`complexStrip \ Z`, then on every compact subset of the window the ambient complex first derivatives
are bounded uniformly in the index. -/
theorem compact_gradient_bound {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {δ₀ C : ℝ}
    (hsmall : SmallEnergyGradient A L₀ L₁ e δ₀ C) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀)
    (w : ℕ → Strip A x y) (Z : Finset ℂ) (hw : WindowEnergySmall (δ₀ / 2) w Z) :
    ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖ ≤ B := by
  intro K hK hKS
  refine exists_bound_forall_of_eventually ?_ fun n ↦ ?_
  · choose! r hr hE using hw
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ ball (z : ℂ) (r z / 2))
      (fun _ ↦ isOpen_ball)
      (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr z (hKS hz)))⟩)
    have hloc : ∀ i : K, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball (i : ℂ) (r i / 2),
        ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖ ≤ B := fun i ↦
      eventually_gradient_bound_near hsmall hC hδ₀ w (hr i (hKS i.2)) (hE i (hKS i.2))
    choose b hb using hloc
    refine ⟨∑ i ∈ t, |b i|, ?_⟩
    filter_upwards [(Filter.eventually_all_finset t).2 fun i _ ↦ hb i] with n hn z hz
    obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht hz)
    have hsum : |b i| ≤ ∑ j ∈ t, |b j| :=
      Finset.single_le_sum (f := fun j ↦ |b j|) (fun j _ ↦ abs_nonneg _) hit
    exact (hn i hit z ⟨(hKS hz).1, hzi⟩).trans ((le_abs_self _).trans hsum)
  · have hf : ContDiffOn ℝ ∞ (e ∘ (w n).complexMap) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (w n).complexMap_smooth)
    have hc : ContinuousOn (fun z ↦ ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖)
        complexStrip :=
      (hf.continuousOn_fderivWithin JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip
        (by simp)).norm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hc.mono fun z hz ↦ (hKS hz).1)
    exact ⟨B, fun z hz ↦ (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hB z hz)⟩

end JainFirst.Unconditional.EquationPassage
