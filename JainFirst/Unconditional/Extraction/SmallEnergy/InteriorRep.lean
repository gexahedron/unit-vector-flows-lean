module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFamily
public import JainFirst.Unconditional.Extraction.SmallEnergy.FamilyCalculus
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small energy, interior: the chart estimate with chart representatives

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (i) with §8.1 and Remark 4.3.2, in a
chart of the target, for data given through *representatives*: maps `Ĵ p`, `Xs p`, `Xt p` that are
`C²` on an open `W ⊇ D × K`, converge in `C²` at the points of `D × K`, and agree with the chart
expressions of the data on `D × K` (`exists_uniform_sq_mul_floerEnergyDensity_le_rep`). This is
`exists_uniform_sq_mul_floerEnergyDensity_le` with the chart expressions replaced by
representatives; it is what the interior case of the boundary estimate needs when the data are
only given over the closed half-plane (`D ⊆ H`), where the chart expressions need not be `C²`
across the edge but their representatives are.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The one-form `a ds + b dt` on `ℝ × ℝ` with values in `F`. -/
def realOneForm (a : F × F) : ℝ × ℝ →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a.1 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a.2

theorem contDiff_realOneForm : ContDiff ℝ ⊤ (realOneForm (F := F)) :=
  (contDiff_const.smulRight contDiff_fst).add (contDiff_const.smulRight contDiff_snd)

@[simp] theorem realOneForm_stdComplexLineReal (a : F × F) :
    realOneForm a stdComplexLineReal = a.1 := by
  simp [realOneForm, stdComplexLineReal_eq]

@[simp] theorem realOneForm_stdComplexLineImag (a : F × F) :
    realOneForm a stdComplexLineImag = a.2 := by
  simp [realOneForm, stdComplexLineImag_eq]

/-- The one-forms of two convergent families of vector fields converge. -/
theorem tendstoContDiffAt_realOneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {Xs Xt : OnePoint ℕ → E → F} {W : Set E} (hW : IsOpen W)
    (hXs : ∀ p, ContDiffOn ℝ n (Xs p) W) (hXt : ∀ p, ContDiffOn ℝ n (Xt p) W) {q : E}
    (hq : q ∈ W) (hcs : TendstoContDiffAt ℝ n (fun m : ℕ ↦ Xs m) (Xs ∞) atTop q)
    (hct : TendstoContDiffAt ℝ n (fun m : ℕ ↦ Xt m) (Xt ∞) atTop q) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ fun y ↦ realOneForm (Xs m y, Xt m y))
      (fun y ↦ realOneForm (Xs ∞ y, Xt ∞ y)) atTop q := by
  have hev (X : OnePoint ℕ → E → F) (hX : ∀ p, ContDiffOn ℝ n (X p) W) :
      ∀ᶠ y : ℕ × E in atTop ×ˢ 𝓝 q, ContDiffAt ℝ n (X y.1) y.2 := by
    filter_upwards [tendsto_snd (hW.mem_nhds hq)] with y hy
    exact (hX y.1).contDiffAt (hW.mem_nhds hy)
  have hpair := hcs.prodMk hct (hev Xs hXs) (hev Xt hXt) ((hXs ∞).contDiffAt (hW.mem_nhds hq))
    ((hXt ∞).contDiffAt (hW.mem_nhds hq))
  have hΨ : ContDiff ℝ n (realOneForm (F := F)) := contDiff_realOneForm.of_le le_top
  exact TendstoContDiffAt.comp (g := fun _ : ℕ ↦ realOneForm) hΨ.contDiffAt.tendstoContDiffAt_const
    hpair (Eventually.of_forall fun _ ↦ hΨ.contDiffAt)
    ((hev Xs hXs).and (hev Xt hXt) |>.mono fun y hy ↦ hy.1.prodMk hy.2) hΨ.contDiffAt
    (((hXs ∞).contDiffAt (hW.mem_nhds hq)).prodMk ((hXt ∞).contDiffAt (hW.mem_nhds hq)))

theorem contDiffOn_realOneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {Xs Xt : E → F} {W : Set E} (hXs : ContDiffOn ℝ n Xs W) (hXt : ContDiffOn ℝ n Xt W) :
    ContDiffOn ℝ n (fun y ↦ realOneForm (Xs y, Xt y)) W :=
  (contDiff_realOneForm.of_le le_top).comp_contDiffOn (hXs.prodMk hXt)

end OneForm

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The mean-value inequality in a chart with chart representatives** (McDuff–Salamon
Lemma 4.3.1 (i), §8.1, Remark 4.3.2): `exists_uniform_sq_mul_floerEnergyDensity_le` for data
given on `D × K` through representatives `Ĵ p`, `Xs p`, `Xt p`, `C²` on an open `W ⊇ D × K` and
converging there in `C²`. -/
theorem exists_uniform_sq_mul_floerEnergyDensity_le_rep
    (hω : ω.IsNondegenerate) (α : M)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ}
    {Ĵ : OnePoint ℕ → (ℝ × ℝ) × E → E →L[ℝ] E} {Xs Xt : OnePoint ℕ → (ℝ × ℝ) × E → E}
    {W : Set ((ℝ × ℝ) × E)} {D : Set (ℝ × ℝ)} {K : Set E}
    (hW : IsOpen W) (hĴ : ∀ p, ContDiffOn ℝ 2 (Ĵ p) W)
    (hXs : ∀ p, ContDiffOn ℝ 2 (Xs p) W) (hXt : ∀ p, ContDiffOn ℝ 2 (Xt p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hDKW : D ×ˢ K ⊆ W)
    (hĴc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Ĵ m) (Ĵ ∞) atTop q)
    (hXsc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Xs m) (Xs ∞) atTop q)
    (hXtc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Xt m) (Xt ∞) atTop q)
    (hagree : ∀ p, ∀ q ∈ D ×ˢ K, Ĵ p q = Floer.almostComplexInChartAt I α (J p) q ∧
      Xs p q = ω.hamiltonianVectorFieldInChartAt α (Ks p) q ∧
      Xt p q = ω.hamiltonianVectorFieldInChartAt α (Kt p) q)
    (hJt : ∀ p, ∀ z ∈ D, ∀ y ∈ K, (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames
      (J p z ((extChartAt I α).symm y))) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 ≤ r →
      ball z₀ r ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
        (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      MapsTo u (ball z₀ r) ((extChartAt I α).source ∩ extChartAt I α ⁻¹' K) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * ‖fderiv ℝ (extChartAt I α ∘ u) z₀ stdComplexLineReal‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  set e := extChartAt I α
  have hcJ (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ K) : ContDiffAt ℝ 2 (Ĵ p) q :=
    (hĴ p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcX (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ K) : ContDiffAt ℝ 2 (Xs p) q :=
    (hXs p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hJcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ K)) :=
    (continuousOn_onePoint_apply hcJ hĴc).congr fun q hq ↦ ((hagree q.1 q.2 hq.2).1).symm
  have hXcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ K)) :=
    (continuousOn_onePoint_apply hcX hXsc).congr fun q hq ↦ ((hagree q.1 q.2 hq.2).2.1).symm
  obtain ⟨A, hA0, B, hB0, hpt⟩ := exists_uniform_norm_fderiv_extChartAt_comp_sq_le hω α hD hK hKα
    hJcont hXcont hJt
  obtain ⟨A', hA'0, B', hB'0, hrev⟩ :=
    exists_uniform_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq α hD hK hKα hJcont hXcont
  obtain ⟨δ, hδ, C, hC0, hmean⟩ := exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt
    (J := Ĵ) (X := fun p y ↦ realOneForm (Xs p y, Xt p y)) hW hĴ
    (fun p ↦ contDiffOn_realOneForm (hXs p) (hXt p)) hD hK hDKW hĴc
    (fun q hq ↦ tendstoContDiffAt_realOneForm hW hXs hXt (hDKW hq) (hXsc q hq) (hXtc q hq))
    (fun p z hz y hy v ↦ by
      rw [(hagree p (z, y) ⟨hz, hy⟩).1]
      exact TauCeti.Floer.almostComplexInChartAt_apply_apply (hKα hy) z v)
  set κ := 1 + 4 * (A + B + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨δ / κ, div_pos hδ hκ0, A' * C * κ + B' + C * κ, by positivity,
    fun p u z₀ r hr hrD hu hu' hfl huK hint hE ↦ ?_⟩
  set f := ω.floerEnergyDensity (Ks p) (Kt p) u
  set g : ℝ × ℝ → ℝ := fun y ↦ ‖fderiv ℝ (e ∘ u) y stdComplexLineReal‖ ^ 2
  have hus {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : u y ∈ e.source := (huK hy).1
  have hdiff {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u y :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (isOpen_ball.mem_nhds hy)
  obtain ⟨hcd, hcfl⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub isOpen_ball
    hu (fun _ hy ↦ hus hy) hfl
  have hcfl' : ∀ y ∈ ball z₀ r, fderiv ℝ (e ∘ u) y stdComplexLineImag -
      realOneForm (Xs p (y, (e ∘ u) y), Xt p (y, (e ∘ u) y)) stdComplexLineImag =
        Ĵ p (y, (e ∘ u) y) (fderiv ℝ (e ∘ u) y stdComplexLineReal -
          realOneForm (Xs p (y, (e ∘ u) y), Xt p (y, (e ∘ u) y)) stdComplexLineReal) := by
    intro y hy
    obtain ⟨hJa, hXsa, hXta⟩ := hagree p (y, (e ∘ u) y) ⟨hrD hy, (huK hy).2⟩
    rw [realOneForm_stdComplexLineReal, realOneForm_stdComplexLineImag, hJa, hXsa, hXta]
    simpa only [SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineReal,
      SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineImag] using hcfl y hy
  have hf0 : ∀ y ∈ ball z₀ r, 0 ≤ f y := fun y hy ↦
    hω.floerEnergyDensity_nonneg_of_tames_inChartAt (hJt p) (hrD hy) (hus hy) (huK hy).2
      (hfl y hy)
  have hgf : ∀ y ∈ ball z₀ r, g y ≤ A * f y + B := fun y hy ↦
    hpt (hrD hy) (hus hy) (huK hy).2 (hdiff hy) (hfl y hy)
  have hIf0 : 0 ≤ ∫ y in ball z₀ r, f y := setIntegral_nonneg measurableSet_ball hf0
  have hIg := setIntegral_le_mul_measureReal_add_setIntegral_of_le measurableSet_ball
    measure_ball_lt_top.ne hA0 hB0 ((hu'.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z₀ r) |>.mono_set ball_subset_closedBall) hint hf0 hgf
  rw [Real.volume_real_ball_prod z₀ hr] at hIg
  have hIgκ : r ^ 2 + ∫ y in ball z₀ r, g y ≤ κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
    rw [hκ]
    linear_combination hIg + 4 * hIf0 + 3 * mul_nonneg hA0 hIf0 + 3 * mul_nonneg hB0 hIf0
  have hmv := hmean (p := p) hr hrD hcd hu' hcfl' (fun y hy ↦ (huK hy).2) (hIgκ.trans_lt <| by
      calc κ * (r ^ 2 + ∫ y in ball z₀ r, f y) < κ * (δ / κ) := by gcongr
        _ = δ := mul_div_cancel₀ _ hκ0.ne')
  have hmv' : r ^ 2 * g z₀ ≤ C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
    calc r ^ 2 * g z₀ ≤ C * (r ^ 2 + ∫ y in ball z₀ r, g y) := hmv
      _ ≤ C * (κ * (r ^ 2 + ∫ y in ball z₀ r, f y)) := by gcongr
      _ = C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by ring
  have hI : 0 ≤ r ^ 2 + ∫ y in ball z₀ r, f y := by positivity
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr0
  have hfz : f z₀ ≤ A' * g z₀ + B' :=
    hrev (hrD hz₀) (hus hz₀) (huK hz₀).2 (hdiff hz₀) (hfl z₀ hz₀)
  constructor
  · calc r ^ 2 * f z₀ ≤ A' * (r ^ 2 * g z₀) + B' * r ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hfz (sq_nonneg r)]
      _ ≤ A' * (C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y)) + B' * (r ^ 2 + ∫ y in ball z₀ r, f y) :=
          add_le_add (mul_le_mul_of_nonneg_left hmv' hA'0)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hIf0) hB'0)
      _ ≤ (A' * C * κ + B' + C * κ) * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
          nlinarith [mul_nonneg (mul_nonneg hC0 hκ0.le) hI]
  · calc r ^ 2 * g z₀ ≤ C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := hmv'
      _ ≤ (A' * C * κ + B' + C * κ) * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA'0 hC0) hκ0.le) hI, mul_nonneg hB'0 hI]

end Chart

end JainFirst.Unconditional.Extraction.SmallEnergy
