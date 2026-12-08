module

public import JainFirst.Unconditional.ContinuationChordEnds.Compactify
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy

/-!
# Shrinking slices from a bounded first jet and a vanishing window energy (Euclidean averaging)

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

Let `f` be a `C¹` map of the closed strip into a normed space. Suppose that along a filter of slices
`s`, the first jet of `f` is bounded by a fixed `G` on the windows `[s, s + 1] × [0, 1]`, the squared
time derivative is dominated by a density `e`, and the integral of `e` over these windows tends to
zero. Then the width `sup_t ‖f (s, t) - f (s, 0)‖` of the slice `s` tends to zero.

The slice `s` is compared with all slices `s' ∈ [s, s + δ₀]` through the bounded first jet; on each of
them the width is at most the integral of `‖∂ₜ f‖` (fundamental theorem of calculus), and the average
of these integrals over `s'` is controlled by `η / 2 + (1 / 2η) ∫ ‖∂ₜ f‖²`. This replaces, for a single
map on a noncompact target, the compact-target argument `strip_sliceWidth_atTop_atBot_of_finiteEnergy`
of StripEndsbConvergence.lean, whose mean-value inequality needs a fixed structure and a compact
target.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

local notation "R2" => (ℝ × ℝ)

omit [CompleteSpace Y] in
/-- Mean value inequality along a horizontal segment of a window of the closed strip. -/
theorem norm_sub_le_of_window_bound {f : R2 → Y} (hf : ContDiffOn ℝ 1 f closedStrip)
    {a b G : ℝ}
    (hG : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ‖fderivWithin ℝ f closedStrip z‖ ≤ G)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (y, t) - f (x, t)‖ ≤ G * |y - x| := by
  have hS : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ closedStrip := fun z hz ↦ hz.2
  have hconv : Convex ℝ (Icc a b ×ˢ Icc (0 : ℝ) 1) := (convex_Icc a b).prod (convex_Icc 0 1)
  have hderiv : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1,
      HasFDerivWithinAt f (fderivWithin ℝ f closedStrip z) (Icc a b ×ˢ Icc (0 : ℝ) 1) z :=
    fun z hz ↦ ((hf.differentiableOn one_ne_zero z (hS hz)).hasFDerivWithinAt).mono hS
  have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hG
    (show (x, t) ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 from ⟨hx, ht⟩)
    (show (y, t) ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 from ⟨hy, ht⟩)
  have hn : ‖((y, t) : R2) - (x, t)‖ = |y - x| := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_left (abs_nonneg _)]
  rwa [hn] at h

omit [CompleteSpace Y] in
/-- The time derivative of a `C¹` closed-strip map is continuous on the closed strip. -/
theorem continuousOn_timeDerivative {f : R2 → Y} (hf : ContDiffOn ℝ 1 f closedStrip) :
    ContinuousOn (fun z ↦ fderivWithin ℝ f closedStrip z (0, 1)) closedStrip :=
  (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).clm_apply continuousOn_const

/-- The width of one slice is at most the integral of the time derivative along it. -/
theorem norm_slice_sub_le_integral {f : R2 → Y} (hf : ContDiffOn ℝ 1 f closedStrip) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (s, t) - f (s, 0)‖ ≤
      ∫ τ in Icc (0 : ℝ) 1, ‖fderivWithin ℝ f closedStrip (s, τ) (0, 1)‖ := by
  let g : ℝ → Y := fun τ ↦ f (s, τ)
  let g' : ℝ → Y := fun τ ↦ fderivWithin ℝ f closedStrip (s, τ) (0, 1)
  have hpath : Continuous (fun τ : ℝ ↦ ((s, τ) : R2)) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun τ : ℝ ↦ ((s, τ) : R2)) (Icc (0 : ℝ) 1) closedStrip :=
    fun τ hτ ↦ hτ
  have hg'c : ContinuousOn g' (Icc 0 1) :=
    (continuousOn_timeDerivative hf).comp hpath.continuousOn hmaps
  have hgc : ContinuousOn g (Icc 0 1) := hf.continuousOn.comp hpath.continuousOn hmaps
  have hderiv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    have hτ' : ((s, τ) : R2) ∈ openStrip := ⟨hτ.1, hτ.2.trans_le ht.2⟩
    have hn : closedStrip ∈ 𝓝 ((s, τ) : R2) :=
      Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hτ')
        (fun _ h ↦ Ioo_subset_Icc_self h)
    have hd := (hf.differentiableOn one_ne_zero (s, τ) (Ioo_subset_Icc_self hτ')).differentiableAt hn
    have hfd : HasFDerivAt f (fderivWithin ℝ f closedStrip (s, τ)) (s, τ) := by
      rw [fderivWithin_of_mem_nhds hn]
      exact hd.hasFDerivAt
    have hp : HasDerivAt (fun r : ℝ ↦ ((s, r) : R2)) (0, 1) τ :=
      (hasDerivAt_const τ s).prodMk (hasDerivAt_id τ)
    exact hfd.comp_hasDerivAt τ hp
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have hint : IntervalIntegrable g' volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (hg'c.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hgc.mono hsub) hderiv hint
  calc ‖f (s, t) - f (s, 0)‖ = ‖∫ τ in (0 : ℝ)..t, g' τ‖ := by rw [hftc]
    _ ≤ ∫ τ in (0 : ℝ)..t, ‖g' τ‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ τ in (0 : ℝ)..1, ‖g' τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hg'c.norm)
    _ = ∫ τ in Icc (0 : ℝ) 1, ‖g' τ‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private theorem volume_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (volume (Icc a b ×ˢ Icc c d)).toReal = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- **Euclidean averaging.** A bounded first jet on unit windows and a vanishing window energy that
dominates the squared time derivative make the slices shrink. -/
theorem eventually_slice_sub_small {f : R2 → Y} (hf : ContDiffOn ℝ 1 f closedStrip)
    {l : Filter ℝ} {G Cd : ℝ} (hCd : 0 < Cd) {e : R2 → ℝ}
    (hG : ∀ᶠ s in l, ∀ z ∈ Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ‖fderivWithin ℝ f closedStrip z‖ ≤ G)
    (hdom : ∀ᶠ s in l, ∀ z ∈ Icc s (s + 1) ×ˢ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ f closedStrip z (0, 1)‖ ^ 2 ≤ Cd * e z)
    (heInt : ∀ᶠ s in l, IntegrableOn e (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1))
    (hE : Tendsto (fun s ↦ ∫ z in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, e z) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t) - f (s, 0)‖ < ε := by
  intro ε hε
  set Gp : ℝ := max G 0 with hGp
  have hGp0 : 0 ≤ Gp := le_max_right _ _
  set δ₀ : ℝ := min 1 (ε / (4 * (Gp + 1))) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min one_pos (by positivity)
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀ε : δ₀ * (4 * (Gp + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set η : ℝ := ε / 4 with hη
  have hηpos : 0 < η := by positivity
  have hthr : 0 < ε ^ 2 * δ₀ / (8 * Cd) := by positivity
  filter_upwards [hG, hdom, heInt, hE.eventually (gt_mem_nhds hthr)] with s hGs hdoms hints hEs
  intro t ht
  set Q : Set R2 := Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1 with hQ
  set A : Set ℝ := Icc s (s + δ₀) with hA
  set R : Set R2 := A ×ˢ Icc (0 : ℝ) 1 with hR
  set E : ℝ := ∫ z in Q, e z with hEdef
  set X : ℝ := ‖f (s, t) - f (s, 0)‖ with hX
  let k : R2 → ℝ := fun z ↦ ‖fderivWithin ℝ f closedStrip z (0, 1)‖
  have hRQ : R ⊆ Q := prod_mono (Icc_subset_Icc le_rfl (by linarith)) le_rfl
  have hRS : R ⊆ closedStrip := fun z hz ↦ hz.2
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hkc : ContinuousOn k closedStrip := (continuousOn_timeDerivative hf).norm
  have hkR : IntegrableOn k R := (hkc.mono hRS).integrableOn_compact hRc
  have hk2R : IntegrableOn (fun z ↦ k z ^ 2) R := ((hkc.pow 2).mono hRS).integrableOn_compact hRc
  have hGs' : ∀ z ∈ Q, ‖fderivWithin ℝ f closedStrip z‖ ≤ Gp :=
    fun z hz ↦ (hGs z hz).trans (le_max_left _ _)
  -- Claim 1: comparison with every slice of `[s, s + δ₀]`
  have hclaim1 : ∀ s' ∈ A, X ≤ 2 * Gp * δ₀ + ∫ τ in Icc (0 : ℝ) 1, k (s', τ) := by
    intro s' hs'
    have hsQ : s ∈ Icc s (s + 1) := ⟨le_rfl, by linarith⟩
    have hs'Q : s' ∈ Icc s (s + 1) := ⟨hs'.1, by linarith [hs'.2]⟩
    have habs : |s' - s| ≤ δ₀ := by
      rw [abs_of_nonneg (by linarith [hs'.1])]; linarith [hs'.2]
    have h1 := norm_sub_le_of_window_bound hf hGs' hsQ hs'Q ht
    have h2 := norm_sub_le_of_window_bound hf hGs' hsQ hs'Q (t := 0) ⟨le_rfl, zero_le_one⟩
    have h3 := norm_slice_sub_le_integral hf s' ht
    have hsplit : f (s, t) - f (s, 0) =
        -(f (s', t) - f (s, t)) + (f (s', t) - f (s', 0)) + (f (s', 0) - f (s, 0)) := by abel
    calc X = ‖-(f (s', t) - f (s, t)) + (f (s', t) - f (s', 0)) + (f (s', 0) - f (s, 0))‖ := by
          rw [hX, hsplit]
      _ ≤ ‖f (s', t) - f (s, t)‖ + ‖f (s', t) - f (s', 0)‖ + ‖f (s', 0) - f (s, 0)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ Gp * δ₀ + (∫ τ in Icc (0 : ℝ) 1, k (s', τ)) + Gp * δ₀ := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left habs hGp0)
          · exact h2.trans (mul_le_mul_of_nonneg_left habs hGp0)
      _ = 2 * Gp * δ₀ + ∫ τ in Icc (0 : ℝ) 1, k (s', τ) := by ring
  -- Fubini on the rectangle
  have hkProd : Integrable k ((volume.restrict A).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hkR
  have hhA : IntegrableOn (fun s' ↦ ∫ τ in Icc (0 : ℝ) 1, k (s', τ)) A :=
    hkProd.integral_prod_left
  have hfub : (∫ z in R, k z) = ∫ s' in A, ∫ τ in Icc (0 : ℝ) 1, k (s', τ) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod k (by rw [← Measure.volume_eq_prod]; exact hkR)
  -- Claim 2: averaging over `[s, s + δ₀]`
  have hvolA : (volume A).toReal = δ₀ := by
    rw [hA, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hAfin : volume A ≠ ⊤ := by simp [hA, Real.volume_Icc]
  have hclaim2 : δ₀ * X ≤ δ₀ * (2 * Gp * δ₀) + ∫ z in R, k z := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 2 * Gp * δ₀) A := integrableOn_const hAfin
    have hint : (∫ _ in A, X) ≤ ∫ s' in A, (2 * Gp * δ₀ + ∫ τ in Icc (0 : ℝ) 1, k (s', τ)) :=
      setIntegral_mono_on (integrableOn_const hAfin) (hc.add hhA) measurableSet_Icc hclaim1
    rw [setIntegral_const, integral_add hc hhA, setIntegral_const, Measure.real, hvolA,
      smul_eq_mul, smul_eq_mul] at hint
    rw [hfub]
    linarith
  -- Claim 3: AM-GM and domination
  have hamgm : ∀ z, k z ≤ η / 2 + k z ^ 2 / (2 * η) := by
    intro z
    have h := two_mul_le_add_sq (k z) η
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [h]
  have hae : ∀ᵐ z ∂(volume.restrict R), k z ^ 2 ≤ Cd * e z := by
    rw [ae_restrict_iff' hRm]
    filter_upwards [closedStrip_ae_le_openStrip hRS] with z hz hzR
    exact hdoms z ⟨hRQ hzR |>.1, hz hzR⟩
  have heR : IntegrableOn e R := hints.mono_set hRQ
  have hk2le : (∫ z in R, k z ^ 2) ≤ Cd * ∫ z in R, e z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_ae_restrict hk2R (heR.const_mul Cd) hae
  have hepos : 0 ≤ᵐ[volume.restrict Q] e := by
    rw [EventuallyLE, ae_restrict_iff' hQm]
    filter_upwards [closedStrip_ae_le_openStrip (S := Q) (fun z hz ↦ hz.2)] with z hz hzQ
    have h := hdoms z ⟨hzQ.1, hz hzQ⟩
    have h0 : 0 ≤ k z ^ 2 := sq_nonneg _
    change (0 : ℝ) ≤ e z
    exact (mul_nonneg_iff_of_pos_left hCd).1 (h0.trans h)
  have heRQ : (∫ z in R, e z) ≤ E := setIntegral_mono_set hints hepos (Eventually.of_forall hRQ)
  have hvolR : (volume R).toReal = δ₀ := by
    rw [hR, hA, volume_rect _ _ _ _ (by linarith) zero_le_one]
    ring
  have hRfin : volume R ≠ ⊤ := hRc.measure_lt_top.ne
  have hkint : (∫ z in R, k z) ≤ δ₀ * (η / 2) + (Cd * E) / (2 * η) := by
    have hc : IntegrableOn (fun _ : R2 ↦ η / 2) R := integrableOn_const hRfin
    have h1 : (∫ z in R, k z) ≤ ∫ z in R, (η / 2 + k z ^ 2 / (2 * η)) :=
      setIntegral_mono_on hkR (hc.add (hk2R.div_const _)) hRm (fun z _ ↦ hamgm z)
    rw [integral_add hc (hk2R.div_const _), setIntegral_const, Measure.real, hvolR, smul_eq_mul,
      integral_div] at h1
    have h2 : (∫ z in R, k z ^ 2) / (2 * η) ≤ (Cd * E) / (2 * η) :=
      div_le_div_of_nonneg_right (hk2le.trans (mul_le_mul_of_nonneg_left heRQ hCd.le))
        (by positivity)
    linarith
  -- Conclusion
  have hfinal : δ₀ * X < δ₀ * ε := by
    have hE' : Cd * E < ε ^ 2 * δ₀ / 8 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * Cd)).1 hEs
      nlinarith
    have hterm : (Cd * E) / (2 * η) < δ₀ * (ε / 4) := by
      rw [div_lt_iff₀ (by positivity), hη]
      nlinarith
    have hG : δ₀ * (2 * Gp * δ₀) ≤ δ₀ * (ε / 2) := by
      apply mul_le_mul_of_nonneg_left _ hδ₀pos.le
      nlinarith
    have hηe : δ₀ * (η / 2) = δ₀ * (ε / 8) := by rw [hη]; ring
    nlinarith
  exact lt_of_mul_lt_mul_left hfinal hδ₀pos.le

end JainFirst.Unconditional.ContinuationChordEnds
