module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TotalLevelEnergy
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy

/-! The disjoint window and Fatou estimates for a sequence in varying equations.
The moving centres are on a common subsequence. Only pointwise convergence off
finite sets enters, so no mass conservation is assumed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingEndInverse

open JainFirst.Floer JainFirst.Unconditional.Extraction.SmallEnergy
open JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
  {input output : ℕ → C(ChordInterval, M)}

/-- The sum of native energies on finitely many separated footprints is
eventually at most the exact total energy of the original strip. Boundary
points are harmless and need not be discarded. -/
theorem sum_moving_windows
    {ι : Type*} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ) (W : ι → Set R2) (R : ι → ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (hWS : ∀ i, W i ⊆ closedStrip)
    (hR : ∀ i q, q ∈ W i → |q.1| ≤ R i)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) :
    ∀ᶠ n in atTop,
      (∑ i, ∫ q in shiftedContinuationWindow (c i n) (W i),
        continuationDensity (D n) (u n).map q) ≤ (u n).energy := by
  classical
  filter_upwards [shiftedContinuationWindows_eventually_pairwise_disjoint c W R hR hsep]
    with n hn
  let S (i : ι) := shiftedContinuationWindow (c i n) (W i)
  have hS (i : ι) : S i ⊆ closedStrip :=
    shiftedContinuationWindow_subset_closedStrip (c i n) (hWS i)
  change (∑ i, ∫ q in S i, continuationDensity (D n) (u n).map q) ≤ _
  rw [← integral_iUnion_fintype
    (fun i ↦ shiftedContinuationWindow_measurable (c i n) (hW i)) hn
    (fun i ↦ (continuationDensity_integrable_closed (u n)).mono_set (hS i))]
  exact continuation_window_energy_le (u n) (iUnion_subset hS)

/-- Fatou on one fixed translated window, with the original continuation
density evaluated at the moving points. An eventual original energy bound
gives integrability of the limit density on that window. -/
theorem moving_window_fatou
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n)) (c : ℕ → ℝ)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c n,0))) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn e W ∧ 0 ≤ (∫ q in W, e q) ∧
    ENNReal.ofReal (∫ q in W, e q) ≤ liminf (fun n ↦ ENNReal.ofReal
      (∫ q in shiftedContinuationWindow (c n) W, continuationDensity (D n) (u n).map q)) atTop := by
  let f (n : ℕ) (q : R2) := continuationDensity (D n) (u n).map (q + (c n,0))
  have hi (n : ℕ) : IntegrableOn (f n) W :=
    ((continuationShift_measurePreserving (c n)).integrableOn_image
      (Homeomorph.addRight (c n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u n)).mono_set
        (shiftedContinuationWindow_subset_closedStrip (c n) hWS))
  have hpos (n : ℕ) : 0 ≤ᵐ[volume.restrict W] f n := by
    refine (ae_restrict_iff' hW).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
    have hh : q.2 ∈ Ioo (0 : ℝ) 1 := hq hqW
    apply (u n).density_nonneg
    change q.2 + 0 ∈ Ioo (0 : ℝ) 1
    simpa only [add_zero] using hh
  have hePos : 0 ≤ᵐ[volume.restrict W] e := by
    filter_upwards [hlim, ae_all_iff.2 hpos] with q hq hn
    exact ge_of_tendsto hq (Eventually.of_forall hn)
  have hfMass (n : ℕ) : (∫⁻ q in W, ENNReal.ofReal (f n q)) =
      ENNReal.ofReal (∫ q in shiftedContinuationWindow (c n) W,
        continuationDensity (D n) (u n).map q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hpos n)]
    exact congrArg ENNReal.ofReal (shiftedContinuationWindow_integral (u n) (c n) W)
  have hFatou : (∫⁻ q in W, ENNReal.ofReal (e q)) ≤
      liminf (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q)) atTop := by
    calc
      _ = ∫⁻ q in W, liminf (fun n ↦ ENNReal.ofReal (f n q)) atTop := lintegral_congr_ae (by
        filter_upwards [hlim] with q hq
        exact (ENNReal.tendsto_ofReal hq).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable)
  have hUpper : liminf (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q)) atTop ≤
      ENNReal.ofReal B := by
    refine liminf_le_of_frequently_le' ((hB.mono fun n hn ↦ ?_).frequently)
    rw [hfMass n]
    exact ENNReal.ofReal_le_ofReal ((continuation_window_energy_le (u n)
      (shiftedContinuationWindow_subset_closedStrip (c n) hWS)).trans hn)
  have he := (lintegral_ofReal_ne_top_iff_integrable
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).aestronglyMeasurable) hlim)
    hePos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFatou.trans hUpper))
  refine ⟨he,integral_nonneg_of_ae hePos,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal he hePos]
  simpa only [hfMass] using hFatou

/-- Sum of limit masses on the same fixed windows. Pointwise (a.e.)
convergence of translated original densities suffices; no convergence of
the original energy integrals, and no neck estimate, is assumed. -/
theorem sum_moving_window_limits
    {ι : Type*} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ) (W : ι → Set R2) (R : ι → ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (hWS : ∀ i, W i ⊆ closedStrip)
    (hR : ∀ i q, q ∈ W i → |q.1| ≤ R i)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i, ∀ᵐ q ∂volume.restrict (W i),
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) (W i)) ∧ (∑ i, ∫ q in W i, e i q) ≤ B := by
  classical
  let a (i : ι) := ∫ q in W i, e i q
  let m (i : ι) (n : ℕ) :=
    ∫ q in shiftedContinuationWindow (c i n) (W i), continuationDensity (D n) (u n).map q
  have hF (i : ι) := moving_window_fatou u (c i) (hW i) (hWS i) (hlim i) hB
  refine ⟨fun i ↦ (hF i).1,?_⟩
  have hm₀ (i : ι) (n : ℕ) : 0 ≤ m i n := by
    apply integral_nonneg_of_ae
    refine (ae_restrict_iff' (shiftedContinuationWindow_measurable (c i n) (hW i))).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip
      (shiftedContinuationWindow_subset_closedStrip (c i n) (hWS i))] with q hq hqW
    exact (u n).density_nonneg (hq hqW)
  have ha (ε : ℝ) (hε : 0 < ε) : (∑ i, (a i - ε)) ≤ B := by
    have hLower (i : ι) : ∀ᶠ n in atTop, a i - ε ≤ m i n := by
      by_cases hh : a i - ε ≤ 0
      · exact Eventually.of_forall fun n ↦ hh.trans (hm₀ i n)
      have ha₀ : 0 < a i := by linarith
      have h₁ : ENNReal.ofReal (a i - ε) < ENNReal.ofReal (a i) :=
        (ENNReal.ofReal_lt_ofReal_iff ha₀).2 (sub_lt_self _ hε)
      have h₂ : ENNReal.ofReal (a i) ≤ liminf (fun n ↦ ENNReal.ofReal (m i n)) atTop :=
        (hF i).2.2
      exact (eventually_lt_of_lt_liminf (h₁.trans_le h₂)).mono fun n hn ↦
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_ge hh)).1 hn).le
    obtain ⟨n,hn,hs,hb⟩ := ((eventually_all.2 hLower).and
      ((sum_moving_windows u c W R hW hWS hR hsep).and hB)).exists
    exact (Finset.sum_le_sum (fun i _ ↦ hn i)).trans (hs.trans hb)
  have ht : Tendsto (fun k : ℕ ↦ ∑ i, (a i - 1 / ((k : ℝ) + 1))) atTop (𝓝 (∑ i, a i)) := by
    simpa only [sub_zero] using tendsto_finsetSum Finset.univ fun _ _ ↦
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto ht (Eventually.of_forall fun k ↦ ha _ (by positivity))


theorem moving_energy_le
    {ι : Type} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i m, ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) closedStrip) ∧
    (∀ i, 0 ≤ (∫ q in closedStrip, e i q)) ∧
    (∑ i, ∫ q in closedStrip, e i q) ≤ B := by
  classical
  have hS : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hwhole (i : ι) := moving_window_fatou u (c i) hS Subset.rfl
    (continuation_limit_ae_of_rectangles (hlim i)) hB
  refine ⟨fun i ↦ (hwhole i).1,fun i ↦ (hwhole i).2.1,?_⟩
  have hsum (m : ℕ) : (∑ i, ∫ q in continuationEnergyRectangle m, e i q) ≤ B := by
    exact (sum_moving_window_limits u c
      (fun _ ↦ continuationEnergyRectangle m) (fun _ ↦ (m : ℝ) + 1)
      (fun _ ↦ continuationEnergyRectangle_measurable m)
      (fun _ ↦ continuationEnergyRectangle_subset_closedStrip m)
      (fun _ q hq ↦ abs_le.2 hq.1) hsep (fun i ↦ hlim i m) hB).2
  have hi (i : ι) : Tendsto (fun m ↦ ∫ q in continuationEnergyRectangle m, e i q) atTop
      (𝓝 (∫ q in closedStrip, e i q)) := by
    have hh := tendsto_setIntegral_of_monotone continuationEnergyRectangle_measurable
      continuationEnergyRectangle_mono
      (continuationEnergyRectangle_exhausts.symm ▸ (hwhole i).1)
    simpa only [continuationEnergyRectangle_exhausts] using hh
  exact le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ hi i)
    (Eventually.of_forall hsum)

theorem moving_energy_off_finsets
    {ι : Type} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (Z : ι → Finset R2) {e : ι → R2 → ℝ}
    (hlim : ∀ i q, q ∈ openStrip \ (Z i : Set R2) →
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) closedStrip) ∧
    (∀ i, 0 ≤ (∫ q in closedStrip, e i q)) ∧
    (∑ i, ∫ q in closedStrip, e i q) ≤ B := by
  let _ : NullSingletonClass (volume : Measure R2) := ⟨fun q ↦
    measure_mono_null (singleton_subset_iff.2 (by simp))
      (Extraction.SmallEnergy.volume_setOf_snd_eq q.2)⟩
  have hZ (i : ι) : ∀ᵐ q : R2, q ∉ (Z i : Set R2) := by
    apply ae_iff.2
    have H : {q : R2 | ¬ q ∉ (Z i : Set R2)} = (Z i : Set R2) := by
      ext q
      simp only [mem_ofPred_eq, not_not]
    rw [H]
    exact (Z i).finite_toSet.measure_zero volume
  refine moving_energy_le u c hsep ?_ hB
  intro i m
  apply (ae_restrict_iff' (continuationEnergyRectangle_measurable m)).2
  filter_upwards [hZ i,Extraction.SmallEnergy.closedStrip_ae_le_openStrip
    (continuationEnergyRectangle_subset_closedStrip m)] with q hq ho hqm
  exact hlim i q ⟨ho hqm,hq⟩
end JainFirst.Unconditional.MovingEndInverse
