module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LowerEnergy

/-! Energy packing for finitely many horizontally separated continuation
windows. Each energy is read on a literal footprint of the same original
native strip, with no reset of the continuation equation or its density. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)

/-- The literal native footprint of a fixed window under real longitudinal
translation. No change is made to the transverse coordinate. -/
def shiftedContinuationWindow (c : ℝ) (W : Set R2) : Set R2 :=
  (fun q : R2 ↦ q + (c,0)) '' W

private theorem continuationShift_measurePreserving (c : ℝ) :
    MeasurePreserving (fun q : R2 ↦ q + (c,0)) volume volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod] at h
  convert h using 1
  ext q <;> simp

theorem shiftedContinuationWindow_measurable (c : ℝ) {W : Set R2} (hW : MeasurableSet W) :
    MeasurableSet (shiftedContinuationWindow c W) :=
  (Homeomorph.addRight (c,0)).measurableEmbedding.measurableSet_image.2 hW

theorem shiftedContinuationWindow_subset_closedStrip (c : ℝ) {W : Set R2}
    (hW : W ⊆ closedStrip) : shiftedContinuationWindow c W ⊆ closedStrip := by
  rintro _ ⟨q,hq,rfl⟩
  have h : q.2 ∈ Icc (0 : ℝ) 1 := hW hq
  change q.2 + 0 ∈ Icc (0 : ℝ) 1
  simpa only [add_zero] using h

/-- Different fixed radii are allowed. A shared point would place the
longitudinal centres within the sum of those radii. -/
theorem shiftedContinuationWindow_disjoint {W Q : Set R2} {c d R S : ℝ}
    (hW : ∀ q ∈ W, |q.1| ≤ R) (hQ : ∀ q ∈ Q, |q.1| ≤ S)
    (hgap : R + S < |c - d|) :
    Disjoint (shiftedContinuationWindow c W) (shiftedContinuationWindow d Q) := by
  rw [disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ ⟨p,hp,he⟩
  have he' : p.1 + d = q.1 + c := congrArg Prod.fst he
  have hcd : c - d = p.1 - q.1 := by linarith
  have habs : |c - d| ≤ R + S := by
    rw [hcd]
    calc
      _ ≤ |p.1| + |q.1| := abs_sub _ _
      _ ≤ R + S := by simpa only [add_comm] using add_le_add (hQ p hp) (hW q hq)
  exact (not_lt_of_ge habs) hgap

/-- Any finite separated family is eventually pairwise disjoint, with no
change of the existing sequence and no restriction on the fixed radii. -/
theorem shiftedContinuationWindows_eventually_pairwise_disjoint
    {ι : Type*} [Fintype ι] (c : ι → ℕ → ℝ) (W : ι → Set R2) (R : ι → ℝ)
    (hR : ∀ i q, q ∈ W i → |q.1| ≤ R i)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) :
    ∀ᶠ n in atTop, Pairwise (Disjoint on fun i ↦ shiftedContinuationWindow (c i n) (W i)) := by
  classical
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ (h hij).elim
  exact ((hsep i j hij).eventually (eventually_gt_atTop (R i + R j))).mono
    fun _ h _ ↦ shiftedContinuationWindow_disjoint (hR i) (hR j) h

/-- The order hypothesis for an oriented finite chain implies precisely the
absolute-centre separation used for the native window budget. -/
theorem ordered_continuation_centres_separated
    {N : ℕ} (c : Fin N → ℕ → ℝ)
    (horder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) :
    ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := tendsto_atTop_mono (fun n ↦ le_abs_self (c j n - c i n)) (horder i j h)
    simpa only [abs_sub_comm] using hh
  · exact tendsto_atTop_mono (fun n ↦ le_abs_self (c i n - c j n)) (horder j i h)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Writing a physical footprint integral in its fixed window translates
only the input of the original density. -/
theorem shiftedContinuationWindow_integral
    (u : ContinuationStrip D lower upper input output) (c : ℝ) (W : Set R2) :
    (∫ q in W, continuationDensity D u.map (q + (c,0))) =
      ∫ q in shiftedContinuationWindow c W, continuationDensity D u.map q := by
  exact ((continuationShift_measurePreserving c).setIntegral_image_emb
    (Homeomorph.addRight (c,0)).measurableEmbedding _ _).symm

/-- The sum of native energies on finitely many separated footprints is
eventually at most the exact total energy of the original strip. Boundary
points are harmless and need not be discarded. -/
theorem sum_shiftedContinuationWindow_energy_le
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℝ) (W : ι → Set R2) (R : ι → ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (hWS : ∀ i, W i ⊆ closedStrip)
    (hR : ∀ i q, q ∈ W i → |q.1| ≤ R i)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) :
    ∀ᶠ n in atTop,
      (∑ i, ∫ q in shiftedContinuationWindow (c i n) (W i),
        continuationDensity D (u n).map q) ≤ (u n).energy := by
  classical
  filter_upwards [shiftedContinuationWindows_eventually_pairwise_disjoint c W R hR hsep]
    with n hn
  let S (i : ι) := shiftedContinuationWindow (c i n) (W i)
  have hS (i : ι) : S i ⊆ closedStrip :=
    shiftedContinuationWindow_subset_closedStrip (c i n) (hWS i)
  change (∑ i, ∫ q in S i, continuationDensity D (u n).map q) ≤ _
  rw [← integral_iUnion_fintype
    (fun i ↦ shiftedContinuationWindow_measurable (c i n) (hW i)) hn
    (fun i ↦ (continuationDensity_integrable_closed (u n)).mono_set (hS i))]
  exact continuation_window_energy_le (u n) (iUnion_subset hS)

/-- Fatou on one fixed translated window, with the original continuation
density evaluated at the moving points. An eventual original energy bound
gives integrability of the limit density on that window. -/
theorem shiftedContinuationWindow_limit_fatou
    (u : ℕ → ContinuationStrip D lower upper input output) (c : ℕ → ℝ)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity D (u n).map (q + (c n,0))) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn e W ∧ 0 ≤ (∫ q in W, e q) ∧
    ENNReal.ofReal (∫ q in W, e q) ≤ liminf (fun n ↦ ENNReal.ofReal
      (∫ q in shiftedContinuationWindow (c n) W, continuationDensity D (u n).map q)) atTop := by
  let f (n : ℕ) (q : R2) := continuationDensity D (u n).map (q + (c n,0))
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
        continuationDensity D (u n).map q) := by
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
theorem sum_shiftedContinuationWindow_limit_energy_le
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℝ) (W : ι → Set R2) (R : ι → ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (hWS : ∀ i, W i ⊆ closedStrip)
    (hR : ∀ i q, q ∈ W i → |q.1| ≤ R i)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i, ∀ᵐ q ∂volume.restrict (W i),
      Tendsto (fun n ↦ continuationDensity D (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) (W i)) ∧ (∑ i, ∫ q in W i, e i q) ≤ B := by
  classical
  let a (i : ι) := ∫ q in W i, e i q
  let m (i : ι) (n : ℕ) :=
    ∫ q in shiftedContinuationWindow (c i n) (W i), continuationDensity D (u n).map q
  have hF (i : ι) := shiftedContinuationWindow_limit_fatou u (c i) (hW i) (hWS i) (hlim i) hB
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
      ((sum_shiftedContinuationWindow_energy_le u c W R hW hWS hR hsep).and hB)).exists
    exact (Finset.sum_le_sum (fun i _ ↦ hn i)).trans (hs.trans hb)
  have ht : Tendsto (fun k : ℕ ↦ ∑ i, (a i - 1 / ((k : ℝ) + 1))) atTop (𝓝 (∑ i, a i)) := by
    simpa only [sub_zero] using tendsto_finsetSum Finset.univ fun _ _ ↦
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto ht (Eventually.of_forall fun k ↦ ha _ (by positivity))

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shiftedContinuationWindows_eventually_pairwise_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shiftedContinuationWindows_eventually_pairwise_disjoint

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_shiftedContinuationWindow_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_shiftedContinuationWindow_energy_le

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_shiftedContinuationWindow_limit_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_shiftedContinuationWindow_limit_energy_le

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shiftedContinuationWindow_limit_fatou' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shiftedContinuationWindow_limit_fatou
