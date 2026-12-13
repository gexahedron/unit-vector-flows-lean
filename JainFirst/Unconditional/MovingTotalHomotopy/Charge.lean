module
public import JainFirst.Unconditional.MovingEndInverse.MovingFatou
public import JainFirst.Unconditional.MovingEndInverse.Recorded

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TotalLevelEnergy
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy

/-! After accounting for all level energies, no one translated window can carry a positive charge at a puncture. -/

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

set_option maxHeartbeats 3200000

theorem window_sum_bound
    {ι : Type*} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ) (W : ι → Set R2)
    (hW : ∀ i, MeasurableSet (W i)) (hWS : ∀ i, W i ⊆ closedStrip)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i, ∀ᵐ q ∂volume.restrict (W i),
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∑ i,
      ∫ q in shiftedContinuationWindow (c i n) (W i), continuationDensity (D n) (u n).map q) ≤ A) :
    (∑ i, ∫ q in W i, e i q) ≤ A := by
  classical
  let a (i : ι) := ∫ q in W i, e i q
  let m (i : ι) (n : ℕ) :=
    ∫ q in shiftedContinuationWindow (c i n) (W i), continuationDensity (D n) (u n).map q
  have hF (i : ι) := moving_window_fatou u (c i) (hW i) (hWS i) (hlim i) hB
  have hm₀ (i : ι) (n : ℕ) : 0 ≤ m i n := by
    apply integral_nonneg_of_ae
    refine (ae_restrict_iff' (shiftedContinuationWindow_measurable (c i n) (hW i))).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip
      (shiftedContinuationWindow_subset_closedStrip (c i n) (hWS i))] with q hq hqW
    exact (u n).density_nonneg (hq hqW)
  have ha (ε : ℝ) (hε : 0 < ε) : (∑ i, (a i - ε)) ≤ A := by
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
    obtain ⟨n,hn,hs⟩ := ((eventually_all.2 hLower).and hA).exists
    exact (Finset.sum_le_sum (fun i _ ↦ hn i)).trans hs
  have ht : Tendsto (fun k : ℕ ↦ ∑ i, (a i - 1 / ((k : ℝ) + 1))) atTop (𝓝 (∑ i, a i)) := by
    simpa only [sub_zero] using tendsto_finsetSum Finset.univ fun _ _ ↦
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto ht (Eventually.of_forall fun k ↦ ha _ (by positivity))


theorem charged_window_sum {ι : Type} [Fintype ι]
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    {W S : Set R2} (hW : MeasurableSet W) (hS : MeasurableSet S)
    (hw : W ⊆ closedStrip) (hs : S ⊆ closedStrip) (hd : Disjoint W S)
    {r : ℝ} (hr : ∀ q ∈ W ∪ S, |q.1| ≤ r)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i, ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (j : ι) {δ : ℝ}
    (hp : ∀ᶠ n in atTop, δ ≤ ∫ q in S,
      continuationDensity (D n) (u n).map (q + (c j n,0))) :
    (∑ i, ∫ q in W, e i q) ≤ B - δ := by
  apply window_sum_bound u c (fun _ ↦ W) (fun _ ↦ hW) (fun _ ↦ hw) hlim hB
  have ht := sum_moving_windows u c (fun _ ↦ W ∪ S) (fun _ ↦ r)
    (fun _ ↦ hW.union hS) (fun _ ↦ union_subset hw hs) (fun _ ↦ hr) hsep
  filter_upwards [ht,hB,hp] with n hn hb hp'
  let m := fun (A : Set R2) (i : ι) ↦ ∫ q in shiftedContinuationWindow (c i n) A,
    continuationDensity (D n) (u n).map q
  have he (i : ι) : m (W ∪ S) i = m W i + m S i := by
    have hh (A : Set R2) (ha : A ⊆ closedStrip) :
        IntegrableOn (fun q ↦ continuationDensity (D n) (u n).map (q + (c i n,0))) A :=
      ((continuationShift_measurePreserving (c i n)).integrableOn_image
        (Homeomorph.addRight (c i n,0)).measurableEmbedding).1
        ((continuationDensity_integrable_closed (u n)).mono_set
          (shiftedContinuationWindow_subset_closedStrip _ ha))
    simp only [m,← shiftedContinuationWindow_integral]
    exact setIntegral_union hd hS (hh W hw) (hh S hs)
  have hnS (i : ι) : 0 ≤ m S i := by
    apply integral_nonneg_of_ae
    refine (ae_restrict_iff' (shiftedContinuationWindow_measurable (c i n) hS)).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip
      (shiftedContinuationWindow_subset_closedStrip (c i n) hs)] with q hq hqS
    exact (u n).density_nonneg (hq hqS)
  rw [shiftedContinuationWindow_integral] at hp'
  have hj : δ ≤ ∑ i, m S i := hp'.trans
    (Finset.single_le_sum (f := m S) (fun i _ ↦ hnS i) (Finset.mem_univ j))
  change (∑ i, m (W ∪ S) i) ≤ _ at hn
  simp only [he,Finset.sum_add_distrib] at hn
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hj).trans (hn.trans hb))

end JainFirst.Unconditional.MovingEndInverse
