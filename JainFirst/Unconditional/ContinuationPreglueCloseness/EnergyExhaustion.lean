module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing

/-!
# No residual continuation energy away from an exhaustive pair

The original continuation density is read about the literal central source
point zero and one escaping autonomous centre.  When these two readings
exhaust the original total energy, every compact window escaping both
centres has vanishing original energy.  The proof packs three disjoint
physical windows and applies Fatou only to the two retained components.
It neither extracts a different breaking nor assumes a neck estimate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationCentralEquationPassage ContinuationLimitUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

private theorem reading_eventually_captures_rectangle
    (w : ℕ → ContinuationStrip D lower upper input output)
    (a : ℕ → ℝ) (e : Point → ℝ) (hRead : DensityReading w a e)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (w n).energy ≤ B)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∫ q in continuationEnergyRectangle m, e q) - ε ≤
        continuationNativeWindowMass w (continuationEnergyRectangle m) n (a n) := by
  let A : ℝ := ∫ q in continuationEnergyRectangle m, e q
  let mass : ℕ → ℝ := fun n ↦
    continuationNativeWindowMass w (continuationEnergyRectangle m) n (a n)
  have hnonneg (n : ℕ) : 0 ≤ mass n :=
    continuationNativeWindowMass_nonneg w (continuationEnergyRectangle_measurable m)
      (continuationEnergyRectangle_subset_closedStrip m) n (a n)
  have hFatou := shiftedContinuationWindow_limit_fatou w a
    (continuationEnergyRectangle_measurable m)
    (continuationEnergyRectangle_subset_closedStrip m) (hRead m) hB
  change ∀ᶠ n in atTop, A - ε ≤ mass n
  by_cases hA : A - ε ≤ 0
  · exact Eventually.of_forall fun n ↦ hA.trans (hnonneg n)
  have hApos : 0 < A := by linarith
  have hlt : ENNReal.ofReal (A - ε) < ENNReal.ofReal A :=
    (ENNReal.ofReal_lt_ofReal_iff hApos).2 (sub_lt_self A hε)
  have hliminf : ENNReal.ofReal A ≤
      liminf (fun n ↦ ENNReal.ofReal (mass n)) atTop := hFatou.2.2
  exact (eventually_lt_of_lt_liminf (hlt.trans_le hliminf)).mono fun n hn ↦
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_ge hA)).1 hn).le

/-- Exact energy exhaustion by the supplied central and escaping density
readings forces vanishing original energy on every fixed window whose
centre escapes both of them.  The original sequence and both readings
are retained without passing to a subsequence. -/
theorem densityExhaustion_residualWindowMass
    (w : ℕ → ContinuationStrip D lower upper input output)
    (a b : ℕ → ℝ)
    (ha : Tendsto (fun n ↦ |a n|) atTop atTop)
    (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop)
    (central endpoint : Point → ℝ)
    (hCentral : DensityReading w (fun _ ↦ 0) central)
    (hEndpoint : DensityReading w a endpoint)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop
      (𝓝 ((∫ q in closedStrip, central q) + (∫ q in closedStrip, endpoint q))))
    (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip) :
    Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) := by
  classical
  let total : ℝ := (∫ q in closedStrip, central q) + (∫ q in closedStrip, endpoint q)
  have hB : ∀ᶠ n in atTop, (w n).energy ≤ total + 1 :=
    (hEnergy.eventually (gt_mem_nhds (lt_add_one total))).mono fun _ hn ↦ hn.le
  have hS : MeasurableSet (closedStrip : Set Point) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hIC := (shiftedContinuationWindow_limit_fatou w (fun _ ↦ 0) hS Subset.rfl
    (continuation_limit_ae_of_rectangles hCentral) hB).1
  have hIE := (shiftedContinuationWindow_limit_fatou w a hS Subset.rfl
    (continuation_limit_ae_of_rectangles hEndpoint) hB).1
  have hTC : Tendsto (fun m ↦ ∫ q in continuationEnergyRectangle m, central q) atTop
      (𝓝 (∫ q in closedStrip, central q)) := by
    have h := tendsto_setIntegral_of_monotone continuationEnergyRectangle_measurable
      continuationEnergyRectangle_mono (continuationEnergyRectangle_exhausts.symm ▸ hIC)
    simpa only [continuationEnergyRectangle_exhausts] using h
  have hTE : Tendsto (fun m ↦ ∫ q in continuationEnergyRectangle m, endpoint q) atTop
      (𝓝 (∫ q in closedStrip, endpoint q)) := by
    have h := tendsto_setIntegral_of_monotone continuationEnergyRectangle_measurable
      continuationEnergyRectangle_mono (continuationEnergyRectangle_exhausts.symm ▸ hIE)
    simpa only [continuationEnergyRectangle_exhausts] using h
  obtain ⟨RW, hRW⟩ := hW.exists_bound_of_continuousOn
    (show ContinuousOn (fun q : Point ↦ q.1) W from continuous_fst.continuousOn)
  have hWR (q : Point) (hq : q ∈ W) : |q.1| ≤ RW := by
    simpa only [Real.norm_eq_abs] using hRW q hq
  let centres : Option Bool → ℕ → ℝ
    | none => b
    | some false => fun _ ↦ 0
    | some true => a
  have hsep (i j : Option Bool) (hij : i ≠ j) :
      Tendsto (fun n ↦ |centres i n - centres j n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        cases j with
        | false => simpa only [centres, sub_zero] using hb
        | true => exact hba
    | some i =>
      cases j with
      | none =>
        cases i with
        | false => simpa only [centres, zero_sub, abs_neg] using hb
        | true => simpa only [centres, abs_sub_comm] using hba
      | some j =>
        cases i <;> cases j
        · exact (hij rfl).elim
        · simpa only [centres, zero_sub, abs_neg] using ha
        · simpa only [centres, sub_zero] using ha
        · exact (hij rfl).elim
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨m, hm⟩ := ((hTC.add hTE).eventually
    (lt_mem_nhds (sub_lt_self total hquarter))).exists
  let windows : Option Bool → Set Point
    | none => W
    | some _ => continuationEnergyRectangle m
  let radii : Option Bool → ℝ
    | none => RW
    | some _ => (m : ℝ) + 1
  have hMeas (i : Option Bool) : MeasurableSet (windows i) := by
    cases i with
    | none => exact hW.measurableSet
    | some _ => exact continuationEnergyRectangle_measurable m
  have hStrip (i : Option Bool) : windows i ⊆ closedStrip := by
    cases i with
    | none => exact hWS
    | some _ => exact continuationEnergyRectangle_subset_closedStrip m
  have hRadius (i : Option Bool) (q : Point) (hq : q ∈ windows i) : |q.1| ≤ radii i := by
    cases i with
    | none => exact hWR q hq
    | some _ => exact abs_le.2 hq.1
  have hPack := sum_shiftedContinuationWindow_energy_le w centres windows radii
    hMeas hStrip hRadius hsep
  have hLowerC := reading_eventually_captures_rectangle w (fun _ ↦ 0) central
    hCentral hB m hquarter
  have hLowerE := reading_eventually_captures_rectangle w a endpoint
    hEndpoint hB m hquarter
  have hUpper := hEnergy.eventually (gt_mem_nhds (lt_add_of_pos_right total hquarter))
  filter_upwards [hPack, hLowerC, hLowerE, hUpper] with n hn hC hE hU
  simp only [Fintype.sum_option, Fintype.sum_bool, centres, windows] at hn
  change continuationNativeWindowMass w W n (b n) +
    (continuationNativeWindowMass w (continuationEnergyRectangle m) n (a n) +
      continuationNativeWindowMass w (continuationEnergyRectangle m) n 0) ≤ (w n).energy at hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (continuationNativeWindowMass_nonneg w hW.measurableSet hWS n (b n))]
  change total - ε / 4 <
    (∫ q in continuationEnergyRectangle m, central q) +
      (∫ q in continuationEnergyRectangle m, endpoint q) at hm
  linarith only [hn, hC, hE, hU, hm]

end JainFirst.Unconditional.ContinuationPreglueCloseness
