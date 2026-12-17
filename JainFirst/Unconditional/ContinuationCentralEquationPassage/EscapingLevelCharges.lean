module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy

/-! A selected autonomous end level has a persistent physical window charge
either from an actual concentration point or from the positive energy of
its smooth finite-energy limit. These charges are paid in the original
continuation energy, never in a different chart norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

theorem shifted_continuation_window_integral
    (u : ContinuationStrip D lower upper input output) (a : ℝ) (W : Set R2) :
    (∫ z in W, continuationDensity D u.map (z + (a, 0))) =
      ∫ z in shiftedContinuationWindow a W, continuationDensity D u.map z := by
  let T : R2 ≃ₜ R2 := Homeomorph.addRight (a, 0)
  have hV : MeasurePreserving T volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp [T]
  symm
  change (∫ z in T '' W, continuationDensity D u.map z) = ∫ z in W, continuationDensity D u.map (T z)
  rw [hV.setIntegral_image_emb T.measurableEmbedding]

/-- One genuine retained concentration point already pays the common
concentration cost in a fixed longitudinally bounded physical window. -/
theorem continuation_window_charge_of_concentration
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {z : R2} {η : ℝ}
    (hConc : ∀ᶠ n in atTop, η ≤
      ∫ q in relativeBall z 1, continuationDensity D (u n).map (q + (a n, 0))) :
    ∃ (W : Set R2) (R : ℝ), MeasurableSet W ∧ W ⊆ closedStrip ∧
      (∀ q ∈ W, |q.1| ≤ R) ∧ ∀ᶠ n in atTop, η ≤
        ∫ q in shiftedContinuationWindow (a n) W, continuationDensity D (u n).map q := by
  let W := relativeBall z 1
  refine ⟨W,|z.1|+1,measurableSet_ball.inter
    (isClosed_Icc.preimage continuous_snd).measurableSet,inter_subset_right,?_,?_⟩
  · intro q hq
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    calc |q.1| = |(q.1 - z.1) + z.1| := by rw [sub_add_cancel]
      _ ≤ |q.1 - z.1| + |z.1| := abs_add_le _ _
      _ ≤ |z.1| + 1 := by linarith [hd.1]
  · filter_upwards [hConc] with n hn
    rw [← shifted_continuation_window_integral]
    exact hn

/-- A positive original energy of a limit whose fixed-window masses
converge gives one persistent physical charge at every smaller threshold. -/
theorem continuation_window_charge_of_limit_energy
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {ρ : R2 → ℝ} (hρ : IntegrableOn ρ closedStrip)
    {η : ℝ} (hEnergy : η < ∫ z in closedStrip, ρ z)
    (hMass : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      Tendsto (fun n ↦ ∫ z in shiftedContinuationWindow (a n) W, continuationDensity D (u n).map z)
        atTop (𝓝 (∫ z in W, ρ z))) :
    ∃ (W : Set R2) (R : ℝ), MeasurableSet W ∧ W ⊆ closedStrip ∧
      (∀ q ∈ W, |q.1| ≤ R) ∧ ∀ᶠ n in atTop, η ≤
        ∫ q in shiftedContinuationWindow (a n) W, continuationDensity D (u n).map q := by
  let R (n : ℕ) := (n : ℝ) + 1
  let W (n : ℕ) := Icc (-R n) (R n) ×ˢ Icc (0 : ℝ) 1
  have hw (n : ℕ) : W n ⊆ closedStrip := fun _ h ↦ h.2
  have hW : (⋃ n, W n) = closedStrip := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hw n hn
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
      have h := abs_le.1 (hn.le.trans (le_add_of_nonneg_right zero_le_one) : |z.1| ≤ R n)
      exact mem_iUnion.2 ⟨n,h,hz⟩
  have hMono : Monotone W := by
    intro m n hmn
    have hmn' : R m ≤ R n := add_le_add_left (Nat.cast_le.2 hmn) _
    exact prod_mono (Icc_subset_Icc (neg_le_neg hmn') hmn') Subset.rfl
  have hT : Tendsto (fun n ↦ ∫ z in W n, ρ z) atTop (𝓝 (∫ z in closedStrip, ρ z)) := by
    have h := tendsto_setIntegral_of_monotone
      (fun _ ↦ measurableSet_Icc.prod measurableSet_Icc) hMono (hW.symm ▸ hρ)
    rwa [hW] at h
  obtain ⟨n, hn⟩ := (hT.eventually (lt_mem_nhds hEnergy)).exists
  have hK : IsCompact (W n) := isCompact_Icc.prod isCompact_Icc
  refine ⟨W n,R n,hK.measurableSet,hw n,fun _ h ↦ abs_le.2 h.1,?_⟩
  exact ((hMass (W n) hK (hw n)).eventually (lt_mem_nhds hn)).mono fun _ h ↦ h.le

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_window_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_window_integral

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_window_charge_of_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_window_charge_of_concentration

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_window_charge_of_limit_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_window_charge_of_limit_energy
