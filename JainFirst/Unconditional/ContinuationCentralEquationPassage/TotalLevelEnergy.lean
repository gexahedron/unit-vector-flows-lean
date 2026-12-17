module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentres

/-! The finite collection of original central and escaping limits shares
one entire energy budget. Compact-window Fatou bounds pass through one
fixed exhaustion; no equality of total approximating energies is assumed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

/-- Fixed, nested original strip rectangles, including the two boundary
lines and exhausting the whole closed source strip. -/
def continuationEnergyRectangle (m : ℕ) : Set R2 :=
  Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ Icc (0 : ℝ) 1

theorem continuationEnergyRectangle_measurable (m : ℕ) :
    MeasurableSet (continuationEnergyRectangle m) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem continuationEnergyRectangle_subset_closedStrip (m : ℕ) :
    continuationEnergyRectangle m ⊆ closedStrip :=
  fun _ hz ↦ hz.2

theorem continuationEnergyRectangle_mono : Monotone continuationEnergyRectangle := by
  intro m n hmn
  have hh : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact prod_mono (Icc_subset_Icc (neg_le_neg hh) hh) Subset.rfl

theorem continuationEnergyRectangle_exhausts :
    (⋃ m, continuationEnergyRectangle m) = closedStrip := by
  ext q
  constructor
  · intro hq
    obtain ⟨m,hm⟩ := mem_iUnion.1 hq
    exact hm.2
  · intro hq
    obtain ⟨m,hm⟩ := exists_nat_gt |q.1|
    have h : |q.1| ≤ (m : ℝ) + 1 := hm.le.trans (le_add_of_nonneg_right zero_le_one)
    exact mem_iUnion.2 ⟨m,abs_le.1 h,hq⟩

/-- Almost-everywhere local convergence on the fixed exhaustion gives
almost-everywhere convergence on the entire original closed strip. -/
theorem continuation_limit_ae_of_rectangles
    {f : ℕ → R2 → ℝ} {e : R2 → ℝ}
    (hlim : ∀ m, ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
      Tendsto (fun n ↦ f n q) atTop (𝓝 (e q))) :
    ∀ᵐ q ∂volume.restrict closedStrip, Tendsto (fun n ↦ f n q) atTop (𝓝 (e q)) := by
  have hS : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  apply (ae_restrict_iff' hS).2
  have hall : ∀ᵐ q : R2, ∀ m, q ∈ continuationEnergyRectangle m →
      Tendsto (fun n ↦ f n q) atTop (𝓝 (e q)) :=
    ae_all_iff.2 fun m ↦ (ae_restrict_iff' (continuationEnergyRectangle_measurable m)).1 (hlim m)
  filter_upwards [hall] with q hq hqS
  have hqU : q ∈ ⋃ m, continuationEnergyRectangle m := continuationEnergyRectangle_exhausts.symm ▸ hqS
  obtain ⟨m,hm⟩ := mem_iUnion.1 hqU
  exact hq m hm

/-- All finitely many level densities are integrable on the whole closed
strip, and their entire original energies have sum at most the single
original continuation-energy bound. A centre equal to zero is allowed
and is counted on exactly the same footing as escaping centres. -/
theorem sum_entire_continuation_level_energy_le
    {ι : Type} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    {e : ι → R2 → ℝ}
    (hlim : ∀ i m, ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
      Tendsto (fun n ↦ continuationDensity D (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) closedStrip) ∧
    (∀ i, 0 ≤ (∫ q in closedStrip, e i q)) ∧
    (∑ i, ∫ q in closedStrip, e i q) ≤ B := by
  classical
  have hS : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hwhole (i : ι) := shiftedContinuationWindow_limit_fatou u (c i) hS Subset.rfl
    (continuation_limit_ae_of_rectangles (hlim i)) hB
  refine ⟨fun i ↦ (hwhole i).1,fun i ↦ (hwhole i).2.1,?_⟩
  have hsum (m : ℕ) : (∑ i, ∫ q in continuationEnergyRectangle m, e i q) ≤ B := by
    exact (sum_shiftedContinuationWindow_limit_energy_le u c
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

/-- With the central source shift retained literally as zero, its full
energy plus all escaping level energies obeys the same original budget. -/
theorem central_and_escaping_entire_energy_le
    {ι : Type} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output) (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hesc : ∀ i, Tendsto (fun n ↦ |c i n|) atTop atTop)
    {e : Option ι → R2 → ℝ}
    (hlim : ∀ i m, ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
      Tendsto (fun n ↦ continuationDensity D (u n).map
        (q + (centreWithZero c i n,0))) atTop (𝓝 (e i q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∀ i, IntegrableOn (e i) closedStrip) ∧
    (∀ i, 0 ≤ (∫ q in closedStrip, e i q)) ∧
    (∫ q in closedStrip, e none q) + (∑ i, ∫ q in closedStrip, e (some i) q) ≤ B := by
  have hsep₀ (i j : Option ι) (hne : i ≠ j) :
      Tendsto (fun n ↦ |centreWithZero c i n - centreWithZero c j n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j => simpa [centreWithZero,abs_neg] using hesc j
    | some i =>
      cases j with
      | none => simpa [centreWithZero] using hesc i
      | some j => exact hsep i j (fun h ↦ hne (congrArg some h))
  obtain ⟨hI,hN,hSum⟩ := sum_entire_continuation_level_energy_le u
    (centreWithZero c) hsep₀ hlim hB
  refine ⟨hI,hN,?_⟩
  simpa only [Fintype.sum_option] using hSum

/-- Per-level finite concentration sets do not change the original source
measure. The native punctured convergence therefore supplies the rectangular
a.e. hypotheses of the entire finite-level energy budget. -/
theorem sum_entire_continuation_level_energy_le_off_finsets
    {ι : Type} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (Z : ι → Finset R2) {e : ι → R2 → ℝ}
    (hlim : ∀ i q, q ∈ openStrip \ (Z i : Set R2) →
      Tendsto (fun n ↦ continuationDensity D (u n).map (q + (c i n,0))) atTop (𝓝 (e i q)))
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
  refine sum_entire_continuation_level_energy_le u c hsep ?_ hB
  intro i m
  apply (ae_restrict_iff' (continuationEnergyRectangle_measurable m)).2
  filter_upwards [hZ i,Extraction.SmallEnergy.closedStrip_ae_le_openStrip
    (continuationEnergyRectangle_subset_closedStrip m)] with q hq ho hqm
  exact hlim i q ⟨ho hqm,hq⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_entire_continuation_level_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_entire_continuation_level_energy_le

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.central_and_escaping_entire_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.central_and_escaping_entire_energy_le


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_entire_continuation_level_energy_le_off_finsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.sum_entire_continuation_level_energy_le_off_finsets
