module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TotalLevelEnergy
public import JainFirst.StripCompactnessHamiltonianEnergy

/-!
# The original continuation energy captures competing autonomous ends

The central component retains source centre zero. Two escaping end readings
whose centres separate would use three disjoint windows of the same original
continuation strip. The existing entire-level budget then contradicts energy
exhaustion by one central-plus-end breaking and positivity of the additional
nonstationary autonomous end. No positivity of the central energy is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- A reading of the original continuation density at the given literal
source centres. This is obtained from the original within-chart first jets
and exact endpoint data, rather than imposed as a compactification axiom. -/
def DensityReading
    (w : ℕ → ContinuationStrip D lower upper input output)
    (a : ℕ → ℝ) (e : Point → ℝ) : Prop :=
  ∀ m, ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
    Tendsto (fun n ↦ continuationDensity D (w n).map (q + (a n,0)))
      atTop (𝓝 (e q))

/-- Interior pointwise density convergence supplies all the fixed
exhaustion windows. The two boundary lines have zero physical measure. -/
theorem densityReading_of_openStrip
    (w : ℕ → ContinuationStrip D lower upper input output)
    (a : ℕ → ℝ) (e : Point → ℝ)
    (h : ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity D (w n).map (q + (a n,0)))
        atTop (𝓝 (e q))) :
    DensityReading w a e := by
  intro m
  apply (ae_restrict_iff' (continuationEnergyRectangle_measurable m)).2
  filter_upwards [closedStrip_ae_le_openStrip
    (continuationEnergyRectangle_subset_closedStrip m)] with q hq hqm
  exact h q (hq hqm)

/-- The boundary lines do not change the integral of any original real
strip density. This applies both to autonomous and continuation energies. -/
theorem integral_closedStrip_eq_openStrip (e : Point → ℝ) :
    (∫ q in closedStrip, e q) = ∫ q in openStrip, e q := by
  apply setIntegral_congr_set
  filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq
  exact ⟨hq, fun h ↦ Ioo_subset_Icc_self h⟩

/-- All separated end densities and the unchanged central density obey
the exact limiting original energy, not merely a larger a priori bound. -/
theorem central_and_escaping_energy_le_limit
    {ι : Type} [Fintype ι]
    (w : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℝ)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hEscape : ∀ i, Tendsto (fun n ↦ |c i n|) atTop atTop)
    (central : Point → ℝ) (ends : ι → Point → ℝ)
    (hCentral : DensityReading w (fun _ ↦ 0) central)
    (hEnds : ∀ i, DensityReading w (c i) (ends i))
    {energy : ℝ} (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 energy)) :
    (∫ q in closedStrip, central q) + (∑ i, ∫ q in closedStrip, ends i q) ≤ energy := by
  let e : Option ι → Point → ℝ := fun i ↦
    match i with
    | none => central
    | some j => ends j
  have hReading (i : Option ι) (m : ℕ) :
      ∀ᵐ q ∂volume.restrict (continuationEnergyRectangle m),
        Tendsto (fun n ↦ continuationDensity D (w n).map
          (q + (centreWithZero c i n,0))) atTop (𝓝 (e i q)) := by
    cases i with
    | none => exact hCentral m
    | some i => exact hEnds i m
  apply le_of_forall_pos_le_add
  intro ε hε
  have hBound : ∀ᶠ n in atTop, (w n).energy ≤ energy + ε :=
    (hEnergy.eventually (gt_mem_nhds (lt_add_of_pos_right energy hε))).mono
      fun _ h ↦ h.le
  exact (central_and_escaping_entire_energy_le w c hSep hEscape hReading hBound).2.2

variable {A B : StripData form} {A₀ A₁ B₀ B₁ : Set M}
  {iA oA : HamiltonianChord A A₀ A₁} {iB oB : HamiltonianChord B B₀ B₁}

/-- A competing nonstationary autonomous end cannot escape the retained
end of a breaking whose central-plus-end energy is already exhaustive.
The two ends may initially belong to different endpoint data. -/
theorem exists_frequently_bounded_end_centres
    (w : ℕ → ContinuationStrip D lower upper input output)
    (central : Point → ℝ) (u : Strip A iA oA) (v : Strip B iB oB)
    (a b : ℕ → ℝ)
    (hEscapeA : Tendsto (fun n ↦ |a n|) atTop atTop)
    (hEscapeB : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hCentral : DensityReading w (fun _ ↦ 0) central)
    (hA : DensityReading w a (stripDensity A u.map))
    (hB : DensityReading w b (stripDensity B v.map))
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop
      (𝓝 ((∫ q in closedStrip, central q) + u.energy)))
    (hv : v.Nonstationary) :
    ∃ R : ℝ, ∃ᶠ n in atTop, |b n - a n| ≤ R := by
  classical
  by_contra hMatch
  have hApart : Tendsto (fun n ↦ |b n - a n|) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro R
    exact (not_frequently.1 (fun hf ↦ hMatch ⟨R,hf⟩)).mono
      fun _ h ↦ (lt_of_not_ge h).le
  let c : Bool → ℕ → ℝ := fun i ↦ if i then b else a
  let e : Bool → Point → ℝ := fun i ↦
    if i then stripDensity B v.map else stripDensity A u.map
  have hSep (i j : Bool) (hij : i ≠ j) :
      Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · simpa only [c, Bool.false_eq_true, ite_false, ite_true, abs_sub_comm] using hApart
    · simpa only [c, Bool.false_eq_true, ite_false, ite_true] using hApart
    · exact (hij rfl).elim
  have hEscape (i : Bool) : Tendsto (fun n ↦ |c i n|) atTop atTop := by
    cases i
    · exact hEscapeA
    · exact hEscapeB
  have hReading (i : Bool) : DensityReading w (c i) (e i) := by
    cases i
    · exact hA
    · exact hB
  have hBudget := central_and_escaping_energy_le_limit w c hSep hEscape
    central e hCentral hReading hEnergy
  have hMassA : (∫ q in closedStrip, stripDensity A u.map q) = u.energy :=
    integral_closedStrip_eq_openStrip _
  have hMassB : (∫ q in closedStrip, stripDensity B v.map q) = v.energy :=
    integral_closedStrip_eq_openStrip _
  simp only [Fintype.sum_bool, e, Bool.false_eq_true, ite_false, ite_true,
    hMassA, hMassB] at hBudget
  have hPositive := v.energy_pos_of_nonstationary_hamiltonian hv
  linarith

/-- The physical version uses the original central continuation strip and
its original energy. It allows a stationary or zero-energy central strip. -/
theorem exists_frequently_bounded_native_end_centres
    {centralInput centralOutput : C(ChordInterval, M)}
    (w : ℕ → ContinuationStrip D lower upper input output)
    (centre : ContinuationStrip D lower upper centralInput centralOutput)
    (u : Strip A iA oA) (v : Strip B iB oB) (a b : ℕ → ℝ)
    (hEscapeA : Tendsto (fun n ↦ |a n|) atTop atTop)
    (hEscapeB : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hCentral : DensityReading w (fun _ ↦ 0) (continuationDensity D centre.map))
    (hA : DensityReading w a (stripDensity A u.map))
    (hB : DensityReading w b (stripDensity B v.map))
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (hv : v.Nonstationary) :
    ∃ R : ℝ, ∃ᶠ n in atTop, |b n - a n| ≤ R := by
  apply exists_frequently_bounded_end_centres w (continuationDensity D centre.map)
    u v a b hEscapeA hEscapeB hCentral hA hB ?_ hv
  have hMass : (∫ q in closedStrip, continuationDensity D centre.map q) = centre.energy :=
    integral_closedStrip_eq_openStrip _
  simpa only [hMass] using hEnergy

/-- Centres escaping through opposite original ends cannot remain at
bounded relative distance infinitely often. No central map is shifted. -/
theorem not_frequently_bounded_of_opposite_centres
    (a b : ℕ → ℝ) (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    ¬ ∃ R : ℝ, ∃ᶠ n in atTop, |b n - a n| ≤ R := by
  intro hBound
  obtain ⟨R,hR⟩ := hBound
  have hDifference : Tendsto (fun n ↦ b n - a n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [hb.eventually (eventually_ge_atTop r),
      ha.eventually (eventually_le_atBot (0 : ℝ))] with n hnB hnA
    linarith
  have hAbs : Tendsto (fun n ↦ |b n - a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_abs_self (b n - a n)) hDifference
  obtain ⟨n,hSmall,hLarge⟩ := (hR.and_eventually
    (hAbs.eventually (eventually_gt_atTop R))).exists
  exact (not_lt_of_ge hSmall) hLarge

end JainFirst.Unconditional.ContinuationLimitUniqueness
