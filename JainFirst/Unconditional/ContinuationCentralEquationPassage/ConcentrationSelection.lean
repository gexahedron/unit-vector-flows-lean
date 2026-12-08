module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Floer.ContinuationEnergy
public import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-! A single finite concentration set for the original native continuation
energy. The finite-measure selection is independent of autonomy or the
choice of boundary labels, so it applies to the actual central problem. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

section Measures

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {Ω : Set X} {e : ℕ → X → ℝ} {δ A : ℝ}

/-- At a point with no eventually small ball, a single subsequence carries
the same threshold on every ball. -/
theorem exists_concentrating_subsequence
    (hΩ : MeasurableSet Ω)
    (he : ∀ n, ∀ z ∈ Ω, 0 ≤ e n z) (hint : ∀ n, IntegrableOn (e n) Ω μ)
    {z : X} (hbad : ∀ r > 0, ∃ᶠ n in atTop, δ ≤ ∫ q in ball z r ∩ Ω, e n q ∂μ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ q in ball z r ∩ Ω, e (σ n) q ∂μ := by
  have hFreq (k : ℕ) : ∃ᶠ n in atTop,
      δ ≤ ∫ q in ball z (1 / (k + 1 : ℝ)) ∩ Ω, e n q ∂μ := by
    exact hbad (1 / (k + 1 : ℝ)) (by positivity)
  obtain ⟨σ,hσ,hsel⟩ := extraction_forall_of_frequently hFreq
  refine ⟨σ,hσ,fun r hr ↦ ?_⟩
  have hR : ∀ᶠ n : ℕ in atTop, (1 / (n + 1 : ℝ)) < r :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)
  filter_upwards [hR] with n hn
  refine (hsel n).trans ?_
  exact setIntegral_mono_set ((hint (σ n)).mono_set inter_subset_right)
    (ae_restrict_of_forall_mem (measurableSet_ball.inter hΩ) fun q hq ↦ he (σ n) q hq.2)
    (inter_subset_inter_left _ (ball_subset_ball hn.le)).eventuallySubset

/-- Bounded nonnegative masses admit one finite concentration set and one
subsequence with an eventually small ball at every remaining source point.
No regularity or derivative criterion for the densities is needed. -/
theorem exists_finite_concentration_selection
    (hΩ : MeasurableSet Ω) (hδ : 0 < δ)
    (he : ∀ n, ∀ z ∈ Ω, 0 ≤ e n z) (hint : ∀ n, IntegrableOn (e n) Ω μ)
    (hA : ∀ n, ∫ q in Ω, e n q ∂μ ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset X), StrictMono σ ∧ (↑Z : Set X) ⊆ Ω ∧
      (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ q in ball z r ∩ Ω, e (σ n) q ∂μ) ∧
      (∀ z ∈ Ω \ (↑Z : Set X), ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in ball z r ∩ Ω, e (σ n) q ∂μ < δ) := by
  classical
  let P (σ : ℕ → ℕ) (Z : Finset X) : Prop :=
    StrictMono σ ∧ (↑Z : Set X) ⊆ Ω ∧
      ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ q in ball z r ∩ Ω, e (σ n) q ∂μ
  have hcard (σ : ℕ → ℕ) (Z : Finset X) (hP : P σ Z) : (Z.card : ℝ) * δ ≤ A :=
    card_mul_le_of_forall_eventually_le_setIntegral_ball hΩ (fun n ↦ he (σ n))
      (fun n ↦ hint (σ n)) (fun n ↦ hA (σ n)) hP.2.2
  suffices ∃ σ Z, P σ Z ∧
      (∀ z ∈ Ω \ (↑Z : Set X), ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in ball z r ∩ Ω, e (σ n) q ∂μ < δ) by
    obtain ⟨σ,Z,hP,hSmall⟩ := this
    exact ⟨σ,Z,hP.1,hP.2.1,hcard σ Z hP,hP.2.2,hSmall⟩
  by_contra! hne
  have hstep (σ : ℕ → ℕ) (Z : Finset X) (hP : P σ Z) :
      ∃ (τ : ℕ → ℕ) (z : X), z ∉ Z ∧ P (σ ∘ τ) (insert z Z) := by
    obtain ⟨z,hz,hbad⟩ := hne σ Z hP
    obtain ⟨τ,hτ,hconc⟩ := exists_concentrating_subsequence hΩ
      (fun n ↦ he (σ n)) (fun n ↦ hint (σ n)) hbad
    refine ⟨τ,z,hz.2,hP.1.comp hτ,?_,?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hz.1 hP.2.1
    · intro w hw r hr
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hconc r hr
      · exact hτ.tendsto_atTop.eventually (hP.2.2 w hw r hr)
  have hall (N : ℕ) : ∃ σ Z, P σ Z ∧ Z.card = N := by
    induction N with
    | zero => exact ⟨id,∅,⟨strictMono_id,by simp,by simp⟩,rfl⟩
    | succ N ih =>
      obtain ⟨σ,Z,hP,rfl⟩ := ih
      obtain ⟨τ,z,hz,hP'⟩ := hstep σ Z hP
      exact ⟨σ ∘ τ,insert z Z,hP',Finset.card_insert_of_notMem hz⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (A / δ)
  obtain ⟨σ,Z,hP,hNZ⟩ := hall N
  have h := hcard σ Z hP
  rw [hNZ] at h
  rw [div_lt_iff₀ hδ] at hN
  linarith

end Measures

open Floer Extraction.SmallEnergy ContinuationEndWindowPassage

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

theorem continuation_integral_closed_eq_energy (u : ContinuationStrip D lower upper input output) :
    (∫ q in closedStrip, continuationDensity D u.map q) = u.energy := by
  change (∫ q, continuationDensity D u.map q ∂volume.restrict closedStrip) =
    ∫ q, continuationDensity D u.map q ∂volume.restrict openStrip
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz
  exact ⟨hz,fun h ↦ Ioo_subset_Icc_self h⟩

/-- The selected sequence has one finite set of central concentration points.
All ball integrals and the cardinality budget use the actual native
continuation density, including its nonautonomous Hamiltonian term. -/
theorem continuation_finite_concentration_selection
    (u : ℕ → ContinuationStrip D lower upper input output)
    {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2), StrictMono σ ∧ (↑Z : Set R2) ⊆ closedStrip ∧
      (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in relativeBall z r, continuationDensity D (u (σ n)).map q) ∧
      (∀ z ∈ closedStrip \ (↑Z : Set R2), ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in relativeBall z r, continuationDensity D (u (σ n)).map q < δ) := by
  let e (n : ℕ) (z : R2) := if z ∈ openStrip then continuationDensity D (u n).map z else 0
  have hΩ : MeasurableSet (closedStrip : Set R2) := (isClosed_Icc.preimage continuous_snd).measurableSet
  have he (n : ℕ) (z : R2) (_ : z ∈ closedStrip) : 0 ≤ e n z := by
    dsimp [e]
    split_ifs with hz
    · exact (u n).density_nonneg hz
    · exact le_rfl
  have heq (n : ℕ) : e n =ᵐ[volume.restrict closedStrip] continuationDensity D (u n).map := by
    apply (ae_restrict_iff' hΩ).2
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz hzs
    exact ite_eq_left (hz hzs)
  have hInt (n : ℕ) : IntegrableOn (e n) closedStrip :=
    (continuationDensity_integrable_closed (u n)).congr (heq n).symm
  have hMass (n : ℕ) : (∫ q in closedStrip, e n q) ≤ A := by
    rw [integral_congr_ae (heq n),continuation_integral_closed_eq_energy]
    exact hA n
  have hBall (n : ℕ) (z : R2) (r : ℝ) :
      (∫ q in ball z r ∩ closedStrip, e n q) =
      ∫ q in relativeBall z r, continuationDensity D (u n).map q := by
    exact integral_congr_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (heq n))
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ := exists_finite_concentration_selection
    hΩ hδ he hInt hMass
  refine ⟨σ,Z,hσ,hZS,hCard,?_,?_⟩
  · intro z hz r hr
    simpa only [hBall] using hConc z hz r hr
  · intro z hz
    obtain ⟨r,hr,hSmall⟩ := hSmall z hz
    exact ⟨r,hr,by simpa only [hBall] using hSmall⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_concentrating_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_concentrating_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_finite_concentration_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_finite_concentration_selection

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_integral_closed_eq_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_integral_closed_eq_energy

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_finite_concentration_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_finite_concentration_selection
