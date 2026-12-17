module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration

/-!
# Concentration for a varying family, in arbitrary translated coordinates

Use the translated density of the actual member. The member, centre,
and full endpoint chords may all vary. Translation is an exact isometry
of the source, also for the closed-strip derivative.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy Floer Extraction.SmallEnergy ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : ℕ → C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem translated_mass (D₀ : ContinuationData form) {x y : C(ChordInterval,M)}
    (u : ContinuationStrip D₀ lower upper x y) (a : ℝ) (z : R2) (r : ℝ) :
    (∫ q in W z r, continuationDensity D₀ u.map (q+(a,0))) =
      ∫ q in W (z+(a,0)) r, continuationDensity D₀ u.map q := by
  have hV : MeasurePreserving (fun z : R2 ↦ z+(a,0)) volume volume := by
    have h' := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h'
    convert h' using 1
    ext z <;> simp
  unfold relativeBall
  rw [← sourceShift_relativeBall_image a z r,
    hV.setIntegral_image_emb (Homeomorph.addRight (a,0)).measurableEmbedding]

/-- Every selected point carries at least the threshold mass on every
relative ball eventually. The complement admits eventually small balls. -/
theorem varying_concentration_selection
    (u : ∀ n, ContinuationStrip (D n) lower upper (input n) (output n)) (a : ℕ → ℝ)
    {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2), StrictMono σ ∧ (↑Z : Set R2) ⊆ closedStrip ∧
      (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in W z r, continuationDensity (D (σ n)) (u (σ n)).map (q + (a (σ n), 0))) ∧
      (∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in W z r, continuationDensity (D (σ n)) (u (σ n)).map (q + (a (σ n), 0)) < δ) := by
  let d (n : ℕ) (z : R2) := continuationDensity (D n) (u n).map (z + (a n, 0))
  let e (n : ℕ) (z : R2) := if z ∈ openStrip then d n z else 0
  have hΩ : MeasurableSet (closedStrip : Set R2) := (isClosed_Icc.preimage continuous_snd).measurableSet
  have he (n : ℕ) (z : R2) (_ : z ∈ closedStrip) : 0 ≤ e n z := by
    dsimp [e]
    split_ifs with hz
    · apply (u n).density_nonneg
      change z.2 + 0 ∈ Ioo (0 : ℝ) 1
      rwa [add_zero]
    · exact le_rfl
  have heq (n : ℕ) : e n =ᵐ[volume.restrict closedStrip] d n := by
    apply (ae_restrict_iff' hΩ).2
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz hzs
    exact ite_eq_left (hz hzs)
  have hInt (n : ℕ) : IntegrableOn (e n) closedStrip :=
    ((measurePreserving_closed_native_translate (a n)).integrable_comp_of_integrable
      (continuationDensity_integrable_closed (u n))).congr (heq n).symm
  have hMass (n : ℕ) : (∫ q in closedStrip, e n q) ≤ A := by
    rw [integral_congr_ae (heq n)]
    exact (shifted_continuation_integral_closed_eq_energy (u n) (a n)).le.trans (hA n)
  have hBall (n : ℕ) (z : R2) (r : ℝ) :
      (∫ q in ball z r ∩ closedStrip, e n q) = ∫ q in W z r, d n q :=
    integral_congr_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (heq n))
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ := exists_finite_concentration_selection
    hΩ hδ he hInt hMass
  refine ⟨σ,Z,hσ,hZS,hCard,?_,?_⟩
  · intro z hz r hr
    simpa only [hBall,d] using hConc z hz r hr
  · intro z hz
    obtain ⟨r,hr,hSmall⟩ := hSmall z hz
    exact ⟨r,hr,by simpa only [hBall,d] using hSmall⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
