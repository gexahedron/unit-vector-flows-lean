module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.PaperInterface
import all JainFirst.StripCompactnessRescaling

/-! The finite concentration selection in native real coordinates gives
the paper's Euclidean-disc premise at exactly the retained threshold.
The finite set and subsequence are transported, not selected again. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- The literal concentration set in the paper's fixed complex source chart. -/
def complexConcentrationSet (Z : Finset R2) : Finset ℂ := Z.image Complex.equivRealProdCLM.symm

theorem complexConcentrationSet_card (Z : Finset R2) :
    (complexConcentrationSet Z).card = Z.card := by
  apply Finset.card_image_iff.mpr
  exact Complex.equivRealProdCLM.symm.injective.injOn

theorem physicalPunctures_complexConcentrationSet (Z : Finset R2) :
    physicalPunctures (complexConcentrationSet Z) = Z := by
  classical
  ext q
  simp only [physicalPunctures,complexConcentrationSet,Finset.mem_image]
  constructor
  · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using hp
  · intro hq
    exact ⟨Complex.equivRealProdCLM.symm q,⟨q,hq,rfl⟩,Complex.equivRealProdCLM.apply_symm_apply q⟩

theorem complexConcentrationSet_subset_strip (Z : Finset R2) (hZ : (↑Z : Set R2) ⊆ closedStrip) :
    (↑(complexConcentrationSet Z) : Set ℂ) ⊆ complexStrip := by
  classical
  rintro z hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hz
  change (Complex.equivRealProdCLM.symm q).im ∈ Icc (0 : ℝ) 1
  have hqS := hZ hq
  change q.2 ∈ Icc (0 : ℝ) 1 at hqS
  simpa only [Complex.equivRealProdCLM_symm_apply_im] using hqS

/-- The paper's Euclidean disc fits in the native max-metric square of the
same radius, without any change in the energy density or its measure. -/
theorem relativeContinuationDisk_subset_relativeBall (z : ℂ) (r : ℝ) :
    relativeContinuationDisk z r ⊆ relativeBall (L z) r := by
  intro q hq
  refine ⟨?_,hq.2⟩
  have hn := Complex.equivRealProd_apply_le' (Complex.equivRealProdCLM.symm q - z)
  have he : L (Complex.equivRealProdCLM.symm q - z) = q - L z := by
    rw [map_sub,Complex.equivRealProdCLM.apply_symm_apply]
  change ‖L (Complex.equivRealProdCLM.symm q - z)‖ ≤ 1 * ‖Complex.equivRealProdCLM.symm q - z‖ at hn
  rw [he,one_mul] at hn
  exact mem_ball.2 ((show dist q (L z) ≤ dist (Complex.equivRealProdCLM.symm q) z from
    by simpa only [dist_eq_norm] using hn).trans_lt (mem_ball.1 hq.1))

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Monotonicity is in the actual native continuation density. -/
theorem continuation_disk_mass_le_ball_mass
    (u : ContinuationStrip D lower upper input output) (z : ℂ) (r : ℝ) :
    (∫ q in relativeContinuationDisk z r, continuationDensity D u.map q) ≤
      ∫ q in relativeBall (L z) r, continuationDensity D u.map q := by
  let e := continuationDensity D u.map
  have hm : MeasurableSet (relativeBall (L z) r) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hi : IntegrableOn e (relativeBall (L z) r) :=
    (continuationDensity_integrable_closed u).mono_set inter_subset_right
  have hp : 0 ≤ᵐ[volume.restrict (relativeBall (L z) r)] e := by
    apply (ae_restrict_iff' hm).2
    filter_upwards [closedStrip_ae_le_openStrip
      (S := relativeBall (L z) r) inter_subset_right] with q hq hqd
    exact u.density_nonneg (hq hqd)
  exact setIntegral_mono_set hi hp (Eventually.of_forall
    (relativeContinuationDisk_subset_relativeBall z r))

/-- The native square threshold at each unpunctured point supplies the exact
Euclidean-disc premise of CentralContinuationLimits. Neither threshold nor
subsequence is changed. -/
theorem continuation_disk_threshold_of_square_threshold
    (u : ℕ → ContinuationStrip D lower upper input output) (Z : Finset R2) {δ : ℝ}
    (h : ∀ q ∈ closedStrip \ (Z : Set R2), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ w in relativeBall q r, continuationDensity D (u n).map w) < δ) :
    ∀ z ∈ complexStrip \ (complexConcentrationSet Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ w in relativeContinuationDisk z r, continuationDensity D (u n).map w) < δ := by
  classical
  intro z hz
  have hL : L z ∈ closedStrip \ (Z : Set R2) := by
    refine ⟨hz.1,?_⟩
    intro hzZ
    have hh := Finset.mem_image_of_mem Complex.equivRealProdCLM.symm hzZ
    rw [Complex.equivRealProdCLM.symm_apply_apply] at hh
    exact hz.2 hh
  obtain ⟨r,hr,hR⟩ := h (L z) hL
  exact ⟨r,hr,hR.mono fun n hn ↦ (continuation_disk_mass_le_ball_mass (u n) z r).trans_lt hn⟩

/-- A bounded-energy native continuation sequence has one finite set in the
paper's complex coordinates with the exact eventual disc-smallness premise
needed by the selected compact and cylindrical continuation theorems. The
cardinality and each concentration cost still use original native energy. -/
theorem continuation_finite_paper_disk_selection
    (u : ℕ → ContinuationStrip D lower upper input output)
    {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ), StrictMono σ ∧ (↑Z : Set ℂ) ⊆ complexStrip ∧
      (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) ∧
      (∀ z ∈ complexStrip \ (↑Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q < δ) := by
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ := continuation_finite_concentration_selection u hδ hA
  refine ⟨σ,complexConcentrationSet Z,hσ,complexConcentrationSet_subset_strip Z hZS,?_,?_,
    continuation_disk_threshold_of_square_threshold (fun n ↦ u (σ n)) Z hSmall⟩
  · rw [complexConcentrationSet_card]
    exact hCard
  · intro z hz r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hz
    filter_upwards [hConc q hq (r / 2) (half_pos hr)] with n hn
    have hh := continuation_ball_mass_le_disk_mass (u (σ n)) (Complex.equivRealProdCLM.symm q) r
    rw [Complex.equivRealProdCLM.apply_symm_apply] at hh
    exact hn.trans hh

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.physicalPunctures_complexConcentrationSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.physicalPunctures_complexConcentrationSet

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_disk_mass_le_ball_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_disk_mass_le_ball_mass

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_disk_threshold_of_square_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_disk_threshold_of_square_threshold

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_finite_paper_disk_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_finite_paper_disk_selection
