module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Unconditional.EquationPassage.Gradient
import all JainFirst.StripCompactnessRescaling

/-! The paper's Euclidean discs, read in the fixed continuation coordinates,
dominate smaller real squares. The density and real source measure stay
unchanged; no auxiliary energy or change of variables is needed. -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- The actual Euclidean disc in the closed complex strip as a native
real measurable set, using the fixed real/complex source chart. -/
def relativeContinuationDisk (z : ℂ) (r : ℝ) : Set R2 :=
  Complex.equivRealProdCLM.symm ⁻¹' ball z r ∩ closedStrip

theorem relativeContinuationDisk_measurable (z : ℂ) (r : ℝ) :
    MeasurableSet (relativeContinuationDisk z r) :=
  (isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous).measurableSet.inter
    (isClosed_Icc.preimage continuous_snd).measurableSet

/-- A real square of half the radius lies inside the paper's Euclidean disc
with the same centre; this remains true after intersecting with the strip. -/
theorem relativeBall_half_subset_relativeContinuationDisk (z : ℂ) (r : ℝ) :
    relativeBall (L z) (r / 2) ⊆ relativeContinuationDisk z r := by
  intro q hq
  refine ⟨?_,hq.2⟩
  have h := EquationPassage.equivRealProdCLM_symm_mem_ball hq.1
  rwa [show 2 * (r / 2) = r by ring] at h

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Monotonicity in the original continuation density: the smaller square has
no more mass than the actual Euclidean disc in the fixed source chart. -/
theorem continuation_ball_mass_le_disk_mass
    (u : ContinuationStrip D lower upper input output) (z : ℂ) (r : ℝ) :
    (∫ q in relativeBall (L z) (r / 2), continuationDensity D u.map q) ≤
      ∫ q in relativeContinuationDisk z r, continuationDensity D u.map q := by
  let e := continuationDensity D u.map
  have hi : IntegrableOn e (relativeContinuationDisk z r) :=
    (continuationDensity_integrable_closed u).mono_set inter_subset_right
  have hp : 0 ≤ᵐ[volume.restrict (relativeContinuationDisk z r)] e := by
    apply (ae_restrict_iff' (relativeContinuationDisk_measurable z r)).2
    filter_upwards [closedStrip_ae_le_openStrip
      (S := relativeContinuationDisk z r) inter_subset_right] with q hq hqd
    exact u.density_nonneg (hq hqd)
  exact setIntegral_mono_set hi hp (Eventually.of_forall
    (relativeBall_half_subset_relativeContinuationDisk z r))

/-- The Euclidean disc small-energy hypothesis off the specified finite set
supplies the square small-energy premise at every original native point.
The threshold and the chosen subsequence are not altered. -/
theorem continuation_square_threshold_of_disk_threshold
    (u : ℕ → ContinuationStrip D lower upper input output) (Z : Finset ℂ) {δ : ℝ}
    (h : ∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeContinuationDisk z r, continuationDensity D (u n).map q) < δ) :
    ∀ q ∈ closedStrip \ ((Z.image L : Finset R2) : Set R2), ∃ ρ > 0, ∀ᶠ n in atTop,
      (∫ w in relativeBall q ρ, continuationDensity D (u n).map w) < δ := by
  classical
  intro q hq
  let z := Complex.equivRealProdCLM.symm q
  have he : L z = q := Complex.equivRealProdCLM.apply_symm_apply q
  have hz : z ∈ complexStrip \ (Z : Set ℂ) := by
    refine ⟨?_,?_⟩
    · change z.im ∈ Icc (0 : ℝ) 1
      have hqS : q.2 ∈ Icc (0 : ℝ) 1 := hq.1
      simpa only [z, Complex.equivRealProdCLM_symm_apply_im] using hqS
    · intro hzZ
      have hh : L z ∈ Z.image L := Finset.mem_image_of_mem L hzZ
      exact hq.2 (he ▸ hh)
  obtain ⟨r, hr, hR⟩ := h z hz
  refine ⟨r / 2,half_pos hr,hR.mono fun n hn ↦ ?_⟩
  have hh := (continuation_ball_mass_le_disk_mass (u n) z r).trans_lt hn
  rwa [he] at hh

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_ball_mass_le_disk_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_ball_mass_le_disk_mass

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_square_threshold_of_disk_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_square_threshold_of_disk_threshold
