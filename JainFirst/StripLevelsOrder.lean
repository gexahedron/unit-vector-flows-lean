module

public import JainFirst.StripCompactnessTranslation
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-!
# Ordered energy normalizations of strip levels

Nonnegative energy densities order their translation cuts. Several prescribed energy
fractions can therefore be normalized simultaneously, without an extraction premise.
The final estimate bounds the number of disjoint positive-energy windows by their
common energy cost. These statements do not assert the existence of geometric limits.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace JainFirst.StripCompactness

/-- Accumulated energy is monotone for a nonnegative integrable density. -/
theorem monotone_accumulated_energy {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ᵐ x, 0 ≤ f x) :
    Monotone (fun s ↦ ∫ x in Iic s, f x) := by
  intro a b hab
  exact setIntegral_mono_set (hf.integrableOn (s := Iic b))
    (ae_restrict_of_ae hpos) (Eventually.of_forall (Iic_subset_Iic.mpr hab))

/-- Different increasing energy labels force strictly ordered translation cuts. -/
theorem energy_cut_lt_of_lt {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ᵐ x, 0 ≤ f x) {a b η θ : ℝ}
    (ha : (∫ x in Iic a, f x) = η) (hb : (∫ x in Iic b, f x) = θ)
    (hηθ : η < θ) : a < b := by
  by_contra! h
  have hmono := monotone_accumulated_energy hf hpos h
  dsimp only at hmono
  rw [ha, hb] at hmono
  exact (not_le_of_gt hηθ) hmono

/-- All intermediate energies in an ordered finite family have simultaneously ordered
cuts. This is a choice of translations, not a compactness assertion. -/
theorem exists_ordered_energy_cuts {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ᵐ x, 0 ≤ f x) {N : ℕ} {η : Fin N → ℝ} (hη : StrictMono η)
    (hηpos : ∀ i, 0 < η i) (hηtotal : ∀ i, η i < ∫ x, f x) :
    ∃ cut : Fin N → ℝ, StrictMono cut ∧ ∀ i, (∫ x in Iic (cut i), f x) = η i := by
  choose cut hcut using fun i ↦ exists_accumulated_energy_cut hf (hηpos i) (hηtotal i)
  exact ⟨cut, fun i j hij ↦ energy_cut_lt_of_lt hf hpos (hcut i) (hcut j) (hη hij),
    hcut⟩

/-- A sequence of nonnegative densities has ordered cuts at any prescribed finite list
of increasing energy fractions. No convergence or uniform positive gap is assumed. -/
theorem exists_ordered_fraction_shifts {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Integrable (f n)) (hpos : ∀ n, ∀ᵐ x, 0 ≤ f n x)
    (henergy : ∀ n, 0 < ∫ x, f n x) {N : ℕ} {θ : Fin N → ℝ}
    (hθ : StrictMono θ) (hθpos : ∀ i, 0 < θ i) (hθone : ∀ i, θ i < 1) :
    ∃ shift : ℕ → Fin N → ℝ, (∀ n, StrictMono (shift n)) ∧
      ∀ n i, (∫ x in Iic (shift n i), f n x) = θ i * ∫ x, f n x := by
  have hlabel (n : ℕ) : StrictMono (fun i ↦ θ i * ∫ x, f n x) :=
    fun i j hij ↦ mul_lt_mul_of_pos_right (hθ hij) (henergy n)
  have h (n : ℕ) := exists_ordered_energy_cuts (hf n) (hpos n) (hlabel n)
    (fun i ↦ mul_pos (hθpos i) (henergy n))
    (fun i ↦ by simpa using mul_lt_mul_of_pos_right (hθone i) (henergy n))
  choose shift hshift hcut using h
  exact ⟨shift, hshift, hcut⟩

/-- The energy between two ordered cuts is the difference of their accumulated energies.
This uses a half-open window so it does not require endpoint conventions. -/
theorem integral_between_energy_cuts {f : ℝ → ℝ} (hf : Integrable f)
    {a b η θ : ℝ} (hab : a ≤ b) (ha : (∫ x in Iic a, f x) = η)
    (hb : (∫ x in Iic b, f x) = θ) :
    (∫ x in Ioc a b, f x) = θ - η := by
  rw [← intervalIntegral.integral_of_le hab, ← ha, ← hb]
  exact (intervalIntegral.integral_Iic_sub_Iic (hf.integrableOn (s := Iic a))
    (hf.integrableOn (s := Iic b))).symm

/-- On one strict subsequence every difference of finitely many translation parameters
either converges to a finite translation or escapes to one of the two ends. This is the
subsequence selection needed before identifying coincident and separated strip levels. -/
theorem exists_subseq_translation_differences {N : ℕ} (shift : ℕ → Fin N → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i j,
      (∃ d : ℝ, Tendsto (fun n ↦ shift (σ n) j - shift (σ n) i) atTop (𝓝 d)) ∨
      Tendsto (fun n ↦ shift (σ n) j - shift (σ n) i) atTop atTop ∨
      Tendsto (fun n ↦ shift (σ n) j - shift (σ n) i) atTop atBot := by
  obtain ⟨d, σ, hσ, hd⟩ := CompactSpace.tendsto_subseq
    (fun n (p : Fin N × Fin N) ↦ ((shift n p.2 - shift n p.1 : ℝ) : EReal))
  refine ⟨σ, hσ, fun i j ↦ ?_⟩
  have h := (tendsto_pi_nhds.1 hd) (i, j)
  by_cases htop : d (i, j) = ⊤
  · exact Or.inr (Or.inl (EReal.tendsto_coe_nhds_top_iff.1 (htop ▸ h)))
  by_cases hbot : d (i, j) = ⊥
  · exact Or.inr (Or.inr (EReal.tendsto_coe_nhds_bot_iff.1 (hbot ▸ h)))
  lift d (i, j) to ℝ using ⟨htop, hbot⟩ with r hr
  exact Or.inl ⟨r, EReal.tendsto_coe.1 h⟩

/-- A finite collection of energy contributions, each at least `δ`, has cardinality
bounded by its total budget. This supplies finite termination once the geometric
extraction has supplied disjoint contributions with a common positive gap. -/
theorem level_count_mul_gap_le {N : ℕ} {E : Fin N → ℝ} {δ A : ℝ}
    (hgap : ∀ i, δ ≤ E i) (hbudget : ∑ i, E i ≤ A) : (N : ℝ) * δ ≤ A := by
  calc
    (N : ℝ) * δ = ∑ _i : Fin N, δ := by simp
    _ ≤ ∑ i, E i := Finset.sum_le_sum fun i _ ↦ hgap i
    _ ≤ A := hbudget

end JainFirst.StripCompactness
