module

public import JainFirst.StableExtractionArea
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Simultaneous subsequences and component area budgets

Finite successive extractions can always use a common subsequence when the conclusions
are preserved by further subsequences. For area accounting, disjoint subsets of the
original source give an upper bound on the sum of all component areas, by passing to
the sequence limit and then to the exhaustion limit. This proves the inequality without
assuming an exact area identity or a defect-measure certificate.

At the first positive disc area, an upper bound already suffices as soon as one
nonconstant disc component is found. General conservation of energy in necks is not
asserted here.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.StableExtraction

/-- Finitely many successive subsequence extractions can be made simultaneous.
Both extraction and preservation under a further subsequence are explicit premises. -/
theorem exists_common_subsequence {ι : Type*} (t : Finset ι)
    {P : ι → (ℕ → ℕ) → Prop}
    (hsub : ∀ i ∈ t, ∀ σ τ : ℕ → ℕ,
      StrictMono σ → StrictMono τ → P i σ → P i (σ ∘ τ))
    (hext : ∀ i ∈ t, ∀ σ : ℕ → ℕ,
      StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P i (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ t, P i σ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨σ, hσ, hP⟩ := ih
      (fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hext j (Finset.mem_insert_of_mem hj))
    obtain ⟨τ, hτ, hnew⟩ := hext i (Finset.mem_insert_self _ _) σ hσ
    refine ⟨σ ∘ τ, hσ.comp hτ, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hnew
    · exact hsub j (Finset.mem_insert_of_mem hj) σ τ hσ hτ (hP j hj)

/-- Areas of finitely many pairwise disjoint measurable source regions have sum
at most the original area. The regions may vary with the sequence index. -/
theorem sum_setIntegral_le_total_of_disjoint {ι : Type*} [Fintype ι]
    {e : ℂ → ℝ} {D : Set ℂ} (hD : MeasurableSet D) {S : ι → Set ℂ}
    (he : IntegrableOn e D) (hnonneg : ∀ z ∈ D, 0 ≤ e z)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : ∀ i, S i ⊆ D)
    (hdisj : Pairwise (Disjoint on S)) :
    (∑ i, ∫ z in S i, e z) ≤ ∫ z in D, e z := by
  classical
  rw [← integral_iUnion_fintype hS hdisj (fun i ↦ he.mono_set (hSD i))]
  apply setIntegral_mono_set he
  · exact ae_restrict_of_forall_mem hD hnonneg
  · exact Eventually.of_forall (iUnion_subset hSD)

/-- Passing to the sequence limit preserves the area upper bound for disjoint regions.
This is valid before any estimate of the neck area. -/
theorem sum_limits_le_total_of_disjoint_domains {ι : Type*} [Fintype ι]
    {e : ℕ → ℂ → ℝ} {D : Set ℂ} (hD : MeasurableSet D)
    {S : ι → ℕ → Set ℂ} {a : ι → ℝ} {A : ℝ}
    (he : ∀ n, IntegrableOn (e n) D) (hnonneg : ∀ n z, z ∈ D → 0 ≤ e n z)
    (hS : ∀ i n, MeasurableSet (S i n)) (hSD : ∀ i n, S i n ⊆ D)
    (hdisj : ∀ n, Pairwise (Disjoint on fun i ↦ S i n))
    (hA : Tendsto (fun n ↦ ∫ z in D, e n z) atTop (𝓝 A))
    (hlim : ∀ i, Tendsto (fun n ↦ ∫ z in S i n, e n z) atTop (𝓝 (a i))) :
    ∑ i, a i ≤ A := by
  classical
  have hle (n : ℕ) : (∑ i, ∫ z in S i n, e n z) ≤ ∫ z in D, e n z := by
    rw [← integral_iUnion_fintype (fun i ↦ hS i n) (hdisj n)
      (fun i ↦ (he n).mono_set (hSD i n))]
    exact setIntegral_mono_set (he n) (ae_restrict_of_forall_mem hD (hnonneg n))
      (Eventually.of_forall (iUnion_subset fun i ↦ hSD i n))
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun i _ ↦ hlim i) hA hle

/-- An exhaustion of each component and disjointness of the corresponding original
source regions bound the sum of complete component areas. The same subsequence is
used for every component and every exhaustion level. -/
theorem sum_component_areas_le_of_disjoint_exhaustions {ι : Type*} [Fintype ι]
    {e : ℕ → ℂ → ℝ} {D : Set ℂ} (hD : MeasurableSet D)
    {S : ι → ℕ → ℕ → Set ℂ} {a : ι → ℕ → ℝ} {b : ι → ℝ} {A : ℝ}
    (he : ∀ n, IntegrableOn (e n) D) (hnonneg : ∀ n z, z ∈ D → 0 ≤ e n z)
    (hS : ∀ i k n, MeasurableSet (S i k n)) (hSD : ∀ i k n, S i k n ⊆ D)
    (hdisj : ∀ k n, Pairwise (Disjoint on fun i ↦ S i k n))
    (hA : Tendsto (fun n ↦ ∫ z in D, e n z) atTop (𝓝 A))
    (hlim : ∀ i k, Tendsto (fun n ↦ ∫ z in S i k n, e n z) atTop (𝓝 (a i k)))
    (hexhaust : ∀ i, Tendsto (a i) atTop (𝓝 (b i))) :
    ∑ i, b i ≤ A := by
  classical
  have hbound (k : ℕ) : ∑ i, a i k ≤ A :=
    sum_limits_le_total_of_disjoint_domains hD he hnonneg
      (fun i ↦ hS i k) (fun i ↦ hSD i k) (hdisj k) hA (fun i ↦ hlim i k)
  exact le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hexhaust i)
    (Eventually.of_forall hbound)

/-- A positive cost bounds the number of extracted nonconstant components. -/
theorem card_mul_gap_le_area {ι : Type*} (t : Finset ι) {a : ι → ℝ} {δ A : ℝ}
    (hgap : ∀ i ∈ t, δ ≤ a i) (hbudget : ∑ i ∈ t, a i ≤ A) :
    t.card * δ ≤ A := by
  calc
    _ = ∑ _i ∈ t, δ := by simp
    _ ≤ ∑ i ∈ t, a i := Finset.sum_le_sum hgap
    _ ≤ A := hbudget

/-- At the minimal area, any component carrying at least that area exhausts the
entire budget and every other nonnegative component has zero area. -/
theorem full_area_and_zero_complement_of_budget {ι : Type*} [Fintype ι]
    {a : ι → ℝ} {A : ℝ} (hnonneg : ∀ i, 0 ≤ a i)
    (hbudget : ∑ i, a i ≤ A) {i : ι} (hmin : A ≤ a i) :
    a i = A ∧ (∑ j, a j) = A ∧ ∀ j, j ≠ i → a j = 0 := by
  classical
  have hiA : a i = A := le_antisymm
    ((Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)).trans hbudget) hmin
  have hsum : (∑ j, a j) = A := le_antisymm hbudget
    (hmin.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)))
  refine ⟨hiA, hsum, fun j hji ↦ le_antisymm ?_ (hnonneg j)⟩
  have hij : a i + a j ≤ ∑ k, a k := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({i, j} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)
      (fun k _ _ ↦ hnonneg k)
    simpa [Finset.sum_pair hji.symm] using hs
  linarith

/-- Compact-region area bounds give finite total area on a closed planar domain.
This applies both to the complete plane and to the closed half-plane. -/
theorem integrableOn_and_integral_le_of_compact_bounds
    {D : Set ℂ} (hD : IsClosed D) {g : ℂ → ℝ} {A : ℝ}
    (hg : ContinuousOn g D) (hnonneg : ∀ z ∈ D, 0 ≤ g z)
    (hbound : ∀ K, IsCompact K → K ⊆ D → (∫ z in K, g z) ≤ A) :
    IntegrableOn g D ∧ (∫ z in D, g z) ≤ A := by
  have hcover := aecover_closedBall (μ := volume.restrict D) (x := (0 : ℂ))
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  let K (n : ℕ) := closedBall (0 : ℂ) (n : ℝ) ∩ D
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_closedBall _ _).inter_right hD
  have hi (n : ℕ) : IntegrableOn g (closedBall (0 : ℂ) (n : ℝ)) (volume.restrict D) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall]
    exact (hg.mono inter_subset_right).integrableOn_compact (hK n)
  have hle (n : ℕ) :
      (∫ z in closedBall (0 : ℂ) (n : ℝ), g z ∂(volume.restrict D)) ≤ A := by
    rw [Measure.restrict_restrict measurableSet_closedBall]
    exact hbound _ (hK n) inter_subset_right
  have hInt : IntegrableOn g D := hcover.integrable_of_integral_bounded_of_nonneg_ae
    A hi (ae_restrict_of_forall_mem hD.measurableSet hnonneg) (Eventually.of_forall hle)
  exact ⟨hInt, le_of_tendsto (hcover.integral_tendsto_of_countably_generated hInt)
    (Eventually.of_forall hle)⟩

/-- Local area limits with uniformly bounded compact-region areas have finite total
area. No integrability of the limit over the complete rescaled source is assumed. -/
theorem integrableOn_and_integral_le_of_local_area_limits
    {D : Set ℂ} (hD : IsClosed D) {g : ℂ → ℝ} {e : ℕ → ℂ → ℝ} {A : ℝ}
    (hg : ContinuousOn g D) (hnonneg : ∀ z ∈ D, 0 ≤ g z)
    (hlim : ∀ K, IsCompact K → K ⊆ D →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    (hbound : ∀ K, IsCompact K → K ⊆ D → ∀ᶠ n in atTop, (∫ z in K, e n z) ≤ A) :
    IntegrableOn g D ∧ (∫ z in D, g z) ≤ A :=
  integrableOn_and_integral_le_of_compact_bounds hD hg hnonneg
    (fun K hK hKD ↦ le_of_tendsto (hlim K hK hKD) (hbound K hK hKD))

end JainFirst.StableExtraction
