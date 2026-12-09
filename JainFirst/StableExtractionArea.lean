module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Area remaining near the nodes of a full-area component

Compact subsets away from a finite set exhaust the area of an integrable disc density.
If the original areas converge to the area of this density, the area outside one such
compact subset is eventually arbitrarily small. In particular, no positive amount of
area can concentrate at any point, including boundary points.

This is the full-area case of the defect-measure bookkeeping used in
Pablo Suárez-Serrato's `gromov-genus0-compactness`, `Compactness/Defect.lean`.
The proofs here use the project's real area integrals and are independent of that
repository's analytic certificates. They do not assert existence of bubble components
or conservation of area in a general bubble tree.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.StableExtraction

local notation "𝔻" => closedBall (0 : ℂ) 1

/-- Removing shrinking neighbourhoods of finitely many points recovers the whole disc
integral. The points need not lie in the disc. -/
theorem tendsto_integral_sdiff_thickening (Z : Finset ℂ) {g : ℂ → ℝ}
    (hg : IntegrableOn g 𝔻) :
    Tendsto (fun n : ℕ ↦ ∫ z in 𝔻 \
      thickening (1 / ((n : ℝ) + 1)) (↑Z : Set ℂ), g z)
      atTop (𝓝 (∫ z in 𝔻, g z)) := by
  let K (n : ℕ) := 𝔻 \
    thickening (1 / ((n : ℝ) + 1)) (↑Z : Set ℂ)
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_closedBall _ _).diff isOpen_thickening
  have hmono : Monotone K := by
    intro n m hnm
    exact sdiff_subset_sdiff_right (thickening_mono (by gcongr) _)
  have hUnion : ⋃ n, K n = 𝔻 \ (↑Z : Set ℂ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hx⟩ := mem_iUnion.1 hx
      exact ⟨hx.1, fun h ↦ hx.2 (self_subset_thickening (by positivity) _ h)⟩
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hx.2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine mem_iUnion.2 ⟨n, hx.1, fun h ↦ ?_⟩
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 h
      exact hball (mem_ball.2 (dist_comm z x ▸ hxz.trans hn)) hz
  have heq : (∫ z in ⋃ n, K n, g z) = ∫ z in 𝔻, g z := by
    rw [hUnion]
    apply setIntegral_congr_set
    have hZ : ∀ᵐ z ∂volume, z ∉ (↑Z : Set ℂ) := ae_iff.2 (by
      simpa only [not_not, ofPred_mem_eq] using Z.finite_toSet.countable.measure_zero volume)
    exact hZ.mono fun _ hz ↦ and_iff_left hz
  rw [← heq]
  exact tendsto_setIntegral_of_monotone (fun n ↦ (hK n).measurableSet) hmono
    (hg.mono_set (by rw [hUnion]; exact sdiff_subset))

/-- If the limit density carries at least the limiting total area, a compact subset away
from the prescribed finite set carries all but an arbitrarily small amount of sequence
area, eventually. This conclusion does not assume a concentration cost at the finite set. -/
theorem exists_compact_residual_area_lt {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (Z : Finset ℂ) {A : ℝ} (he : ∀ n, IntegrableOn (e n) 𝔻)
    (hg : IntegrableOn g 𝔻)
    (hA : Tendsto (fun n ↦ ∫ z in 𝔻, e n z) atTop (𝓝 A))
    (hmin : A ≤ ∫ z in 𝔻, g z)
    (hlim : ∀ K, IsCompact K → K ⊆ 𝔻 \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ 𝔻 \ (↑Z : Set ℂ) ∧
      ∀ᶠ n in atTop, (∫ z in 𝔻 \ K, e n z) < ε := by
  let K (k : ℕ) := 𝔻 \
    thickening (1 / ((k : ℝ) + 1)) (↑Z : Set ℂ)
  have hK (k : ℕ) : IsCompact (K k) := (isCompact_closedBall _ _).diff isOpen_thickening
  have hKZ (k : ℕ) : K k ⊆ 𝔻 \ (↑Z : Set ℂ) :=
    sdiff_subset_sdiff_right (self_subset_thickening (by positivity) _)
  have hconv := tendsto_integral_sdiff_thickening Z hg
  obtain ⟨k, hk⟩ := (hconv.eventually
    (lt_mem_nhds (by linarith : A - ε / 2 < ∫ z in 𝔻, g z))).exists
  have hres : Tendsto (fun n ↦ ∫ z in 𝔻 \ K k, e n z) atTop
      (𝓝 (A - ∫ z in K k, g z)) := by
    simp_rw [setIntegral_sdiff (hK k).measurableSet (he _) sdiff_subset]
    exact hA.sub (hlim (K k) (hK k) (hKZ k))
  refine ⟨K k, hK k, hKZ k, hres.eventually (gt_mem_nhds ?_)⟩
  change A - ∫ z in K k, g z < ε
  change A - ε / 2 < ∫ z in K k, g z at hk
  linarith

/-- A full-area component leaves arbitrarily little area in some relative ball about
each source point. The radius is fixed before the eventual sequence index is chosen. -/
theorem eventually_small_relativeBall_area_of_full_area {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (Z : Finset ℂ) {A : ℝ} (he : ∀ n, IntegrableOn (e n) 𝔻)
    (hg : IntegrableOn g 𝔻)
    (hnonneg : ∀ n z, z ∈ 𝔻 → 0 ≤ e n z)
    (hA : Tendsto (fun n ↦ ∫ z in 𝔻, e n z) atTop (𝓝 A))
    (hmin : A ≤ ∫ z in 𝔻, g z)
    (hlim : ∀ K, IsCompact K → K ⊆ 𝔻 \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n in atTop, (∫ z in ball x r ∩ 𝔻, e n z) < ε := by
  classical
  obtain ⟨K, hK, hKZ, hsmall⟩ := exists_compact_residual_area_lt (insert x Z) he hg hA hmin
    (fun K hK hKZ ↦ hlim K hK (hKZ.trans
      (sdiff_subset_sdiff_right (by simp)))) hε
  have hxK : x ∉ K := fun hx ↦ (hKZ hx).2 (by simp)
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hxK
  refine ⟨r, hr, hsmall.mono fun n hn ↦ ?_⟩
  refine lt_of_le_of_lt (setIntegral_mono_set ((he n).mono_set sdiff_subset)
    (ae_restrict_of_forall_mem (measurableSet_closedBall.diff hK.measurableSet)
      (fun z hz ↦ hnonneg n z hz.1)) (Eventually.of_forall ?_)) hn
  exact fun z hz ↦ ⟨hz.2, hrK hz.1⟩

/-- Positive concentration is incompatible with compact-subset area convergence to a
full-area density. This also excludes concentration at points outside the prescribed nodes. -/
theorem not_concentration_of_full_area {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (Z : Finset ℂ) {A : ℝ} (he : ∀ n, IntegrableOn (e n) 𝔻)
    (hg : IntegrableOn g 𝔻)
    (hnonneg : ∀ n z, z ∈ 𝔻 → 0 ≤ e n z)
    (hA : Tendsto (fun n ↦ ∫ z in 𝔻, e n z) atTop (𝓝 A))
    (hmin : A ≤ ∫ z in 𝔻, g z)
    (hlim : ∀ K, IsCompact K → K ⊆ 𝔻 \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ z in ball x r ∩ 𝔻, e n z) := by
  intro hcost
  obtain ⟨r, hr, hsmall⟩ :=
    eventually_small_relativeBall_area_of_full_area Z he hg hnonneg hA hmin hlim x hδ
  obtain ⟨n, hn, hn'⟩ := (hsmall.and (hcost r hr)).exists
  exact hn.not_ge hn'

end JainFirst.StableExtraction
