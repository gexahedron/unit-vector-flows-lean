module

public import JainFirst.StripBubbleAccounting
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Finite

/-! # Exhausting the actual energy of a filled strip away from its nodes -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

/-- A closed strip rectangle with the open neighborhoods of its proposed
concentration points removed. -/
@[expose]
def stripProfileCore (Z : Finset ℂ) (R r : ℝ) : Set ℂ :=
  complexStrip ∩ {z | |z.re| ≤ R} ∩ {z | ∀ w ∈ Z, r ≤ dist z w}

theorem isCompact_stripProfileCore (Z : Finset ℂ) (R r : ℝ) :
    IsCompact (stripProfileCore Z R r) := by
  have hZ : IsClosed {z : ℂ | ∀ w ∈ Z, r ≤ dist z w} := by
    have he : {z : ℂ | ∀ w ∈ Z, r ≤ dist z w} =
        ⋂ w : ℂ, ⋂ _ : w ∈ Z, {z : ℂ | r ≤ dist z w} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  apply (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset
    ((isClosed_complexStrip.inter (isClosed_le continuous_re.abs continuous_const)).inter hZ)
  intro z hz
  have hi : z.im ∈ Icc (0 : ℝ) 1 := hz.1.1
  have hR : |z.re| ≤ R := hz.1.2
  exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add hR (by simpa only [abs_of_nonneg hi.1] using hi.2)))

theorem stripProfileCore_subset_punctured {Z : Finset ℂ} {R r : ℝ} (hr : 0 < r) :
    stripProfileCore Z R r ⊆ complexStrip \ (Z : Set ℂ) := by
  intro z hz
  refine ⟨hz.1.1, fun h ↦ hr.not_ge ?_⟩
  simpa only [dist_self] using hz.2 z h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Widening the true closed strip window and deleting shrinking balls at a
fixed finite set of nodes exhausts the whole energy of the smooth filled strip. -/
theorem tendsto_stripProfileCore_energy (u : Floer.Strip D input output) (Z : Finset ℂ)
    {R r : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in stripProfileCore Z (R n) (r n), u.complexDensity z)
      atTop (𝓝 u.energy) := by
  let K (n : ℕ) := stripProfileCore Z (R n) (r n)
  have hK (n : ℕ) : MeasurableSet (K n) := (isCompact_stripProfileCore _ _ _).measurableSet
  have hfit (z : ℂ) (hz : z ∉ Z) (hs : z ∈ complexStrip) : ∀ᶠ n in atTop, z ∈ K n := by
    have hp : ∀ᶠ n in atTop, ∀ w ∈ Z, r n ≤ dist z w :=
      (eventually_all_finset Z).2 fun w hw ↦ by
        have hpos : 0 < dist z w := dist_pos.2 (fun he ↦ hz (he.symm ▸ hw))
        exact (hr.eventually (gt_mem_nhds hpos)).mono fun _ h ↦ h.le
    filter_upwards [hR.eventually_ge_atTop |z.re|, hp] with n hn hd
    exact ⟨⟨hs, hn⟩, hd⟩
  have hpoint : ∀ᵐ z, Tendsto (fun n ↦ (K n).indicator u.complexDensity z)
      atTop (𝓝 (u.complexDensity z)) := by
    filter_upwards [Z.finite_toSet.countable.ae_notMem (volume : Measure ℂ)] with z hz
    by_cases hs : z ∈ complexStrip
    · exact tendsto_const_nhds.congr' ((hfit z hz hs).mono fun n hn ↦
        (indicator_of_mem hn u.complexDensity).symm)
    have hzero : u.complexDensity z = 0 := by
      unfold Floer.Strip.complexDensity
      apply indicator_of_notMem
      intro h
      apply hs
      exact Ioo_subset_Icc_self h
    exact tendsto_const_nhds.congr fun n ↦
      hzero.trans (indicator_of_notMem (fun hn : z ∈ K n ↦ hs hn.1.1) u.complexDensity).symm
  have hnorm (n : ℕ) : ∀ᵐ z, ‖(K n).indicator u.complexDensity z‖ ≤ ‖u.complexDensity z‖ :=
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ K n <;> simp [hz]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z : ℂ ↦ ‖u.complexDensity z‖)
    (Eventually.of_forall fun n ↦ (u.integrable_complexDensity.indicator (hK n)).aestronglyMeasurable)
    (Eventually.of_forall hnorm) u.integrable_complexDensity.norm hpoint
  simpa only [integral_indicator (hK _), u.integral_complexDensity] using ht

end JainFirst.StripCompactness
