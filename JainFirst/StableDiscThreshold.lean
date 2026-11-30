module

public import JainFirst.LagrangianBoundaryEnergy
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# The minimal-area stable disc

The area identity and the two lower bounds single out one disc component. Given convergence
on that component away from the nodes and vanishing image oscillation at its nodes, the
reparametrized sequence converges uniformly on the closed disc. The relative class identity
then reduces to the class of that component.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

/-- Under the stable component area identity at total area (2\pi), exactly one disc has area
(2\pi) and the other components have area zero. Positive disc areas are at least (2\pi),
and positive sphere areas are at least (4\pi). -/
theorem exists_single_disc_at_two_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hda : ∀ i, 0 < a i → 2 * Real.pi ≤ a i)
    (hsb : ∀ j, 0 < b j → 4 * Real.pi ≤ b j)
    (hE : (∑ i, a i) + ∑ j, b j = 2 * Real.pi) :
    ∃ i, a i = 2 * Real.pi ∧ (∀ j ≠ i, a j = 0) ∧ ∀ j, b j = 0 := by
  classical
  have hs : ∀ j, b j = 0 := by
    intro j
    by_contra hj
    have h := hsb j (lt_of_le_of_ne (hb j) (Ne.symm hj))
    have hj' := Finset.single_le_sum (f := b) (fun k _ ↦ hb k) (Finset.mem_univ j)
    linarith [Real.pi_pos, Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ ha k)]
  have hsum : ∑ i, a i = 2 * Real.pi := by simpa [hs] using hE
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! hh
    have hz (i : ι) : a i = 0 := le_antisymm (hh i) (ha i)
    simp [hz] at hsum
  have hEq : a i = 2 * Real.pi :=
    le_antisymm ((Finset.single_le_sum (f := a) (fun j _ ↦ ha j) (Finset.mem_univ i)).trans_eq
      hsum) (hda i hi)
  have hrest : ∑ j ∈ (Finset.univ.erase i), a j = 0 := by
    have h := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    linarith
  exact ⟨i, hEq, fun j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ha j)).1 hrest j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), hs⟩

private theorem closedDisc_subset_closure_sdiff_finset (Z : Finset ℂ) :
    closedBall (0 : ℂ) 1 ⊆ closure (closedBall 0 1 \ ↑Z) := by
  have hd : Dense (↑Z : Set ℂ)ᶜ := Z.finite_toSet.countable.dense_compl ℝ
  have hb : ball (0 : ℂ) 1 ⊆ closure (closedBall 0 1 \ (↑Z : Set ℂ)) := by
    intro x hx
    refine Metric.mem_closure_iff.2 (fun ε hε ↦ ?_)
    obtain ⟨w, hw, hwZ⟩ :=
      hd.inter_open_nonempty (ball x ε ∩ ball 0 1) (isOpen_ball.inter isOpen_ball)
        ⟨x, mem_ball_self hε, hx⟩
    exact ⟨w, ⟨ball_subset_closedBall hw.2, hwZ⟩, by simpa [dist_comm] using hw.1⟩
  calc
    closedBall (0 : ℂ) 1 = closure (ball (0 : ℂ) 1) := (closure_ball _ one_ne_zero).symm
    _ ⊆ _ := isClosed_closure.closure_subset_iff.2 hb

private theorem tendstoUniformlyOn_closedDisc_of_node_oscillation
    {M : Type*} [MetricSpace M] {f : ℕ → ℂ → M} {v : ℂ → M}
    {Z : Finset ℂ} (hZ : ↑Z ⊆ closedBall (0 : ℂ) 1)
    (hv : ContinuousOn v (closedBall 0 1))
    (hconv : TendstoLocallyUniformlyOn f v atTop (closedBall (0 : ℂ) 1 \ ↑Z))
    (hosc : ∀ z ∈ Z, ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : ℂ) 1 ∩ ball z r, ∀ y ∈ closedBall (0 : ℂ) 1 ∩ ball z r,
        dist (f n x) (f n y) < ε) :
    TendstoUniformlyOn f v atTop (closedBall (0 : ℂ) 1) := by
  classical
  let D := closedBall (0 : ℂ) 1
  refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
  have hlocal (z : Z) : ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ D ∩ ball (z : ℂ) r,
      dist (v x) (f n x) < ε := by
    have hzD : (z : ℂ) ∈ D := hZ z.property
    have hc := (hv z hzD).preimage_mem_nhdsWithin
      (ball_mem_nhds (v z) (by positivity : 0 < ε / 4))
    obtain ⟨t, ht, ht'⟩ := Metric.mem_nhdsWithin_iff.mp hc
    obtain ⟨s, hs, hosc'⟩ := hosc z z.property (ε / 4) (by positivity)
    let r := min t s
    have hr : 0 < r := lt_min ht hs
    obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp
      (closedDisc_subset_closure_sdiff_finset Z hzD) r hr
    have hwr : w ∈ ball (z : ℂ) r := by simpa only [mem_ball, dist_comm] using hwz
    have hwt : dist (v w) (v z) < ε / 4 := ht' ⟨ball_subset_ball (min_le_left _ _) hwr, hw.1⟩
    have hwconv := (hconv.tendsto_at hw).eventually (ball_mem_nhds (v w)
      (by positivity : 0 < ε / 4))
    refine ⟨r, hr, ?_⟩
    filter_upwards [hosc', hwconv] with n hn hn'
    intro x hx
    have hxt : dist (v x) (v z) < ε / 4 :=
      ht' ⟨ball_subset_ball (min_le_left _ _) hx.2, hx.1⟩
    have hws : w ∈ D ∩ ball (z : ℂ) s := ⟨hw.1, ball_subset_ball (min_le_right _ _) hwr⟩
    have hxs : x ∈ D ∩ ball (z : ℂ) s := ⟨hx.1, ball_subset_ball (min_le_right _ _) hx.2⟩
    have h₁ := dist_triangle (v x) (v z) (f n x)
    have h₂ := dist_triangle (v z) (v w) (f n x)
    have h₃ := dist_triangle (v w) (f n w) (f n x)
    rw [dist_comm (v z) (v w)] at h₂
    have h₄ : dist (v w) (f n w) < ε / 4 := by simpa only [mem_ball, dist_comm] using hn'
    linarith [hn w hws x hxs]
  choose r hr hlocal' using hlocal
  let U := ⋃ z : Z, ball (z : ℂ) (r z)
  have hK : IsCompact (D \ U) := (isCompact_closedBall 0 1).diff (isOpen_iUnion fun _ ↦
    isOpen_ball)
  have hKZ : D \ U ⊆ D \ ↑Z := fun x hx ↦ ⟨hx.1, fun h ↦ hx.2
    (mem_iUnion.2 ⟨⟨x, h⟩, mem_ball_self (hr ⟨x, h⟩)⟩)⟩
  have haway := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hconv.mono hKZ)
  filter_upwards [eventually_all.2 hlocal', Metric.tendstoUniformlyOn_iff.1 haway ε hε]
    with n hn hn'
  intro x hx
  by_cases hxU : x ∈ U
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hxU
    exact hn z x ⟨hx, hz⟩
  · exact hn' x ⟨hx, hxU⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The minimal-area conclusion from stable-limit data. The hypotheses supply the component
area and class identities, convergence after reparametrization off each component's nodes,
and a small-oscillation bound at the nodes of a disc carrying all the area.
A disc carrying all the area is (J_0)-holomorphic with the given boundary condition
and its relative class is eventually the class of the original subsequence. -/
theorem exists_single_disc_limit_at_two_pi_of_stable_data
    {ι κ B : Type*} [Fintype ι] [Fintype κ] [AddCommGroup B]
    (form : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    {L : Set M} {u : ℕ → ℂ → M} {d : ι → ℂ → M}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (cls : (ℂ → M) → B) (sClass : κ → B) (b : κ → ℝ)
    (ρ : ι → ℕ → ℂ → ℂ) (Z : ι → Finset ℂ)
    (hρ : ∀ i n, BijOn (ρ i n) (closedBall (0 : ℂ) 1) (closedBall 0 1) ∧
      ContinuousOn (ρ i n) (closedBall 0 1) ∧ MapsTo (ρ i n) (sphere 0 1) (sphere 0 1) ∧
      DifferentiableOn ℂ (ρ i n) (ball 0 1))
    (hZ : ∀ i, ↑(Z i) ⊆ closedBall (0 : ℂ) 1)
    (huE : ∀ n, ∫ z in closedBall (0 : ℂ) 1,
      boundaryAreaDensity form (u n) (closedBall 0 1) z = 2 * Real.pi) :
    let D := closedBall (0 : ℂ) 1
    let a i := ∫ z in D, boundaryAreaDensity form (d i) D z
    let hol i := ContMDiffOn 𝓘(ℝ, ℂ) I 3 (d i) D ∧ MapsTo (d i) (sphere 0 1) L ∧
      ∀ z ∈ D, mfderivWithin 𝓘(ℝ, ℂ) I (d i) D z Complex.I =
        J₀ (d i z) (mfderivWithin 𝓘(ℝ, ℂ) I (d i) D z (1 : ℂ))
    (∀ i, hol i) →
    (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i, (¬ ∃ x, EqOn (d i) (fun _ ↦ x) D) → 2 * Real.pi ≤ a i) →
    (∀ j, 0 < b j → 4 * Real.pi ≤ b j) →
    (∀ᶠ n in atTop, (∫ z in D, boundaryAreaDensity form (u (φ n)) D z) =
      (∑ i, a i) + ∑ j, b j) →
    (∀ i, a i = 0 → cls (d i) = 0) → (∀ j, b j = 0 → sClass j = 0) →
    (∀ᶠ n in atTop, cls (u (φ n)) = (∑ i, cls (d i)) + ∑ j, sClass j) →
    (∀ i, TendstoLocallyUniformlyOn (fun n ↦ u (φ n) ∘ ρ i n) (d i) atTop (D \ ↑(Z i))) →
    (∀ i, a i = 2 * Real.pi → ∀ z ∈ Z i, ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop,
      ∀ x ∈ D ∩ ball z r, ∀ y ∈ D ∩ ball z r,
        dist (u (φ n) (ρ i n x)) (u (φ n) (ρ i n y)) < ε) →
    ∃ i, StrictMono φ ∧ hol i ∧ a i = 2 * Real.pi ∧
      (¬ ∃ x, EqOn (d i) (fun _ ↦ x) D) ∧
      (∀ j ≠ i, a j = 0 ∧ ∃ x, EqOn (d j) (fun _ ↦ x) D) ∧ (∀ j, b j = 0) ∧
      (∀ n, BijOn (ρ i n) D D ∧ ContinuousOn (ρ i n) D ∧
        MapsTo (ρ i n) (sphere 0 1) (sphere 0 1) ∧ DifferentiableOn ℂ (ρ i n) (ball 0 1)) ∧
      TendstoUniformlyOn (fun n ↦ u (φ n) ∘ ρ i n) (d i) atTop D ∧
      ∀ᶠ n in atTop, cls (u (φ n)) = cls (d i) := by
  classical
  intro D a hol hhol ha hb hda hsb hE hzeroD hzeroS hclass hcv hosc
  obtain ⟨n, hn⟩ := hE.exists
  have hsum : (∑ i, a i) + ∑ j, b j = 2 * Real.pi := hn.symm.trans (huE (φ n))
  have hconst_zero (i : ι) (x : M) (hx : EqOn (d i) (fun _ ↦ x) D) : a i = 0 := by
    change (∫ z in D, boundaryAreaDensity form (d i) D z) = 0
    calc
      _ = ∫ z in D, (0 : ℝ) := setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ by
        simp only [boundaryAreaDensity, mfderivWithin_congr_of_mem hx hz, mfderivWithin_const,
          ContinuousLinearMap.comp_zero]
        exact SmoothBundleForm.eval₂_zero_left form (d i z) 0
      _ = _ := by simp
  have hpositive (i : ι) (hi : 0 < a i) : ¬ ∃ x, EqOn (d i) (fun _ ↦ x) D := by
    rintro ⟨x, hx⟩
    exact hi.ne' (hconst_zero i x hx)
  obtain ⟨i, hi, hD, hS⟩ := exists_single_disc_at_two_pi ha hb
    (fun j hj ↦ hda j (hpositive j hj)) hsb hsum
  have hp : 0 < 2 * Real.pi := by positivity
  have hc (j : ι) (hj : j ≠ i) : ∃ x, EqOn (d j) (fun _ ↦ x) D := by
    by_contra h
    exact hp.not_ge (by simpa only [hD j hj] using hda j h)
  refine ⟨i, hφ, hhol i, hi, hpositive i (hp.trans_eq hi.symm), fun j hj ↦ ⟨hD j hj, hc j hj⟩, hS,
    hρ i, ?_, ?_⟩
  · exact tendstoUniformlyOn_closedDisc_of_node_oscillation (hZ i) (hhol i).1.continuousOn
      (hcv i) (hosc i hi)
  · have hd : (∑ j, cls (d j)) = cls (d i) :=
      Finset.sum_eq_single i (fun j _ hj ↦ hzeroD j (hD j hj)) (by simp)
    have hs : (∑ j, sClass j) = 0 := by simp [fun j ↦ hzeroS j (hS j)]
    simpa only [hd, hs, add_zero] using hclass

end JainFirst
