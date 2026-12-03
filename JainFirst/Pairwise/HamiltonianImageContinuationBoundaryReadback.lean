module

public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryInterior
public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryEnergy

/-!
# One subsequence for the closed-edge value and positive-side C¹ readbacks

From actual exhaustions of boundary dilation windows, take a single value
subsequence, retain its fixed label on the edge, and use the autonomous
graph to upgrade that same subsequence to C¹ on the positive half-plane.
The window tails are discharged by the original scales tending to zero.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy (upperHalf)

local notation "R2" => ℝ × ℝ

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {input output : C(ChordInterval, M)} {L₀ L₁ : Set M}

local notation "I" => 𝓘(ℝ, E)

/-- From the literal selected boundary blow-up windows, extract the closed
half-plane value limit with its fixed label and obtain C¹ convergence on
the positive half-plane for the same subsequence. The native structure
freezes at the actual attaching source point. No edge derivative bound of
order two or compactification into a disc is asserted. -/
theorem exists_continuationBoundaryChart_subseq_C1_inside
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (a : M) (side : Bool) {s ε : ℕ → ℝ} {s₀ : ℝ} (hs₀ : Tendsto s atTop (𝓝 s₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {C : Set E} (hC : IsCompact C) (hCa : C ⊆ (extChartAt I a).target)
    (hL : IsClosed (if side then L₁ else L₀))
    (hwin : ∀ m : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ upperHalf ∩ ball 0 ((m : ℝ) + 2),
        let w := continuationBoundaryParam side (s n) (ε n) z
        stripMap (u n).map w ∈ (extChartAt I a).source ∧
        extChartAt I a (stripMap (u n).map w) ∈ C ∧
        ε n * ‖fderivWithin ℝ (extChartAt I a ∘ stripMap (u n).map) closedStrip w‖ ≤ B) :
    let U : Set R2 := {z | 0 < z.2}
    let f (n : ℕ) := extChartAt I a ∘ stripMap (u n).map ∘ continuationBoundaryParam side (s n) (ε n)
    ∃ (σ : ℕ → ℕ) (v : R2 → E), StrictMono σ ∧ ContinuousOn v upperHalf ∧
      MapsTo v upperHalf C ∧ TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) v atTop upperHalf ∧
      (∀ z : R2, z.2 = 0 → (extChartAt I a).symm (v z) ∈ (if side then L₁ else L₀)) ∧
      ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f (σ n))) (fderiv ℝ v) atTop U ∧
      ∀ z ∈ U, fderiv ℝ v z (0, 1) =
        TauCeti.Floer.almostComplexInChartAt I a D.targetStructure
          (continuationBoundaryCenter side s₀, v z) (fderiv ℝ v z (1, 0)) := by
  let U : Set R2 := {z | 0 < z.2}
  let A (n : ℕ) := continuationBoundaryParam side (s n) (ε n)
  let f (n : ℕ) := extChartAt I a ∘ stripMap (u n).map ∘ A n
  let W (m : ℕ) := ball (0 : R2) ((m : ℝ) + 2)
  let V (m : ℕ) := W m ∩ U
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hUH : U ⊆ upperHalf := by
    intro z hz
    change 0 ≤ z.2
    exact (show 0 < z.2 from hz).le
  have hV (m : ℕ) : IsOpen (V m) := isOpen_ball.inter hU
  have hevery (z : R2) (hz : z ∈ U) : ∃ m : ℕ, z ∈ V m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact ⟨m, mem_ball_zero_iff.2 (by linarith), hz⟩
  have hunion : (⋃ m : ℕ, V m) = U :=
    subset_antisymm (iUnion_subset fun _ ↦ inter_subset_right)
      (fun z hz ↦ mem_iUnion.2 (hevery z hz))
  obtain ⟨σ, v, hσ, hvc, hvC, hval, _, hlabel⟩ :=
    exists_continuationBoundaryChart_subseq u a side s hε hε₀ hC hCa hL hwin
  have hsmall : ∀ᶠ n in atTop, ε n ≤ 1 :=
    (hε₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hn ↦ hn.le
  have hlocal (m : ℕ) : ContDiffOn ℝ 1 v (V m) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f (σ n))) (fderiv ℝ v) atTop (V m) ∧
      ∀ z ∈ V m, fderiv ℝ v z (0, 1) =
        TauCeti.Floer.almostComplexInChartAt I a D.targetStructure
          (continuationBoundaryCenter side s₀, v z) (fderiv ℝ v z (1, 0)) := by
    obtain ⟨B, hB⟩ := hwin m
    have hstrip := eventually_mapsTo_continuationBoundaryParam side s hε hε₀ ((m : ℝ) + 2)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hσ.tendsto_atTop.eventually (hsmall.and (hstrip.and hB)))
    let k (n : ℕ) := σ (n + N)
    have hk : Tendsto k atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
    have hn (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    have hsub : V m ⊆ upperHalf ∩ W m := fun z hz ↦ ⟨hUH hz.2, hz.1⟩
    obtain ⟨hv, hfd, hEq⟩ := continuationBoundaryChart_C1_on_positive_window hω
      (fun n ↦ u (k n)) a side (hs₀.comp hk)
      (fun n ↦ hε (k n)) (fun n ↦ (hn n).1) (hε₀.comp hk) (hV m)
      (show V m ⊆ U from inter_subset_right)
      (fun n z hz ↦ (hn n).2.1 ⟨hUH hz.2, ball_subset_closedBall hz.1⟩)
      (fun n z hz ↦ ((hn n).2.2 z (hsub hz)).1)
      (fun K _ hKV ↦ ⟨B, fun n z hz ↦ ((hn n).2.2 z (hsub (hKV hz))).2.2⟩)
      (fun z hz ↦ hCa (hvC (hUH hz.2)))
      (fun z hz ↦ (hval.tendsto_at (hUH hz.2)).comp (tendsto_add_atTop_nat N))
    refine ⟨hv, ?_, hEq⟩
    intro V₀ hV₀ z hz
    obtain ⟨Q, hQ, hh⟩ := hfd V₀ hV₀ z hz
    refine ⟨Q, hQ, ?_⟩
    rw [← map_add_atTop_eq_nat N]
    exact hh
  refine ⟨σ, v, hσ, hvc, hvC, hval, hlabel, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨m, hm⟩ := hevery z hz
    exact (((hlocal m).1.contDiffAt ((hV m).mem_nhds hm)).contDiffWithinAt)
  · change TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f (σ n))) (fderiv ℝ v) atTop U
    rw [← hunion]
    exact tendstoLocallyUniformlyOn_iUnion hV (fun m ↦ (hlocal m).2.1)
  · intro z hz
    obtain ⟨m, hm⟩ := hevery z hz
    exact (hlocal m).2.2 z hm


omit [FiniteDimensional ℝ E] in
/-- If the actual unit-gradient normalization lands at a strictly positive
rescaled time, it survives the C¹ readback, yielding a nonconstant limit.
For a normalization on the real axis this does not assert nonconstancy. -/
theorem continuationBoundaryChart_nonconstant_of_interior_normalization
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (a : M) (side : Bool) (s ε : ℕ → ℝ) (σ : ℕ → ℕ) {v : R2 → E}
    (hv : ContDiffOn ℝ 1 v {z : R2 | 0 < z.2})
    (hD : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ
      (extChartAt I a ∘ stripMap (u (σ n)).map ∘ continuationBoundaryParam side (s (σ n)) (ε (σ n))))
      (fderiv ℝ v) atTop {z : R2 | 0 < z.2})
    {p : ℕ → R2} {p₀ : R2} (hp₀ : 0 < p₀.2) (hp : Tendsto p atTop (𝓝 p₀))
    (hmark : ∀ᶠ n in atTop, ‖fderiv ℝ
      (extChartAt I a ∘ stripMap (u (σ n)).map ∘ continuationBoundaryParam side (s (σ n)) (ε (σ n)))
      (p n)‖ = 1) :
    ‖fderiv ℝ v p₀‖ = 1 ∧ ∃ x ∈ upperHalf, ∃ y ∈ upperHalf, v x ≠ v y := by
  let U : Set R2 := {z | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hp₀U : p₀ ∈ U := hp₀
  have hpW : Tendsto p atTop (𝓝[U] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hp, hp.eventually (hU.mem_nhds hp₀U)⟩
  have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hp₀U hD ((hv.continuousOn_fderiv_of_isOpen hU le_rfl) p₀ hp₀U)
  have hn := (h.comp (tendsto_id.prodMk hpW)).norm
  have he : ‖fderiv ℝ v p₀‖ = 1 :=
    tendsto_nhds_unique hn (tendsto_const_nhds.congr' (hmark.mono fun _ hh ↦ hh.symm))
  refine ⟨he, ?_⟩
  by_contra! hconst
  have hUH : U ⊆ upperHalf := by
    intro z hz
    change 0 ≤ z.2
    exact (show 0 < z.2 from hz).le
  have hUevent : ∀ᶠ z in 𝓝 p₀, z ∈ U := hU.mem_nhds hp₀U
  have hEq : v =ᶠ[𝓝 p₀] (fun _ ↦ v p₀) :=
    hUevent.mono fun _ hz ↦ hconst _ (hUH hz) _ (hUH hp₀U)
  have hz : fderiv ℝ (fun _ : R2 ↦ v p₀) p₀ = 0 := by simp
  rw [hEq.fderiv_eq, hz, norm_zero] at he
  exact zero_ne_one he

end JainFirst.Floer
