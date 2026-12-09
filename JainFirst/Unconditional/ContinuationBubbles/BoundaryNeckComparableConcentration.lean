module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualCompact

/-! An unbounded gradient on any fixed compact test window of a
comparable boundary chart gives genuinely smaller-scale concentration
even when the moving centres reach the exact original edge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem strict_subsequence_of_frequently_for_each
    {P : ℕ → ℕ → Prop} (hP : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k (σ k) := by
  choose m hgt h using fun k N ↦ frequently_atTop'.1 (hP k) N
  let σ : ℕ → ℕ := Nat.rec (m 0 0) (fun k n ↦ m (k+1) n)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ hgt (k+1) (σ k)
  exact ⟨σ,hσ,fun k ↦ Nat.rec (h 0 0) (fun k _ ↦ h (k+1) (σ k)) k⟩

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_comparable_smaller_area_concentration
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hLC : IsClosed (range j))
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {u : ℕ → ℂ → M} {U S : Set ℂ} (hU : IsOpen U)
    (hS : IsCompact S) (hSU : S ⊆ HP ∩ U) {O : ℕ → Set ℂ}
    (hOpen : ∀ n, IsOpen (O n))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ HP ∩ U → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I 3 (u n) (HP ∩ O n))
    (hConf : ∀ n, MapsTo (u n) (HP ∩ O n) K)
    (hTrace : ∀ n z, z ∈ O n → z.im = 0 → u n z ∈ range j)
    (hCR : ∀ n z, z ∈ HP ∩ O n →
      mfderivWithin IC I (u n) HP z Complex.I =
        J (u n z) (mfderivWithin IC I (u n) HP z (1 : ℂ)))
    (hBad : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ S, ‖fderivWithin ℝ (e ∘ u n) HP z‖ ≤ C) :
    ∃ δ > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (x : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ∈ S ∧ (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, HP ∩ closedBall (x n) (r n/2) ⊆ O (σ n) ∧
        δ ≤ ∫ z in HP ∩ closedBall (x n) (r n/2), boundaryAreaDensity form (u (σ n)) HP z) := by
  classical
  have hFre (k : ℕ) : ∃ᶠ n in atTop, ∃ z ∈ S, (k : ℝ)+1 < ‖fderivWithin ℝ (e ∘ u n) HP z‖ := by
    have h := not_eventually.mp (fun h ↦ hBad ⟨(k : ℝ)+1,h⟩)
    refine h.mono fun n hn ↦ ?_
    push Not at hn
    exact hn
  obtain ⟨σ,hσ,hData⟩ := strict_subsequence_of_frequently_for_each hFre
  choose x hx hxD using hData
  obtain ⟨q,hq,τ,hτ,hxlim⟩ := hS.tendsto_subseq hx
  let y := x ∘ τ
  let σ' := σ ∘ τ
  let D (n : ℕ) := ‖fderivWithin ℝ (e ∘ u (σ' n)) HP (y n)‖
  let r (n : ℕ) := (D n)⁻¹
  have hD : ∀ n, (τ n : ℝ) + 1 < D n := fun n ↦ hxD (τ n)
  have hDpos (n : ℕ) : 0 < D n := (by positivity : 0 < (τ n : ℝ)+1).trans (hD n)
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hDpos n)
  have hDlim : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (show (τ n : ℝ) ≤ D n by linarith only [hD n]))
      (tendsto_natCast_atTop_atTop.comp hτ.tendsto_atTop)
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hDlim
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hSU hq).2)
  let T := HP ∩ closedBall q (R/2)
  have hTU : T ⊆ HP ∩ U :=
    inter_subset_inter_right _ ((closedBall_subset_ball (by linarith)).trans hRU)
  have hT : IsCompact T := (isCompact_closedBall q (R/2)).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
  obtain ⟨δ,hδ,hGrad⟩ := exists_boundary_neck_small_scaled_gradient hω hJ hL hLC he heS hK one_pos
  refine ⟨δ,hδ,σ',q,y,r,hσ.comp hτ,hq,fun n ↦ hx (τ n),hxlim,hr,hrlim,?_⟩
  filter_upwards [(hσ.comp hτ).tendsto_atTop.eventually (hExhaust T hT hTU),
    hxlim.eventually (ball_mem_nhds q (by positivity : 0 < R/4)),
    hrlim.eventually (gt_mem_nhds (by positivity : 0 < R/4))] with n hTO hy hrSmall
  let B := HP ∩ closedBall (y n) (r n/2)
  have hBT : B ⊆ T := by
    intro t ht
    have ht' := mem_closedBall.1 ht.2
    exact ⟨ht.1,mem_closedBall.2 (by linarith [dist_triangle t (y n) q])⟩
  have hB := hBT.trans hTO
  refine ⟨hB,?_⟩
  by_contra! hsmall
  have hBc : IsCompact B := (isCompact_closedBall (y n) (r n/2)).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
  have hInt := boundary_neck_integrable_area (form := form) (hOpen _) (hSmooth _) hBc
    (fun t (ht : t ∈ B) ↦ ⟨ht.1,hB ht⟩)
  have hh := hGrad (hOpen _) (hSmooth _) (hCR _) (hTrace _) (hConf _) (hSU (hx (τ n))).1
    (hr n) hB hInt hsmall
  change r n * D n < 1 at hh
  rw [show r n * D n = 1 from inv_mul_cancel₀ (hDpos n).ne'] at hh
  exact (lt_irrefl _ hh)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_comparable_smaller_area_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_comparable_smaller_area_concentration
