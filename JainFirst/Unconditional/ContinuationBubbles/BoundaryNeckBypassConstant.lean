module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassGeometry
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell

/-! Old points may retain positive measured mass. If every compact
half-plane test avoiding those points is clean, all literal edge and
interior limits have the same value on one strict sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "HP" => boundaryHalfPlane
local notation "IC" => 𝓘(ℝ,ℂ)

theorem exists_common_boundary_neck_bypass_value
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hLC : IsClosed (range j))
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (F₀ : Finset ℂ) {x : ℂ} (hx : x ∈ HP \ (↑F₀ : Set ℂ)) (hxR : x.im = 0)
    {u : ℕ → ℂ → M} {O : ℕ → Set ℂ}
    (hOpen : ∀ n, IsOpen (O n))
    (hEx : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I 3 (u n) (HP ∩ O n))
    (hConf : ∀ n, MapsTo (u n) (HP ∩ O n) K)
    (hCR : ∀ n z, z ∈ HP ∩ O n → mfderivWithin IC I (u n) HP z Complex.I =
      J (u n z) (mfderivWithin IC I (u n) HP z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ O n → z.im = 0 → u n z ∈ range j)
    (hVoid : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in T,boundaryAreaDensity form (u n) HP z) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧ q ∈ K ∧ q ∈ range j ∧
      ∀ z ∈ HP \ (↑F₀ : Set ℂ), Tendsto (fun n ↦ u (σ n) z) atTop (𝓝 q) := by
  let C := HP \ (↑F₀ : Set ℂ)
  let g (n : ℕ) := e ∘ u n
  have hPH : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hFO : IsOpen ((↑F₀ : Set ℂ)ᶜ) := F₀.finite_toSet.isClosed.isOpen_compl
  have hDiff (T : Set ℂ) (hT : IsCompact T) (hTC : T ⊆ C) :
      ∀ᶠ n in atTop, ∀ z ∈ T, DifferentiableWithinAt ℝ (g n) HP z := by
    filter_upwards [hEx T hT hTC] with n hn z hz
    have hLocal : ContDiffOn ℝ 3 (g n) (HP ∩ O n) :=
      contMDiffOn_iff_contDiffOn.1 ((heS.of_le (by simp)).comp_contMDiffOn (hSmooth n))
    have hD := hLocal.differentiableOn (by norm_num) z ⟨(hTC hz).1,hn hz⟩
    exact hD.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hOpen n).mem_nhds (hn hz))))
  have hGrad (T : Set ℂ) (hT : IsCompact T) (hTC : T ⊆ C) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ z ∈ T, ‖fderivWithin ℝ (g n) HP z‖ ≤ η := by
    obtain ⟨r,hr,hrC⟩ := hT.exists_cthickening_subset_open hFO (fun z hz ↦ (hTC hz).2)
    let B := HP ∩ cthickening r T
    have hB : IsCompact B := hT.cthickening.inter_left hPH
    have hBC : B ⊆ C := fun z hz ↦ ⟨hz.1,hrC hz.2⟩
    obtain ⟨δ,hδ,hSmall⟩ := exists_boundary_neck_small_scaled_gradient hω hJ hL hLC he heS hK
      (η := r*η) (mul_pos hr hη)
    filter_upwards [hEx B hB hBC,(hVoid B hB hBC).eventually (gt_mem_nhds hδ)] with n hn hMass z hz
    let Q := HP ∩ closedBall z (r/2)
    have hQB : Q ⊆ B := inter_subset_inter_right _
      ((closedBall_subset_closedBall (by linarith : r/2 ≤ r)).trans (closedBall_subset_cthickening hz r))
    have hBI := boundary_neck_integrable_area (form := form) (hOpen n) (hSmooth n) hB
      (fun z hz ↦ ⟨hz.1,hn hz⟩)
    have hBQ : (∫ z in Q,boundaryAreaDensity form (u n) HP z) ≤
        ∫ z in B,boundaryAreaDensity form (u n) HP z :=
      setIntegral_mono_set hBI (ae_restrict_of_forall_mem hB.measurableSet
        (fun z hz ↦ boundary_neck_area_nonneg hJ (hCR _ _ ⟨hz.1,hn hz⟩))) hQB.eventuallySubset
    have hh := hSmall (hOpen n) (hSmooth n) (hCR n) (hTrace n) (hConf n)
      (hTC hz).1 hr (hQB.trans hn) (hBI.mono_set hQB) (hBQ.trans_lt hMass)
    by_contra! hBad
    have hPos := mul_pos hr (sub_pos.mpr hBad)
    nlinarith only [hh,hPos]
  have hD (y : ℂ) (hy : y ∈ C) :
      Tendsto (fun n ↦ dist (g n x) (g n y)) atTop (𝓝 0) := by
    obtain ⟨S,hS,hSConn,hSP,hxS,hyS,r,hr,hRel⟩ := exists_compact_boundary_neck_bypass F₀ hx hy
    have hT : IsCompact (HP ∩ cthickening r S) := hS.cthickening.inter_left hPH
    exact tendsto_dist_zero_of_small_within_derivative_on_boundary_corridor hSConn hSP hxS hyS hr
      (hDiff _ hT hRel) (hGrad _ hT hRel)
  have hxO : ∀ᶠ n in atTop, x ∈ O n :=
    (hEx {x} isCompact_singleton (singleton_subset_iff.2 hx)).mono fun n hn ↦ hn (mem_singleton x)
  have hxK : ∀ᶠ n in atTop, u n x ∈ K := hxO.mono fun n hn ↦ hConf n ⟨hx.1,hn⟩
  obtain ⟨q,hq,σ,hσ,hqX⟩ := hK.tendsto_subseq' hxK.frequently
  have hqL : q ∈ range j := hLC.mem_of_tendsto hqX
    ((hσ.tendsto_atTop.eventually hxO).mono fun n hn ↦ hTrace (σ n) x hn hxR)
  have hX : Tendsto (fun n ↦ g (σ n) x) atTop (𝓝 (e q)) :=
    (he.continuous.tendsto q).comp hqX
  refine ⟨σ,q,hσ,hq,hqL,fun y hy ↦ he.isInducing.tendsto_nhds_iff.2 ?_⟩
  change Tendsto (fun n ↦ g (σ n) y) atTop (𝓝 (e q))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [((hD y hy).comp hσ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hδ)),
    hX.eventually (ball_mem_nhds _ (half_pos hδ))] with n hn hn'
  change dist (g (σ n) x) (g (σ n) y) < δ/2 at hn
  change dist (g (σ n) x) (e q) < δ/2 at hn'
  linarith [dist_triangle (g (σ n) y) (g (σ n) x) (e q),dist_comm (g (σ n) x) (g (σ n) y)]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_boundary_neck_bypass_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_boundary_neck_bypass_value
