module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
public import JainFirst.StableExtraction2Area

/-! If ambient derivatives are not locally eventually bounded at the
comparable neck scale, then a genuine positive area concentrates on
balls whose radii at that scale tend to zero. The compact test window
can lie in any open domain, in particular away from the collapsed origin. -/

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

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)

/-- The unbounded derivative branch on any fixed compact test window gives
a strict subsequence, a convergent sequence of centres in that window,
and positive true area on shrinking balls. Local compact confinement and
the actual equation are the only analytical premises. -/
theorem exists_interior_comparable_smaller_area_concentration
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {u : ℕ → ℂ → M} {U S : Set ℂ} (hU : IsOpen U)
    (hS : IsCompact S) (hSU : S ⊆ U) {O : ℕ → Set ℂ}
    (hOpen : ∀ n, IsOpen (O n))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ U → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I 3 (u n) (O n))
    (hConf : ∀ n, MapsTo (u n) (O n) K)
    (hCR : ∀ n z, z ∈ O n →
      mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ)))
    (hBad : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ S, ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ δ > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (x : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ∈ S ∧ (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, closedBall (x n) (r n) ⊆ O (σ n) ∧
        δ ≤ ∫ z in ball (x n) (r n), boundaryAreaDensity form (u (σ n)) univ z) := by
  classical
  have hFre (k : ℕ) : ∃ᶠ n in atTop, ∃ z ∈ S, (k : ℝ)+1 < ‖fderiv ℝ (e ∘ u n) z‖ := by
    have h := not_eventually.mp (fun h ↦ hBad ⟨(k : ℝ)+1,h⟩)
    refine h.mono fun n hn ↦ ?_
    push Not at hn
    exact hn
  obtain ⟨σ,hσ,hData⟩ := strict_subsequence_of_frequently_for_each hFre
  choose x hx hxD using hData
  obtain ⟨q,hq,τ,hτ,hxlim⟩ := hS.tendsto_subseq hx
  let y := x ∘ τ
  let σ' := σ ∘ τ
  let D (n : ℕ) := ‖fderiv ℝ (e ∘ u (σ' n)) (y n)‖
  let r (n : ℕ) := (D n)⁻¹
  have hD : ∀ n, (τ n : ℝ) + 1 < D n := fun n ↦ hxD (τ n)
  have hDpos (n : ℕ) : 0 < D n := (by positivity : 0 < (τ n : ℝ)+1).trans (hD n)
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hDpos n)
  have hDlim : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change (τ n : ℝ) ≤ D n; linarith [hD n])
      (tendsto_natCast_atTop_atTop.comp hτ.tendsto_atTop)
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hDlim
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hSU hq))
  let T := closedBall q (R/2)
  have hTU : T ⊆ U := (closedBall_subset_ball (by linarith)).trans hRU
  obtain ⟨δ,hδ,hGrad⟩ := exists_interior_small_scaled_gradient hJ he heS hK one_pos
  refine ⟨δ,hδ,σ',q,y,r,hσ.comp hτ,hq,fun n ↦ hx (τ n),hxlim,hr,hrlim,?_⟩
  filter_upwards [(hσ.comp hτ).tendsto_atTop.eventually (hExhaust T (isCompact_closedBall _ _) hTU),
    hxlim.eventually (ball_mem_nhds q (by positivity : 0 < R/4)),
    hrlim.eventually (gt_mem_nhds (by positivity : 0 < R/4))] with n hTO hy hrSmall
  have hB : closedBall (y n) (r n) ⊆ O (σ' n) := by
    intro t ht
    apply hTO
    rw [mem_closedBall] at ht
    change dist t q ≤ R/2
    linarith [dist_triangle t (y n) q]
  refine ⟨hB,?_⟩
  by_contra! hsmall
  have hIntb : IntegrableOn (boundaryAreaDensity form (u (σ' n)) univ) (closedBall (y n) (r n)) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form (hOpen _).uniqueDiffOn
      ((hSmooth _).of_le (by norm_num))).mono hB).congr ?_
    intro t ht
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds ((hOpen _).mem_nhds (hB ht))]
  have hh := hGrad (hOpen _) (hSmooth _) (hCR _) (hConf _) (hr n) hB
    (hIntb.mono_set ball_subset_closedBall) hsmall
  change r n * D n < 1 at hh
  rw [show r n * D n = 1 from inv_mul_cancel₀ (hDpos n).ne'] at hh
  exact (lt_irrefl _ hh)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_smaller_area_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_smaller_area_concentration
