module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableCharge
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableConcentration
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFilledJets

/-! Comparable-scale extraction on the original boundary graph.
Either the rescaled derivatives produce genuine smaller-scale
concentration away from the retained finite points, or a positive
retained compact charge gives a nonconstant filled limiting disc. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

/-- The comparable-scale bubble is not inferred from a fixed-relative
charge by declaring that charge to be on a smaller scale. The first case
constructs a genuinely vanishing relative radius; the second retains the
original comparable scale and uses both real and interior finite fillings. -/
theorem comparable_boundary_charge_extracts_smaller_or_disc
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hClosed : IsClosed (range j))
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {Z : Set ℂ} (hZ : Z.Finite) (hZP : Z ⊆ HP)
    {u : ℕ → ℂ → M} {O : ℕ → Set ℂ} (hOpen : ∀ n, IsOpen (O n))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ Z → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I ∞ (u n) (HP ∩ O n))
    (hConf : ∀ n, MapsTo (u n) (HP ∩ O n) K)
    (hCR : ∀ n z, z ∈ HP ∩ O n → mfderivWithin IC I (u n) HP z Complex.I =
      J (u n z) (mfderivWithin IC I (u n) HP z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ O n → z.im = 0 → u n z ∈ range j)
    {a : ℕ → ℂ → ℝ} {B : ℝ}
    (ha : ∀ n, IntegrableOn (a n) HP)
    (ha₀ : ∀ n, 0 ≤ᵐ[volume.restrict HP] a n)
    (hB : ∀ᶠ n in atTop, (∫ z in HP,a n z) ≤ B)
    (hRead : ∀ n, EqOn (a n) (boundaryAreaDensity form (u n) HP) (HP ∩ O n))
    {Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ HP \ Z)
    {δ : ℝ} (hδ : 0 < δ) (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q,a n z) :
    (∃ ε > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (x : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ∈ HP \ Z ∧ (∀ n, x n ∈ HP \ Z) ∧ Tendsto x atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, HP ∩ closedBall (x n) (r n/2) ⊆ O (σ n) ∧
        ε ≤ ∫ z in HP ∩ closedBall (x n) (r n/2),a (σ n) z) ∨
    (∃ (σ : ℕ → ℕ) (w : ℂ → M) (d : Floer.HolomorphicDisc I (range j) J),
      StrictMono σ ∧ ContMDiffOn IC I ∞ w HP ∧ MapsTo w HP K ∧
      (∀ z ∈ HP, mfderivWithin IC I w HP z Complex.I =
        J (w z) (mfderivWithin IC I w HP z (1 : ℂ))) ∧
      (∀ z, z.im = 0 → w z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ w) atTop (HP \ Z) ∧
      (∀ z ∈ HP, d.val ((z-Complex.I)/(z+Complex.I)) = w z) ∧
      d.val.Nonconstant ∧ δ ≤ d.val.area form ∧ d.val.area form ≤ B ∧
      MapsTo d.val (closedBall 0 1) K ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u (σ n)) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ w) HP) atTop
        ((HP \ Z) ∩ w ⁻¹' (extChartAt I p).source)) ∧
      IntegrableOn (boundaryAreaDensity form w HP) HP ∧
      d.val.area form = ∫ z in HP,boundaryAreaDensity form w HP z) := by
  have hU : IsOpen Zᶜ := hZ.isClosed.isOpen_compl
  have hS : HP ∩ Zᶜ = HP \ Z := (Set.sdiff_eq _ _).symm
  by_cases hGrad : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ Z → ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ T, ‖fderivWithin ℝ (e ∘ u n) HP z‖ ≤ C
  · right
    have hEx' (T : Set ℂ) (hT : IsCompact T) (hTS : T ⊆ HP ∩ Zᶜ) := hExhaust T hT (hS ▸ hTS)
    have hG' (T : Set ℂ) (hT : IsCompact T) (hTS : T ⊆ HP ∩ Zᶜ) := hGrad T hT (hS ▸ hTS)
    obtain ⟨σ,v,hσ,hvC,hvK,hVal⟩ :=
      exists_boundary_comparable_value_limit_of_local_gradient_bounds he.isEmbedding he.contMDiff hK
        hU hOpen hEx' (fun n ↦ (hSmooth n).of_le (by simp)) hConf hG'
    have hLoc (x : ℂ) (hx : x ∈ HP ∩ Zᶜ) :
        ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ HP ∩ V ⊆ HP ∩ Zᶜ ∧
          ∃ C : ℝ, ∀ᶠ n in atTop, ContMDiffOn IC I ∞ (u (σ n)) (HP ∩ V) ∧
            (∀ z ∈ HP ∩ V, mfderivWithin IC I (u (σ n)) HP z Complex.I =
              J (u (σ n) z) (mfderivWithin IC I (u (σ n)) HP z (1 : ℂ))) ∧
            (∀ z ∈ HP ∩ V, ‖fderivWithin ℝ (e ∘ u (σ n)) HP z‖ ≤ C) ∧
            (∀ z ∈ V, z.im = 0 → u (σ n) z ∈ range j) := by
      obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx.2)
      let T := HP ∩ closedBall x (r/2)
      have hT : IsCompact T := (isCompact_closedBall x (r/2)).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
      have hTU : T ⊆ HP ∩ Zᶜ :=
        inter_subset_inter_right _ ((closedBall_subset_ball (by linarith)).trans hrU)
      let V := ball x (r/2)
      have hVT : HP ∩ V ⊆ T := inter_subset_inter_right _ ball_subset_closedBall
      obtain ⟨C,hC⟩ := hG' T hT hTU
      refine ⟨V,isOpen_ball,mem_ball_self (by positivity),hVT.trans hTU,C,?_⟩
      filter_upwards [hσ.tendsto_atTop.eventually (hEx' T hT hTU),hσ.tendsto_atTop.eventually hC] with n hn hb
      have hIncl : HP ∩ V ⊆ HP ∩ O (σ n) := fun z hz ↦ ⟨hz.1,hn (hVT hz)⟩
      exact ⟨(hSmooth _).mono hIncl,fun z hz ↦ hCR _ z (hIncl hz),fun z hz ↦ hb z (hVT hz),
        fun z hz hi ↦ hTrace _ z (hIncl ⟨hi.ge,hz⟩).2 hi⟩
    obtain ⟨hV,hEq,hL',hDer,hJets⟩ :=
      boundary_comparable_locallyUniform_upgrade hJ hL hClosed he.isEmbedding he.isImmersion
        hU hvC hVal hLoc
    have hDensity := boundary_comparable_density_converges (form := form) he.isEmbedding he.isImmersion
      hU hV hVal hDer (fun x hx ↦ by
        obtain ⟨V,hV,hxV,_hSub,C,hC⟩ := hLoc x hx
        exact ⟨V,hV,hxV,hC.mono fun _ hn ↦ hn.1.of_le (by simp)⟩)
    have hRead' (z : ℂ) (hz : z ∈ HP \ Z) :
        ∀ᶠ n in atTop,a (σ n) z = boundaryAreaDensity form (u (σ n)) HP z := by
      refine (hσ.tendsto_atTop.eventually
        (hExhaust {z} isCompact_singleton (singleton_subset_iff.2 hz))).mono fun n hn ↦ ?_
      exact hRead _ ⟨hz.1,hn (mem_singleton _)⟩
    obtain ⟨hInt,hMass⟩ := boundary_comparable_finite_area_of_budget hJ hZ
      (hS ▸ hV) (hS ▸ hEq) (hS ▸ hDensity)
      (fun n ↦ ha (σ n)) (fun n ↦ ha₀ (σ n)) (hσ.tendsto_atTop.eventually hB) hRead'
    have hCompCharge := boundary_comparable_compact_charge_of_density_limit
      hZ (hS ▸ hV) (hS ▸ hDensity) hQ hQS (fun n ↦ ha (σ n))
      ((hσ.tendsto_atTop.eventually (hExhaust Q hQ hQS)).mono
        fun n hn z hz ↦ hRead _ ⟨(hQS hz).1,hn hz⟩) (hσ.tendsto_atTop.eventually hCharge)
    have hvTrace (z : ℂ) (hz : z ∉ Z) (hi : z.im = 0) : v z ∈ range j := hL' z hz hi
    obtain ⟨w,hwv,hW,hwK,hwL,hwCR,hwInt,hwAE⟩ :=
      exists_fill_finite_comparable_halfPlane hω hJ hL hClosed he hK hZ hZP
        (hS ▸ hV) (hS ▸ hvK) hvTrace (hS ▸ hEq) hInt
    have hAreaEq : (∫ z in HP,boundaryAreaDensity form w HP z) =
        ∫ z in HP,boundaryAreaDensity form v HP z := integral_congr_ae hwAE
    have hCharge' : δ ≤ ∫ z in HP,boundaryAreaDensity form w HP z := by
      have hEqQ := integral_congr_ae (hwAE.filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hQS.trans sdiff_subset))))
      refine hCompCharge.trans ?_
      rw [← hEqQ]
      exact setIntegral_mono_set hwInt
        (ae_restrict_of_forall_mem (isClosed_le continuous_const Complex.continuous_im).measurableSet
          (fun z hz ↦ boundary_neck_area_nonneg hJ (hwCR z hz)))
        (hQS.trans sdiff_subset).eventuallySubset
    obtain ⟨d,hd,harea,hn,hDK⟩ := CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined
       he hK hClosed hω.isNondegenerate hω.isClosed hJ hL hW hwCR hwL hwInt hwK
    exact ⟨σ,w,d,hσ,hW,hwK,hwCR,hwL,(hS ▸ hVal).congr_right (fun z hz ↦ congrArg e (hwv hz).symm),hd,
      hn (charged_halfPlane_nonconstant hδ hCharge'),harea ▸ hCharge',harea ▸ hAreaEq ▸ hMass,hDK,
      tendsto_boundary_comparable_filled_jets hZ hwv (fun p k ↦ hS ▸ hJets p k),hwInt,harea⟩
  · left
    push Not at hGrad
    obtain ⟨T,hT,hTS,hBad⟩ := hGrad
    obtain ⟨ε,hε,σ,q,x,r,hσ,hq,hx,hlim,hr,hr₀,hCharge'⟩ :=
      exists_boundary_comparable_smaller_area_concentration hω hJ hL hClosed he.isEmbedding he.contMDiff hK
        hU hT (hS.symm ▸ hTS) hOpen (fun T hT hTS ↦ hExhaust T hT (hS ▸ hTS))
        (fun n ↦ (hSmooth n).of_le (by simp)) hConf hTrace hCR (by
          rintro ⟨C,hC⟩
          exact hBad C (hC.mono fun n hn ⟨z,hz,hlt⟩ ↦ (not_lt_of_ge (hn z hz)) hlt))
    refine ⟨ε,hε,σ,q,x,r,hσ,hTS hq,fun n ↦ hTS (hx n),hlim,hr,hr₀,?_⟩
    filter_upwards [hCharge'] with n hn
    refine ⟨hn.1,?_⟩
    have hb : MeasurableSet (HP ∩ closedBall (x n) (r n/2)) :=
      (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_closedBall
    have hEqMass := setIntegral_congr_fun (μ := volume) hb
      (fun z hz ↦ hRead _ ⟨hz.1,hn.1 hz⟩)
    rw [hEqMass]
    exact hn.2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_boundary_charge_extracts_smaller_or_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_boundary_charge_extracts_smaller_or_disc
