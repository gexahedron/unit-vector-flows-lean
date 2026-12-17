module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ComplexFlow
public import JainFirst.Unconditional.EquationPassage.Upgrade
public import JainFirst.Unconditional.EquationPassage.TimeMap
import all JainFirst.StripCompactnessRescaling

/-! Smooth limits of compact escaping endpoints, with the exact Hamiltonian reinstated. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Floer.V4 StripCompactness EquationPassage

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {P : StripData form}
  {hform : form.IsNondegenerate} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "Sr" => realUnpunctured
local notation "Sc" => complexUnpunctured

/-- Compact endpoints with the original, possibly nonzero Hamiltonian. -/
theorem compact_escaping_end_limit {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hω : form.IsSymplectic)
    {K : Set M} (hK : IsCompact K)
    {δ C : ℝ} (hEstimate : LocalGradientEstimate P e (range j₀) (range j₁) K δ C)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (A : ℕ → Set ℝ)
    (hExact : ∀ n, (D n).ExactOnStripData P (A n))
    (hL₀ : ∀ n s, s ∈ A n → lower n (stripParameter s) = range j₀)
    (hL₁ : ∀ n s, s ∈ A n → upper n (stripParameter s) = range j₁)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    (Z : Finset R2)
    (hEn : ∀ z ∈ Sr Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∀ q ∈ relativeBall z r, q.1 + a n ∈ A n) ∧
      (∫ q in relativeBall z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ / 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn Iℂ I ∞ v (Sc Z) ∧ MapsTo v (Sc Z) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) v atTop (Sc Z) ∧
      (∀ z ∈ Sc Z, z.im = 0 → v z ∈ range j₀) ∧
      (∀ z ∈ Sc Z, z.im = 1 → v z ∈ range j₁) ∧
      (∀ z ∈ openStrip, z ∉ (Z : Set R2) → EquationPassage.FloerEquationAt P v z) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ shiftedComplexMap (u (σ n)) (a (σ n))) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
        (Sc Z ∩ v ⁻¹' (extChartAt I p).source) := by
  let V : Set ℂ := L ⁻¹' (Z : Set R2)ᶜ
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl.preimage Complex.equivRealProdCLM.continuous
  have hMap : MapsTo (fun z : ℂ ↦ L z) (Sc Z) (Sr Z) := fun z hz ↦ ⟨hz.1,hz.2⟩
  obtain ⟨σ, v₀, hσ, hv₀, hK₀, hconv₀, hb₀, hb₁⟩ :=
    shifted_compact_values_and_traces he (he'.contMDiff.of_le (by simp))
      hK hclosed₀ hclosed₁ hEstimate hδ hC u a A hExact hL₀ hL₁ hConf Z hEn
  let v : ℂ → M := v₀ ∘ L
  let w : ℕ → ℂ → M := fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))
  have hu (n : ℕ) : ContMDiffOn Iℂ I ∞ (w n) complexStrip :=
    shiftedComplexMap_smooth (u (σ n)) (a (σ n))
  have hv : ContinuousOn v (Sc Z) := hv₀.comp Complex.equivRealProdCLM.continuous.continuousOn hMap
  have hval : TendstoLocallyUniformlyOn w v atTop (Sc Z) :=
    hconv₀.comp L hMap Complex.equivRealProdCLM.continuous.continuousOn
  let Zc : Finset ℂ := Z.map Complex.equivRealProdCLM.symm.toEquiv.toEmbedding
  have hZc (z : ℂ) : z ∈ Zc ↔ L z ∈ Z := by
    simp only [Zc, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨q, hq, hqz⟩
      change Complex.equivRealProdCLM.symm q = z at hqz
      rwa [← hqz, ContinuousLinearEquiv.apply_symm_apply]
    · exact fun hz ↦ ⟨L z, hz, Complex.equivRealProdCLM.symm_apply_apply z⟩
  have hVc : V = (Zc : Set ℂ)ᶜ := by
    ext z
    exact not_congr (hZc z).symm
  let S : Set ℂ := complexStrip ∩ V
  have hS : S = complexStrip \ (Zc : Set ℂ) := by
    change complexStrip ∩ V = _
    rw [hVc]
    rfl
  let m (n : ℕ) := compactStripShift (a (σ n)) (u (σ n)).map
  let w' (n : ℕ) := rawStraightenedComplex P (m n)
  let v' (z : ℂ) := chordFlow P z.im 0 (v z)
  let P' := chordFlowStraightenedData P hω
  have hflow := chordFlow_contMDiff P hω.isNondegenerate
  have hΨ' : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ chordFlow P p.1 0 p.2) :=
    hflow.comp ((contMDiff_fst.prodMk (contMDiff_const (c := (0 : ℝ)))).prodMk contMDiff_snd)
  have hΨ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ chordFlow P 0 p.1 p.2) :=
    hflow.comp (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hg (n : ℕ) : ContMDiffOn Iℂ I ∞ (w' n) complexStrip :=
    rawStraightenedComplex_smooth hω.isNondegenerate (m n) ((u (σ n)).compactStripShift_smooth (a (σ n)))
  have hgeq (n : ℕ) : EqOn (w' n) (fun z ↦ chordFlow P z.im 0 (w n z)) complexStrip := by
    intro z hz
    rfl
  have hv' : ContinuousOn v' S :=
    hΨ'.continuous.comp_continuousOn (Complex.continuous_im.continuousOn.prodMk hv)
  have hval' : TendstoLocallyUniformlyOn w' v' atTop S := by
    let C := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)
    have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
    have him : TendstoLocallyUniformlyOn (fun (_ : ℕ) z ↦ z.im) Complex.im atTop S := by
      apply Metric.tendstoLocallyUniformlyOn_iff.2
      intro ε hε _ _
      exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩
    refine ((hC.uniformContinuousOn_of_continuous hΨ'.continuous.continuousOn).comp_tendstoLocallyUniformlyOn
      (him.prodMk hval) (show MapsTo (fun z ↦ (z.im, v z)) S C from fun z hz ↦ ⟨hz.1, mem_univ _⟩)
      (Eventually.of_forall fun n z hz ↦ ⟨hz.1, mem_univ _⟩)).congr ?_
    intro n z hz
    exact (hgeq n hz.1).symm
  have hGrad (Q : Set ℂ) (hQ : IsCompact Q) (hQS : Q ⊆ S) : ∃ B, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖ ≤ B := by
    obtain ⟨B, hB⟩ := shifted_gradient_bound_on_compacts (he'.contMDiff.of_le (by simp))
      hEstimate hδ hC u a A hExact hL₀ hL₁ hConf sdiff_subset hEn
      (L '' Q) (hQ.image Complex.equivRealProdCLM.continuous) (fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ hMap (hQS hz))
    exact ⟨B, fun n z hz ↦ (shiftedComplexMap_gradient_le e (u (σ n)) (a (σ n)) (hQS hz).1).trans
      (hB (σ n) (L z) (mem_image_of_mem _ hz))⟩
  have hGrad' : ∀ Q, IsCompact Q → Q ⊆ S → ∃ B, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ w' n) complexStrip z‖ ≤ B := by
    have hGrad₀ : ∀ Q, IsCompact Q → Q ⊆ S → ∃ B, ∀ n, ∀ z ∈ Q,
        ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖ ≤ B := hGrad
    have hval₀ : TendstoLocallyUniformlyOn w v atTop S := hval
    have hv₀c : ContinuousOn v S := hv
    rw [hS] at hGrad₀ hval₀ hv₀c ⊢
    exact compact_gradient_bound_transfer he'.contMDiff
      (fun y ↦ he'.mfderiv_injective (by simp) y) hΨ' hu hg hgeq Zc hv₀c hval₀ hGrad₀
  let j₁' := chordFlow P 1 0 ∘ j₁
  have hj₁' : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁' :=
    chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hclosed₁' : IsClosed (range j₁') := by
    have hh : chordFlow P 0 1 ⁻¹' range j₁ = range j₁' :=
      (chordFlowReverse_range P hω j₁).symm
    rw [← hh]
    exact hclosed₁.preimage (hΨ.continuous.comp (continuous_const.prodMk continuous_id))
  have hLocal : LocalEndpointEquations P' w' (range j₀) (range j₁') V := by
    intro z hz
    obtain ⟨r, hr, hE⟩ := hEn (L z) (hMap hz)
    let Q := V ∩ L ⁻¹' ball (L z) r
    refine ⟨Q, hV.inter (isOpen_ball.preimage Complex.equivRealProdCLM.continuous),
      ⟨hz.2, mem_ball_self hr⟩, inter_subset_left, ?_⟩
    filter_upwards [hσ.tendsto_atTop.eventually hE] with n hn
    have hwindow (q : ℂ) (hq : q ∈ complexStrip ∩ Q) : q.re + a (σ n) ∈ A (σ n) :=
      hn.1 (L q) ⟨hq.2.2, hq.1⟩
    refine ⟨fun q hq ↦ rawStraightenedComplex_equation hω (m n)
      ((u (σ n)).compactStripShift_smooth (a (σ n))) hq.1
      ((u (σ n)).compactStripShift_equation_onEnd (hExact (σ n)) (a (σ n)) (L q)
        hq.1 (hwindow q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)), ?_, ?_⟩
    · intro q hq hq0
      have hq' := shiftedComplexMap_at_lower (u (σ n)) (hL₀ (σ n)) (a (σ n)) hq0 (hwindow q hq)
      change chordFlow P q.im 0 (w n q) ∈ range j₀
      rw [hq0, chordFlow_self]
      exact hq'
    · intro q hq hq1
      obtain ⟨x, hx⟩ := shiftedComplexMap_at_upper (u (σ n)) (hL₁ (σ n)) (a (σ n)) hq1 (hwindow q hq)
      refine ⟨x, ?_⟩
      change chordFlow P 1 0 (j₁ x) = chordFlow P q.im 0 (w n q)
      rw [hq1]
      exact congrArg (chordFlow P 1 0) hx
  obtain ⟨hsm', hjets'⟩ :=
    homogeneous_window_smooth_and_jets he he' hj₀ hj₁' hclosed₀ hclosed₁' hV hg hLocal hv' hval' hGrad'
  have hCRi := homogeneous_equation_of_window_jets hV hg hsm' hval' (fun p ↦ hjets' p 1)
    (D := P') (by
      intro z hz
      obtain ⟨Q, hQ, hzQ, hQV, hEQ⟩ := hLocal z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
      exact hEQ.mono fun n hn ↦ hn.1 z ⟨hz.1, hzQ⟩)
  have hCR' := closed_window_equation_of_interior hV hsm' hCRi
  have hvv : ∀ z ∈ S, v z = chordFlow P 0 z.im (v' z) := fun z _ ↦ by
    change v z = chordFlow P 0 z.im (chordFlow P z.im 0 (v z))
    rw [chordFlow_trans P hω.isNondegenerate, chordFlow_self]
  have hwrec (n : ℕ) : EqOn (w n) (fun z ↦ chordFlow P 0 z.im (w' n z)) complexStrip := by
    intro z hz
    change w n z = chordFlow P 0 z.im (chordFlow P z.im 0 (w n z))
    rw [chordFlow_trans P hω.isNondegenerate, chordFlow_self]
  have hsm : ContMDiffOn Iℂ I ∞ v S := by
    have h := hΨ.comp_contMDiffOn (Complex.imCLM.contDiff.contMDiff.contMDiffOn.prodMk hsm')
    exact h.congr hvv
  refine ⟨σ, v, hσ, hsm, fun z hz ↦ hK₀ (hMap hz), hval,
    fun z hz hz0 ↦ hb₀ (L z) (hMap hz) hz0, fun z hz hz1 ↦ hb₁ (L z) (hMap hz) hz1, ?_, ?_⟩
  · intro q hq hqZ
    have hqZc : Complex.equivRealProdCLM.symm q ∉ (Zc : Set ℂ) := by
      intro hz
      apply hqZ
      change q ∈ Z
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hZc _).1 hz
    have hCRw : ∀ z ∈ S,
        mfderivWithin Iℂ I v' S z Complex.I =
          P'.complexStructure.freezeSmooth z.im (v' z) (mfderivWithin Iℂ I v' S z (1 : ℂ)) := hCR'
    change ContMDiffOn Iℂ I ∞ v' S at hsm'
    rw [hS] at hsm' hCRw hvv
    exact floerEquationAt_of_straightened hω Zc hsm' hCRw hvv q hq hqZc
  · intro p k
    change ContMDiffOn Iℂ I ∞ v' S at hsm'
    change (∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w' n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v') complexStrip) atTop
      (S ∩ v' ⁻¹' (extChartAt I p).source)) at hjets'
    change TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      (S ∩ v ⁻¹' (extChartAt I p).source)
    rw [hS] at hsm' hval' hjets' ⊢
    have hT := jets_comp_timeMap hΨ hg Zc hsm' hval' hjets' p k
    have hset : (complexStrip \ (Zc : Set ℂ)) ∩ (fun z ↦ chordFlow P 0 z.im (v' z)) ⁻¹' (extChartAt I p).source =
        (complexStrip \ (Zc : Set ℂ)) ∩ v ⁻¹' (extChartAt I p).source := by
      have hvw : ∀ z ∈ complexStrip \ (Zc : Set ℂ), v z = chordFlow P 0 z.im (v' z) := hS ▸ hvv
      ext z
      constructor
      · rintro ⟨hzS, hz⟩
        exact ⟨hzS, by simpa only [mem_preimage, hvw z hzS] using hz⟩
      · rintro ⟨hzS, hz⟩
        exact ⟨hzS, by simpa only [mem_preimage, ← hvw z hzS] using hz⟩
    rw [hset] at hT
    refine (hT.congr fun n z hz ↦ ?_).congr_right fun z hz ↦ ?_
    · exact (iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hwrec n hq))
        hz.1.1 k).symm
    · have hZo : IsOpen (↑Zc : Set ℂ)ᶜ := Zc.finite_toSet.isClosed.isOpen_compl
      rw [← iteratedFDerivWithin_inter_open hZo hz.1.2,
        ← iteratedFDerivWithin_inter_open hZo hz.1.2 (f := extChartAt I p ∘ v)]
      exact iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hvv q (hS.symm ▸ hq)).symm)
        hz.1 k

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.compact_escaping_end_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.compact_escaping_end_limit
