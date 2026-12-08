module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableMass
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFiniteRemoval
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableNativeReadout
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassJets
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Off the actual finite marked set of the comparable neck, exact original native
densities converge locally uniformly by first-jet convergence.
A positive fixed-relative charge cannot disappear in that limit. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {E H M W Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

/-- On the punctured plane, true chart jets of the physical source graph
carry the exact vertically scaled continuation density. A retained
positive original charge on one fixed compact window forces a
nonconstant sphere, with finite original energy and the true inner and
outer attaching values. -/
theorem exists_native_finite_comparable_sphere_of_physical_graph_jets
    (hω : form.IsSymplectic) (D : ContinuationData form) (F : Finset ℂ)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e)
    {K : Set M} (hK : IsCompact K)
    {v : ℕ → R2 → M} {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {p : R2} (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p))) (hd0 : Tendsto d atTop (𝓝 0))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    {A : ℝ} (hA : ∀ᶠ n in atTop, ∫ z, g n z ≤ A)
    (hLocal : ∀ T : Set ℂ, IsCompact T → T ⊆ (F : Set ℂ)ᶜ → ∀ᶠ n in atTop, ∀ z ∈ T,
      MDifferentiableAt IR I (v n) (L (aff (c n) (d n) z)) ∧
      LocalContinuationEquation D (v n) (L (aff (c n) (d n) z)) ∧
      g n (aff (c n) (d n) z) = localContinuationDensity D (v n) (L (aff (c n) (d n) z)))
    {w : ℂ → R2 × M} (hw : ContMDiffOn IC IG ∞ w (F : Set ℂ)ᶜ)
    (hwK : ∀ z ∈ (F : Set ℂ)ᶜ, (w z).2 ∈ K)
    (hCR : ∀ z ∈ (F : Set ℂ)ᶜ, mfderiv IC IG w z Complex.I =
      continuationPhysicalGraphACS hω.2 D (w z) (mfderiv IC IG w z (1 : ℂ)))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) (e ∘ w) atTop (F : Set ℂ)ᶜ)
    (hJets : ∀ q, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt IG q ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)))
      (iteratedFDeriv ℝ 1 (extChartAt IG q ∘ w)) atTop ((F : Set ℂ)ᶜ ∩ w ⁻¹' (extChartAt IG q).source))
    {Q : Set ℂ} (hQ : IsCompact Q) (hQP : Q ⊆ (F : Set ℂ)ᶜ) {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q, d n ^ 2 * g n (aff (c n) (d n) z)) :
    ∃ s : HolomorphicSphere (D.complexStructure.freezeSmooth p),
      (∀ z ∈ (F : Set ℂ)ᶜ, s.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ x y, s.val x ≠ s.val y) ∧
      δ ≤ s.area form ∧ s.area form ≤ A ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ x, s.val x ∈ K) ∧
      Integrable (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ d n^2 * g n (aff (c n) (d n) z))
        (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ) atTop (F : Set ℂ)ᶜ := by
  let P := (F : Set ℂ)ᶜ
  let Raw (n : ℕ) := (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)
  let u := Prod.snd ∘ w
  let J := D.complexStructure.freezeSmooth p
  have hP : IsOpen P := F.finite_toSet.isClosed.isOpen_compl
  have hBase (z : ℂ) (hz : z ∈ P) : (w z).1 = p := by
    have h := he.isInducing.tendsto_nhds_iff.2 (hVal.tendsto_at hz)
    have h1 := (continuous_fst.tendsto (w z)).comp h
    change Tendsto (fun n ↦ L (aff (c n) (d n) z)) atTop (𝓝 (w z).1) at h1
    have h2 := (Complex.equivRealProdCLM.continuous.tendsto _).comp (tendsto_planeAffine c d hc hd0 z)
    exact tendsto_nhds_unique h1 (by simpa only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using h2)
  have hu : ContMDiffOn IC I ∞ u P := contMDiff_snd.comp_contMDiffOn hw
  have huCR (z : ℂ) (hz : z ∈ P) : mfderiv IC I u z Complex.I =
      J (u z) (mfderiv IC I u z (1 : ℂ)) := by
    have h := frozen_physical_equation_of_graph (Diffeomorph.refl IG (R2 × M) ∞) hω.2 D
      hP.uniqueDiffOn.uniqueMDiffOn hw hBase (fun q hq ↦ by
        have hN : (F : Set ℂ)ᶜ ∈ 𝓝 q := hP.mem_nhds hq
        rw [mfderivWithin_of_mem_nhds hN,SmoothAlmostComplexStructure.pullback_refl]
        exact hCR q hq)
    have hAt := h.2 z hz
    change mfderivWithin IC I u P z Complex.I = J (u z)
      (mfderivWithin IC I u P z (1 : ℂ)) at hAt
    simpa only [mfderivWithin_of_mem_nhds (hP.mem_nhds hz)] using hAt
  have hJ : form.Tames J := continuation_frozen_tame D p
  have hCont : ContinuousOn (boundaryAreaDensity form u univ) P := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity form hP.uniqueDiffOn (hu.of_le (by simp))).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_of_mem_nhds (hP.mem_nhds hz)]
  have hZ (z : ℂ) (hz : z ∈ P) :
      physicalGraphVerticalDensity D (footprintTangent P w 1 z) = boundaryAreaDensity form u univ z := by
    rw [footprintTangent,mfderivWithin_of_mem_nhds (hP.mem_nhds hz)]
    exact physicalGraphVerticalDensity_frozen_area D
      ((hw.contMDiffAt (hP.mem_nhds hz)).mdifferentiableAt (by simp)) (hBase z hz) (huCR z hz)
  have hSmallBall (x : ℂ) (hx : x ∈ P) : ∃ r > 0, closedBall x r ⊆ P := by
    obtain ⟨R,hR,hRP⟩ := Metric.mem_nhds_iff.1 (hP.mem_nhds hx)
    exact ⟨R/2,half_pos hR,(closedBall_subset_ball (half_lt_self hR)).trans hRP⟩
  have hDiff (x : ℂ) (hx : x ∈ P) : ∀ᶠ v : ℕ × ℂ in atTop ×ˢ 𝓝[P] x,
      MDifferentiableWithinAt IC IG (Raw v.1) P v.2 := by
    obtain ⟨r,hr,hrP⟩ := hSmallBall x hx
    rw [eventually_prod_iff]
    refine ⟨_,hLocal _ (isCompact_closedBall _ _) hrP,(fun z ↦ z ∈ closedBall x r),
      nhdsWithin_le_nhds (closedBall_mem_nhds x hr),?_⟩
    intro n hn z hz
    have hdv := (hn z hz).1
    have h1 : MDifferentiableAt IC IR L (aff (c n) (d n) z) :=
      (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
    have h2 : ContDiff ℝ ∞ (aff (c n) (d n)) := by
      change ContDiff ℝ ∞ (fun y : ℂ ↦ c n+d n • y)
      fun_prop
    have h2' : MDifferentiableAt IC IC (aff (c n) (d n)) z :=
      h2.contMDiff.mdifferentiableAt (by simp)
    have hRaw := (mdifferentiableAt_id.prodMk hdv).comp (aff (c n) (d n) z) h1
    exact (hRaw.comp z h2').mdifferentiableWithinAt
  have hJets' (q : R2 × M) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt IG q ∘ Raw n) P)
      (iteratedFDerivWithin ℝ 1 (extChartAt IG q ∘ w) P) atTop (P ∩ w ⁻¹' (extChartAt IG q).source) := by
    exact ((hJets q).congr (fun n z hz ↦
      (iteratedFDerivWithin_of_isOpen 1 hP hz.1).symm)).congr_right
      (fun z hz ↦ (iteratedFDerivWithin_of_isOpen 1 hP hz.1).symm)
  have hDensity := footprint_density_locallyUniformlyOn_of_chart_jets hP.uniqueDiffOn
    (hw.of_le (by simp)) hDiff he hVal hJets' (continuous_physicalGraphVerticalDensity D) (1:ℂ)
  have hG : TendstoLocallyUniformlyOn (fun n z ↦ d n ^ 2 * g n (aff (c n) (d n) z))
      (boundaryAreaDensity form u univ) atTop P := by
    have h := hDensity.congr_right (fun z hz ↦ hZ z hz)
    rw [tendstoLocallyUniformlyOn_iff_filter] at h ⊢
    intro x hx
    apply (h x hx).congr
    rw [eventually_prod_iff]
    obtain ⟨r,hr,hrP⟩ := hSmallBall x hx
    refine ⟨_,hLocal _ (isCompact_closedBall _ _) hrP,(fun z ↦ z ∈ closedBall x r),
      nhdsWithin_le_nhds (closedBall_mem_nhds x hr),?_⟩
    intro n hn z hz
    obtain ⟨hD,hEq,hRead⟩ := hn z hz
    change physicalGraphVerticalDensity D (footprintTangent P (Raw n) 1 z) =
      d n ^ 2 * g n (aff (c n) (d n) z)
    rw [footprintTangent,mfderivWithin_of_mem_nhds (hP.mem_nhds (hrP hz)),hRead]
    exact physicalGraphVerticalDensity_planeRescale hD hEq
  let b := Set.indicator P (boundaryAreaDensity form u univ)
  have hb0 (z : ℂ) : 0 ≤ b z := by
    by_cases hz : z ∈ P
    · change 0 ≤ Set.indicator P (boundaryAreaDensity form u univ) z
      rw [indicator_of_mem hz,boundaryAreaDensity,mfderivWithin_univ,huCR z hz]
      by_cases h : mfderiv IC I u z (1 : ℂ) = 0
      · simp [h]
      · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
    · simp [b,indicator_of_notMem hz]
  have hbLim : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ d n ^ 2 * g n (aff (c n) (d n) z))
      atTop (𝓝 (b z)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (F.finite_toSet.measure_zero volume)] with z hz
    have hB : b z = boundaryAreaDensity form u univ z :=
      indicator_of_mem (show z ∈ P from hz) _
    rw [hB]
    exact hG.tendsto_at hz
  obtain ⟨hbInt,hbBound⟩ := rescaled_interior_neck_mass_le_ae hg hg₀ MeasurableSet.univ hd
    (Eventually.of_forall fun z ↦ Eventually.of_forall fun _ ↦ mem_univ _)
    ((aestronglyMeasurable_indicator_iff hP.measurableSet).2
      (hCont.aestronglyMeasurable hP.measurableSet)) hb0 hbLim
    (hA.mono fun n hn ↦ by simpa using hn)
  have huInt : IntegrableOn (boundaryAreaDensity form u univ) P :=
    (integrable_indicator_iff hP.measurableSet).1 hbInt
  have hδQ : δ ≤ ∫ z in Q, boundaryAreaDensity form u univ z := by
    apply interior_neck_limit_mass_ge_of_locallyUniformlyOn hQ hQP ?_ hCont hG hCharge
    exact Eventually.of_forall fun n ↦
      (aestronglyMeasurable_const.mul
        ((hg n).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_add_smul volume (c n) (hd n).ne'))).mono_ac
        (Measure.restrict_le_self.absolutelyContinuous)
  have hδP : δ ≤ ∫ z in P, boundaryAreaDensity form u univ z := hδQ.trans
    (setIntegral_mono_set huInt
      (ae_restrict_of_forall_mem hP.measurableSet fun z hz ↦ by simpa [b,hz] using hb0 z)
      hQP.eventuallySubset)
  obtain ⟨s,hs,hsDen,hsInt,hSarea,hsN,hsOut,hsK⟩ :=
    exists_interior_comparable_sphere_of_finite_punctured_limit hω hJ hi hiS hK F hu hwK huCR huInt (hδ.trans_le hδP)
  rw [show (∫ z, b z) = ∫ z in P, boundaryAreaDensity form u univ z from integral_indicator hP.measurableSet] at hbBound
  exact ⟨s,hs,hsN,hSarea.symm ▸ hδP,hSarea.trans_le hbBound,hsOut,hsK,hsInt,
    hG.congr_right (fun z hz ↦ (hsDen hz).symm)⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_finite_comparable_sphere_of_physical_graph_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_finite_comparable_sphere_of_physical_graph_jets
