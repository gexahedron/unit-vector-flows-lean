module

public import JainFirst.StableExtractionAreaConvergence
public import JainFirst.HigherConvergenceBasic
public import JainFirst.CompactnessG3dManifold
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Area convergence in a fixed smooth embedding

Local smooth retractions from the embedding recover the manifold area density from
the embedded map and its first derivative. Consequently embedded C¹ convergence
implies convergence of area integrals on compact subsets, including subsets meeting
the boundary. No additional hypothesis about chart expressions of the area form is used.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [I.Boundaryless] in
/-- A smooth map on a source with unique within derivatives has continuous area density. -/
theorem continuousOn_boundaryAreaDensity (form : SmoothTwoForm I M)
    {u : ℂ → M} {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S) :
    ContinuousOn (boundaryAreaDensity form u S) S := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u S
  have hv (c : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (D z c)) S := by
    let v (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
    have hc : Continuous v := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact contMDiffOn_zero_iff.2
      ((hu.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).comp
        hc.continuousOn (fun _ hz ↦ hz))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] i)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (hu.of_le zero_le_one)) (fun i ↦ by fin_cases i <;> exact hv _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun i ↦ by fin_cases i <;> rfl)

omit [I.Boundaryless] in
private theorem areaDensity_read_retraction (form : SmoothTwoForm I M)
    {e : M → W} (he' : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {V : Set W} (hV : IsOpen V) {r : W → M} (hr : ContMDiffOn 𝓘(ℝ, W) I ∞ r V)
    (hre : ∀ x, e x ∈ V → r (e x) = x)
    {u : ℂ → M} {S : Set ℂ} {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S z) (hz : e (u z) ∈ V) :
    boundaryAreaDensity form u S z =
      mpullback 𝓘(ℝ, W) I r form.1 (e (u z))
        ![fderivWithin ℝ (e ∘ u) S z 1, fderivWithin ℝ (e ∘ u) S z Complex.I] := by
  have heu := (he'.mdifferentiable (by simp) (u z)).comp_mdifferentiableWithinAt z hu
  have heq : r ∘ (e ∘ u) =ᶠ[𝓝[S] z] u := by
    filter_upwards [heu.continuousWithinAt (hV.mem_nhds hz)] with w hw
    exact hre _ hw
  have hchain := mfderivWithin_comp (u := univ) z
    ((hr.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    heu (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hD : mfderivWithin 𝓘(ℝ, ℂ) I u S z =
      (mfderiv 𝓘(ℝ, W) I r (e (u z))).comp (fderivWithin ℝ (e ∘ u) S z) :=
    (heq.mfderivWithin_eq (hre _ hz)).symm.trans hchain
  rw [mpullback_apply, boundaryAreaDensity, SmoothBundleForm.eval₂_apply, hre _ hz]
  exact congrArg (form.1 (u z)) (funext fun i ↦ by
    fin_cases i
    · exact DFunLike.congr_fun hD (1 : ℂ)
    · exact DFunLike.congr_fun hD Complex.I)

/-- Value and derivative convergence in a smooth embedding imply convergence of the
intrinsic area density, even for varying evaluation points and varying source sets. -/
theorem tendsto_areaDensity_of_embedded_derivatives
    (form : SmoothTwoForm I M) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {ι : Type*} {l : Filter ι} {u : ι → ℂ → M} {p : ι → ℂ} {S : ι → Set ℂ}
    {v : ℂ → M} {T : Set ℂ} {z : ℂ}
    (hu : ∀ᶠ i in l, UniqueDiffWithinAt ℝ (S i) (p i) ∧
      MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (u i) (S i) (p i))
    (hT : UniqueDiffWithinAt ℝ T z) (hv : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I v T z)
    (hval : Tendsto (fun i ↦ e (u i (p i))) l (𝓝 (e (v z))))
    (hder : Tendsto (fun i ↦ fderivWithin ℝ (e ∘ u i) (S i) (p i)) l
      (𝓝 (fderivWithin ℝ (e ∘ v) T z))) :
    Tendsto (fun i ↦ boundaryAreaDensity form (u i) (S i) (p i)) l
      (𝓝 (boundaryAreaDensity form v T z)) := by
  obtain ⟨V, hV, hzV, r, hr, hre⟩ :=
    (he'.isImmersionAt (v z)).exists_contMDiffOn_retraction he
  let ωr : RoughForm 𝓘(ℝ, W) W ℝ 2 := mpullback 𝓘(ℝ, W) I r form.1
  have hωr : ContinuousAt (show W → W [⋀^Fin 2]→L[ℝ] ℝ from ωr) (e (v z)) := by
    have hsection := ((form.isSmoothForm.of_le
      (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.contMDiffAt
        (x := r (e (v z)))).mpullback_form (hr.contMDiffAt (hV.mem_nhds hzV))
          (by norm_num : (0 : ℕ∞ω) + 1 ≤ ∞)
    exact (contDiffWithinAt_univ.1
      (ωr.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
        hsection.contMDiffWithinAt)).continuousAt
  have hvec : Tendsto (fun i ↦
      ![fderivWithin ℝ (e ∘ u i) (S i) (p i) 1,
        fderivWithin ℝ (e ∘ u i) (S i) (p i) Complex.I]) l
      (𝓝 ![fderivWithin ℝ (e ∘ v) T z 1,
        fderivWithin ℝ (e ∘ v) T z Complex.I]) :=
    tendsto_pi_nhds.2 fun j ↦ by
      fin_cases j <;> exact (ContinuousLinearMap.apply ℝ W _).continuous.tendsto _ |>.comp hder
  have hlim := (hωr.tendsto.comp hval).eval hvec
  rw [areaDensity_read_retraction form he'.contMDiff hV hr hre hT hv hzV]
  refine hlim.congr' ?_
  filter_upwards [hu, hval.eventually (hV.mem_nhds hzV)] with i hi hiv
  exact (areaDensity_read_retraction form he'.contMDiff hV hr hre hi.1 hi.2 hiv).symm

/-- Embedded local C¹ convergence gives local uniform convergence of intrinsic area
densities. The smaller limiting source can be a punctured closed disc. -/
theorem tendstoLocallyUniformlyOn_areaDensity_of_embedded_C1
    (form : SmoothTwoForm I M) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {u : ℕ → ℂ → M} {v : ℂ → M} {S T : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hTS : T ⊆ S)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 1 (u n) S)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v T)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop T)
    (hder : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u n) S)
      (fderivWithin ℝ (e ∘ v) T) atTop T) :
    TendstoLocallyUniformlyOn (fun n ↦ boundaryAreaDensity form (u n) S)
      (boundaryAreaDensity form v T) atTop T := by
  have hve : ContDiffOn ℝ 1 (e ∘ v) T := contMDiffOn_iff_contDiffOn.1
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn hv)
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hvalue := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
    (hve.continuousOn z hz)
  have hderiv := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hder
    (hve.continuousOn_fderivWithin hT le_rfl z hz)
  have hlim : Tendsto (fun a : ℕ × ℂ ↦ boundaryAreaDensity form (u a.1) S a.2)
      (atTop ×ˢ 𝓝[T] z) (𝓝 (boundaryAreaDensity form v T z)) := by
    apply tendsto_areaDensity_of_embedded_derivatives form he he' ?_
      (hT z hz) (hv.mdifferentiableOn one_ne_zero z hz) hvalue hderiv
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with a ha
    exact ⟨hS a.2 (hTS ha), (hu a.1).mdifferentiableOn one_ne_zero a.2 (hTS ha)⟩
  have hvlim : Tendsto (fun a : ℕ × ℂ ↦ boundaryAreaDensity form v T a.2)
      (atTop ×ˢ 𝓝[T] z) (𝓝 (boundaryAreaDensity form v T z)) :=
    Filter.Tendsto.comp (continuousOn_boundaryAreaDensity form hT hv z hz) tendsto_snd
  exact (hvlim.prodMk_nhds hlim).mono_right (nhds_le_uniformity _)

/-- Embedded local C¹ convergence implies convergence of area integrals on every
compact subset of the convergence domain, including compact subsets meeting the edge. -/
theorem tendsto_setIntegral_areaDensity_of_embedded_C1
    (form : SmoothTwoForm I M) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {u : ℕ → ℂ → M} {v : ℂ → M} {S T : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hTS : T ⊆ S)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 1 (u n) S)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v T)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop T)
    (hder : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u n) S)
      (fderivWithin ℝ (e ∘ v) T) atTop T)
    {K : Set ℂ} (hK : IsCompact K) (hKT : K ⊆ T) :
    Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u n) S z) atTop
      (𝓝 (∫ z in K, boundaryAreaDensity form v T z)) :=
  tendsto_setIntegral_of_locallyUniformlyOn
    (fun n ↦ (continuousOn_boundaryAreaDensity form hS (hu n)).mono hTS)
    (continuousOn_boundaryAreaDensity form hT hv)
    (tendstoLocallyUniformlyOn_areaDensity_of_embedded_C1 form he he' hS hT hTS hu hv hval hder)
    hK hKT

end JainFirst.StableExtraction
