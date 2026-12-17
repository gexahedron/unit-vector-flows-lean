module

public import JainFirst.StripBubble2Native
public import JainFirst.HigherJetDiscBounds
public import JainFirst.HigherConvergenceLocal
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# Native unperturbed strip equations and higher interior convergence

The zero-Hamiltonian native equation extends to within derivatives on both
boundary lines, even for time-dependent structures. On interior regions where
the structure is fixed, native value convergence and embedded gradient bounds
give convergence of every canonical target-chart derivative. HJ4 supplies the
local elliptic bounds; higher-jet hypotheses are not imposed on the strips.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

private theorem uniqueDiffOn_strip : UniqueDiffOn ℝ StripCompactness.complexStrip := by
  have heq : StripCompactness.complexStrip = Complex.equivRealProdCLM ⁻¹'
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp [StripCompactness.complexStrip]
  rw [heq]
  exact Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.2
    (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)

private theorem strip_tangent (u : Strip D input output) (a : ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ (⟨u.complexMap z,
        mfderivWithin 𝓘(ℝ, ℂ) I u.complexMap StripCompactness.complexStrip z a⟩ :
          TangentBundle I M)) StripCompactness.complexStrip := by
  let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, a)
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact contMDiffOn_zero_iff.2
    (((u.complexMap_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl uniqueDiffOn_strip.uniqueMDiffOn).comp hl.continuousOn (fun _ hz ↦ hz))

/-- The native zero-Hamiltonian equation holds for within derivatives on the
entire closed strip. The target structure may vary with time up to either edge. -/
theorem Strip.complexMap_equationWithin (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) :
    ∀ z ∈ StripCompactness.complexStrip,
      mfderivWithin 𝓘(ℝ, ℂ) I u.complexMap StripCompactness.complexStrip z Complex.I =
        D.complexStructure.tangentEndomorphism (z.im, u.complexMap z)
          (mfderivWithin 𝓘(ℝ, ℂ) I u.complexMap StripCompactness.complexStrip z (1 : ℂ)) := by
  let S := StripCompactness.complexStrip
  let U := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
  let d := mfderivWithin 𝓘(ℝ, ℂ) I u.complexMap S
  let f (z : ℂ) := (⟨u.complexMap z, d z Complex.I⟩ : TangentBundle I M)
  let g (z : ℂ) := (⟨u.complexMap z,
    D.complexStructure.tangentEndomorphism (z.im, u.complexMap z) (d z (1 : ℂ))⟩ :
      TangentBundle I M)
  have hf : ContinuousOn f S := (strip_tangent u Complex.I).continuousOn
  have hp : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ).prod I) 0
      (fun z ↦ (z.im, u.complexMap z)) S :=
    (Complex.imCLM.contDiff.contMDiff.contMDiffOn).prodMk
      (u.complexMap_smooth.of_le (by simp))
  have hfield := D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)
  have hg : ContinuousOn g S :=
    ((hfield.comp_contMDiffOn hp).clm_bundle_apply (strip_tangent u 1)).continuousOn
  have hUS : U ⊆ S := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hEq : EqOn f g U := by
    intro z hz
    have hd : d z = mfderiv 𝓘(ℝ, ℂ) I u.complexMap z :=
      mfderivWithin_of_mem_nhds
        (mem_of_superset ((isOpen_Ioo.preimage continuous_im).mem_nhds hz) hUS)
    have hc := u.complexMap_equation hH hz
    change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _ at hc
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hc
    change (⟨u.complexMap z, d z Complex.I⟩ : TangentBundle I M) =
      ⟨u.complexMap z, D.complexStructure.tangentEndomorphism _ (d z (1 : ℂ))⟩
    rw [hd, hc]
    rfl
  have hclosure : S ⊆ closure U := by
    rw [show U = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    exact Subset.rfl
  have heq := hEq.of_subset_closure hf hg hUS hclosure
  exact fun z hz ↦ congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (heq hz)

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Native zero-Hamiltonian strips converge in all canonical interior derivatives
where the structure is fixed, given local value convergence and compact embedded
gradient bounds. The open source region can be the complement of bubble points.
All higher-jet bounds are derived by HJ4. -/
theorem higher_convergence_native_interior
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {J₀ : SmoothAlmostComplexStructure I M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩS : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
    (hJ : ∀ z ∈ Ω, D.complexStructure.freezeSmooth z.im = J₀)
    {v : ℂ → M} (hv : ContinuousOn v Ω)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop Ω)
    (hgrad : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderiv ℝ (e ∘ (u n).complexMap) z‖ ≤ B) :
    ∀ (p : M) (K : Set ℂ), IsCompact K → K ⊆ Ω ∩ v ⁻¹' (extChartAt I p).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u n).complexMap))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop K := by
  intro p K hK hKχ k
  let χ := extChartAt I p
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := p)
  obtain ⟨U, hU, hUeq⟩ := (_root_.continuousOn_iff'.1 hv) χ.source
    (isOpen_extChartAt_source p)
  let O := Ω ∩ U
  have hO : IsOpen O := hΩ.inter hU
  have hchart (z : ℂ) (hz : z ∈ O) : v z ∈ χ.source := by
    have h : z ∈ U ∩ Ω := ⟨hz.2, hz.1⟩
    rw [← hUeq] at h
    exact h.1
  have hKO : K ⊆ O := by
    intro z hz
    have h : z ∈ v ⁻¹' χ.source ∩ Ω := ⟨(hKχ hz).2, (hKχ hz).1⟩
    rw [hUeq] at h
    exact ⟨h.2, h.1⟩
  have hjoint (x : ℂ) (hx : x ∈ O) :
      Tendsto (fun q : ℕ × ℂ ↦ (u q.1).complexMap q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx.1 hval
      (hv x hx.1)
    rwa [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx.1)] at h
  have hbounds : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ j : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ univ ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ j (χ ∘ (u n).complexMap) univ z‖ ≤ B := by
    intro x hx
    have hc (j : ℕ) (y : E) (hy : y ∈ χ.target) : TendstoContDiffAt ℝ j
        (fun _ : ℕ ↦ J₀.inChart p) (J₀.inChart p) atTop y := by
      have hs := (J₀.contDiffOn_inChart p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hy)
      exact (hs.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)).tendstoContDiffAt_const
    obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_interior_jets_of_embedded_gradient
      he he' hΩ hx.2.1 (fun n ↦ (u n).complexMap_smoothOn hΩS)
      (fun n z hz ↦ by simpa only [hJ z hz] using (u n).complexMap_equation hH (hΩS hz))
      p (v x) (hchart x hx.2) hc hgrad
      (he.continuous.continuousAt.tendsto.comp (hjoint x hx.2))
    refine ⟨r, hr, fun j ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb j
    exact ⟨B, hB.mono fun n hn z hz ↦ by
      simpa only [iteratedFDerivWithin_univ] using hn z hz.2⟩
  have hsm : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (χ ∘ (u n).complexMap) (univ ∩ ball x r) := by
    intro x hx
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      ((hjoint x hx.2).eventually ((isOpen_extChartAt_source p).mem_nhds (hchart x hx.2)))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and (hΩ.mem_nhds hx.2.1))
    refine ⟨r, hr, hP.mono fun n hn ↦ ?_⟩
    exact contMDiffOn_iff_contDiffOn.1
      (hχ.comp ((u n).complexMap_smoothOn (fun z hz ↦ hΩS (hrV hz.2).2))
        (fun z hz ↦ hnear hn (hrV hz.2).1))
  have hall := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    (u := fun n ↦ χ ∘ (u n).complexMap) (v := χ ∘ v)
    isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ
    (by simp) hO
    (fun z hz ↦ (hχ.continuousOn.continuousAt
      ((isOpen_extChartAt_source p).mem_nhds (hchart z hz.2))).tendsto.comp
        (hval.tendsto_at hz.2.1)) hsm hbounds k
  have hconv : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (χ ∘ (u n).complexMap))
      (iteratedFDeriv ℝ k (χ ∘ v)) atTop O := by
    simpa only [univ_inter, iteratedFDerivWithin_univ] using hall
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hconv.mono hKO)

end JainFirst.Floer
