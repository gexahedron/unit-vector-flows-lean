module

public import JainFirst.StripBubble2Higher
public import JainFirst.StripBubble3ManifoldJets
public import JainFirst.StripBubbleFreezing

/-!
# Native higher convergence for domain-dependent structures

The native zero-Hamiltonian equation, jointly smooth native coefficients and
compact embedded gradient bounds imply convergence of all interior chart jets.
The structure can vary over the source region.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- The actual native domain coefficient is smooth jointly in the complex
source and canonical target coordinates. -/
theorem StripData.contDiffOn_domain_inChart (D : StripData form) (p : M) :
    ContDiffOn ℝ ∞ (fun q : ℂ × E ↦
      (D.complexStructure.freezeSmooth q.1.im).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target) := by
  have hm : MapsTo (fun q : ℂ × E ↦ (q.1.im, q.2))
      (univ ×ˢ (extChartAt I p).target) (univ ×ˢ (extChartAt I p).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  have h := (StripCompactness.contDiffOn_native_structure_inChart D p).comp
    ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    hm
  simpa only [← StripCompactness.native_structure_inChart_eq_frozen,
    Function.comp_def, Complex.imCLM_apply] using h

/-- Native zero-Hamiltonian strips converge in all canonical interior derivatives
for domain-dependent structures, given local value convergence and compact embedded
gradient bounds. The open source region can be the complement of bubble points.
All higher-jet bounds are derived by HJ4. -/
theorem higher_convergence_native_domain_interior
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩS : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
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
    let A (q : ℂ × E) := (D.complexStructure.freezeSmooth q.1.im).inChart p q.2
    have hA : ContDiffOn ℝ ∞ A (univ ×ˢ χ.target) := D.contDiffOn_domain_inChart p
    have hc (j : ℕ) (y : ℂ × E) (hy : y ∈ univ ×ˢ χ.target) :
        TendstoContDiffAt ℝ j (fun _ : ℕ ↦ A) A atTop y := by
      exact ((hA.contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hy)).of_le
          (show (j : ℕ∞ω) ≤ ∞ by simp)).tendstoContDiffAt_const
    obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
      he he' hΩ hx.2.1 (fun n ↦ (u n).complexMap_smoothOn hΩS)
      (fun n z hz ↦ (u n).complexMap_equation hH (hΩS hz))
      p (v x) (hchart x hx.2) (fun _ ↦ hA) hA hc hgrad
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
