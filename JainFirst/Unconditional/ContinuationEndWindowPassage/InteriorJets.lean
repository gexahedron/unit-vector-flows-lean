module

public import JainFirst.StripBubble3Higher
public import JainFirst.StripBubble4Regularity

/-! Interior elliptic bootstrapping on a local end window: no global
ordinary strip, asymptotic chord, or endpoint class is assumed. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Compact first-derivative bounds for local solutions of the usual
homogeneous equation imply convergence of all the canonical interior jets. -/
theorem local_raw_interior_jets
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → ℂ → M) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) Ω)
    (hCR : ∀ n z, z ∈ Ω → mfderiv 𝓘(ℝ, ℂ) I (u n) z Complex.I =
      (D.complexStructure.freezeSmooth z.im) (u n z)
        (mfderiv 𝓘(ℝ, ℂ) I (u n) z (1 : ℂ)))
    {v : ℂ → M} (hv : ContinuousOn v Ω)
    (hval : TendstoLocallyUniformlyOn u v atTop Ω)
    (hgrad : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderiv ℝ (e ∘ u n) z‖ ≤ B) :
    ∀ (p : M), ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (Ω ∩ v ⁻¹' (extChartAt I p).source) ∧
      ∀ (K : Set ℂ), IsCompact K → K ⊆ Ω ∩ v ⁻¹' (extChartAt I p).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ u n))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop K := by
  intro p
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
  have hOeq : O = Ω ∩ v ⁻¹' χ.source := by
    calc O = U ∩ Ω := inter_comm _ _
      _ = v ⁻¹' χ.source ∩ Ω := hUeq.symm
      _ = Ω ∩ v ⁻¹' χ.source := inter_comm _ _
  have hjoint (x : ℂ) (hx : x ∈ O) :
      Tendsto (fun q : ℕ × ℂ ↦ u q.1 q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx.1 hval
      (hv x hx.1)
    rwa [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx.1)] at h
  have hbounds : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ j : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ univ ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ j (χ ∘ u n) univ z‖ ≤ B := by
    intro x hx
    let A (q : ℂ × E) := (D.complexStructure.freezeSmooth q.1.im).inChart p q.2
    have hA : ContDiffOn ℝ ∞ A (univ ×ˢ χ.target) := D.contDiffOn_domain_inChart p
    have hc (j : ℕ) (y : ℂ × E) (hy : y ∈ univ ×ˢ χ.target) :
        TendstoContDiffAt ℝ j (fun _ : ℕ ↦ A) A atTop y := by
      exact ((hA.contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hy)).of_le
          (show (j : ℕ∞ω) ≤ ∞ by simp)).tendstoContDiffAt_const
    obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
      he he' hΩ hx.2.1 hu hCR
      p (v x) (hchart x hx.2) (fun _ ↦ hA) hA hc hgrad
      (he.continuous.continuousAt.tendsto.comp (hjoint x hx.2))
    refine ⟨r, hr, fun j ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb j
    exact ⟨B, hB.mono fun n hn z hz ↦ by
      simpa only [iteratedFDerivWithin_univ] using hn z hz.2⟩
  have hsm : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (χ ∘ u n) (univ ∩ ball x r) := by
    intro x hx
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      ((hjoint x hx.2).eventually ((isOpen_extChartAt_source p).mem_nhds (hchart x hx.2)))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and (hΩ.mem_nhds hx.2.1))
    refine ⟨r, hr, hP.mono fun n hn ↦ ?_⟩
    exact contMDiffOn_iff_contDiffOn.1
      (hχ.comp ((hu n).mono (fun z hz ↦ (hrV hz.2).2))
        (fun z hz ↦ hnear hn (hrV hz.2).1))
  have hpoint (z : ℂ) (hz : z ∈ univ ∩ O) :
      Tendsto (fun n ↦ (χ ∘ u n) z) atTop (𝓝 ((χ ∘ v) z)) :=
    (hχ.continuousOn.continuousAt
      ((isOpen_extChartAt_source p).mem_nhds (hchart z hz.2))).tendsto.comp
      (hval.tendsto_at hz.2.1)
  have hreg := HigherConvergence.contDiffOn_of_local_within_jet_bounds
    (u := fun n ↦ χ ∘ u n) (v := χ ∘ v)
    isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ
    (by simp) hO hpoint hsm hbounds
  rw [univ_inter] at hreg
  have hvm := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
    (contMDiffOn_iff_contDiffOn.2 hreg)
    (fun z hz ↦ χ.map_source (hchart z hz))
  refine ⟨hOeq ▸ (hvm.congr fun z hz ↦ (χ.left_inv (hchart z hz)).symm), ?_⟩
  intro K hK hKχ k
  have hKO : K ⊆ O := hOeq.symm ▸ hKχ
  have hall := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    (u := fun n ↦ χ ∘ u n) (v := χ ∘ v)
    isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ
    (by simp) hO hpoint hsm hbounds k
  have hconv : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (χ ∘ u n))
      (iteratedFDeriv ℝ k (χ ∘ v)) atTop O := by
    simpa only [univ_inter, iteratedFDerivWithin_univ] using hall
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hconv.mono hKO)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.local_raw_interior_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.local_raw_interior_jets
