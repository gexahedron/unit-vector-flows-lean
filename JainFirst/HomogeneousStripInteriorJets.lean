module

public import JainFirst.StripBubble3ManifoldJets
public import JainFirst.StripBubble4Regularity
public import JainFirst.StripBubble2Native
import all JainFirst.StripBubbleEnergy
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Interior higher convergence for the actual native strip-time family

The tight local chart argument uses the complete source-dependent coefficient
`freezeSmooth z.im`. It applies to the untwisted Hamiltonian strips without
changing their nonconstant strip-time family.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- Local derivatives of every order converge for the actual homogeneous equation
with smooth strip-time-dependent coefficients. The first derivative estimate and
value convergence are the only limiting hypotheses. -/
theorem higher_convergence_native_interior_timeDependent
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
    {v : ℂ → M} (hv : ContinuousOn v Ω)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop Ω)
    (hgrad : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderiv ℝ (e ∘ (u n).complexMap) z‖ ≤ B) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v Ω ∧
      ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u n).complexMap))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop
        (Ω ∩ v ⁻¹' (extChartAt I p).source) := by
  let J (z : ℂ) := D.complexStructure.freezeSmooth z.im
  have hA (p : M) : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target) := by
    have ha : ContDiff ℝ ∞ (fun q : ℂ × E ↦ (q.1.im, q.2)) :=
      (Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo (fun q : ℂ × E ↦ (q.1.im, q.2))
        (univ ×ˢ (extChartAt I p).target) (univ ×ˢ (extChartAt I p).target) :=
      fun q hq ↦ ⟨mem_univ _, hq.2⟩
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using
      (contDiffOn_native_structure_inChart D p).comp ha.contDiffOn hm
  have hcharts (p : M) :
      let χ := extChartAt I p
      let O := Ω ∩ v ⁻¹' χ.source
      ContDiffOn ℝ ∞ (χ ∘ v) O ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (χ ∘ (u n).complexMap))
          (iteratedFDeriv ℝ k (χ ∘ v)) atTop O := by
    let χ := extChartAt I p
    let O := Ω ∩ v ⁻¹' χ.source
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
      simpa only [χ, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := p)
    have hO : IsOpen O := hv.isOpen_inter_preimage hΩ (isOpen_extChartAt_source p)
    have hjoint (x : ℂ) (hx : x ∈ O) :
        Tendsto (fun q : ℕ × ℂ ↦ (u q.1).complexMap q.2)
          (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
      have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx.1 hval
        (hv x hx.1)
      rwa [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx.1)] at h
    have hbounds : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ univ ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (χ ∘ (u n).complexMap) univ z‖ ≤ B := by
      intro x hx
      have hc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ χ.target) :
          TendstoContDiffAt ℝ k (fun (_ : ℕ) (a : ℂ × E) ↦ (J a.1).inChart p a.2)
            (fun a : ℂ × E ↦ (J a.1).inChart p a.2) atTop q :=
        (((hA p).contDiffAt
          ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)).of_le
            (show (k : ℕ∞ω) ≤ ∞ by simp)).tendstoContDiffAt_const
      obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
        (J := fun _ ↦ J) he he' hΩ hx.2.1 (fun n ↦ (u n).complexMap_smoothOn hΩS)
        (fun n z hz ↦ (u n).complexMap_equation hH (hΩS hz))
        p (v x) hx.2.2 (fun _ ↦ hA p) (hA p) hc hgrad
        (he.continuous.continuousAt.tendsto.comp (hjoint x hx.2))
      refine ⟨r, hr, fun k ↦ ?_⟩
      obtain ⟨B, hB⟩ := hb k
      exact ⟨B, hB.mono fun n hn z hz ↦ by
        simpa only [iteratedFDerivWithin_univ] using hn z hz.2⟩
    have hsm : ∀ x ∈ univ ∩ O, ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (χ ∘ (u n).complexMap) (univ ∩ ball x r) := by
      intro x hx
      obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
        ((hjoint x hx.2).eventually ((isOpen_extChartAt_source p).mem_nhds hx.2.2))
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and (hΩ.mem_nhds hx.2.1))
      refine ⟨r, hr, hP.mono fun n hn ↦ ?_⟩
      exact contMDiffOn_iff_contDiffOn.1
        (hχ.comp ((u n).complexMap_smoothOn (fun z hz ↦ hΩS (hrV hz.2).2))
          (fun z hz ↦ hnear hn (hrV hz.2).1))
    have hpoint (z : ℂ) (hz : z ∈ univ ∩ O) :
        Tendsto (fun n ↦ (χ ∘ (u n).complexMap) z) atTop (𝓝 ((χ ∘ v) z)) :=
      (hχ.continuousOn.continuousAt ((isOpen_extChartAt_source p).mem_nhds hz.2.2)).tendsto.comp
        (hval.tendsto_at hz.2.1)
    change ContDiffOn ℝ ∞ (χ ∘ v) O ∧ _
    refine ⟨?_, fun k ↦ ?_⟩
    · simpa only [univ_inter] using HigherConvergence.contDiffOn_of_local_within_jet_bounds
        isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ (by simp)
        hO hpoint hsm hbounds
    · simpa only [univ_inter, iteratedFDerivWithin_univ] using
        HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
          isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ (by simp)
          hO hpoint hsm hbounds k
  refine ⟨?_, fun p ↦ (hcharts p).2⟩
  apply contMDiffOn_of_locally_contMDiffOn
  intro x hx
  let χ := extChartAt I (v x)
  let O := Ω ∩ v ⁻¹' χ.source
  have hO : IsOpen O := hv.isOpen_inter_preimage hΩ (isOpen_extChartAt_source (v x))
  have hreg : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v O := by
    apply ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (v x)).comp
      (contMDiffOn_iff_contDiffOn.2 (hcharts (v x)).1)
      (fun z hz ↦ χ.map_source hz.2)).congr
    exact fun z hz ↦ (χ.left_inv hz.2).symm
  exact ⟨O, hO, ⟨hx, mem_extChartAt_source (v x)⟩, hreg.mono inter_subset_right⟩

end JainFirst.Floer
