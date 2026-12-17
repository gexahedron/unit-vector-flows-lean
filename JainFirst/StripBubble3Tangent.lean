module

public import JainFirst.StripBubble3ManifoldJets
import all Mathlib.Topology.VectorBundle.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Intrinsic derivative convergence from canonical chart convergence

The actual tangent-bundle topology is read by the trivialization at the limiting
value. Its fibre coordinate is exactly the derivative of that canonical chart.
Thus canonical C¹ convergence supplies the intrinsic premise used in CPA2.
-/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

variable {X E H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- Convergence in a canonical target chart of values and first derivatives
implies convergence in the actual tangent bundle. Differentiability of the
approximating maps is required only eventually at the evaluation point. -/
theorem tendsto_tangent_of_chart_derivatives
    {ι : Type*} {l : Filter ι} {u : ι → X → M} {v : X → M} {x : X}
    (hu : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, X) I (u n) x)
    (hv : MDifferentiableAt 𝓘(ℝ, X) I v x)
    (hval : Tendsto (fun n ↦ u n x) l (𝓝 (v x)))
    (hder : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v x) ∘ u n) x) l
      (𝓝 (fderiv ℝ (extChartAt I (v x) ∘ v) x))) (a : X) :
    Tendsto (fun n ↦ (⟨u n x, mfderiv 𝓘(ℝ, X) I (u n) x a⟩ : TangentBundle I M)) l
      (𝓝 ⟨v x, mfderiv 𝓘(ℝ, X) I v x a⟩) := by
  let T := trivializationAt E (TangentSpace I) (v x)
  have hxT : v x ∈ T.baseSet := mem_chart_source H (v x)
  have hread (f : X → M) (hf : MDifferentiableAt 𝓘(ℝ, X) I f x)
      (hfT : f x ∈ T.baseSet) :
      (T (⟨f x, mfderiv 𝓘(ℝ, X) I f x a⟩ : TangentBundle I M)).2 =
        fderiv ℝ (extChartAt I (v x) ∘ f) x a := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ T hfT,
      TangentBundle.continuousLinearMapAt_trivializationAt hfT]
    have hchain := mfderiv_comp x (mdifferentiableAt_extChartAt hfT) hf
    rw [mfderiv_eq_fderiv] at hchain
    exact (DFunLike.congr_fun hchain a).symm
  apply (T.tendsto_nhds_iff (T.mem_source.2 hxT)).2
  refine ⟨hval, ?_⟩
  rw [hread v hv hxT]
  refine (((ContinuousLinearMap.apply ℝ E a).continuous.tendsto _).comp hder).congr' ?_
  filter_upwards [hu, hval.eventually (T.open_baseSet.mem_nhds hxT)] with n hn hnT
  exact (hread (u n) hn hnT).symm

/-- Canonical chart C¹ convergence also gives convergence of the full derivative
in any fixed smooth target map, in particular the chosen target embedding. -/
theorem tendsto_comp_fderiv_of_chart_derivatives
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {ι : Type*} {l : Filter ι} {u : ι → X → M} {v : X → M} {x : X}
    (hu : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, X) I (u n) x)
    (hv : MDifferentiableAt 𝓘(ℝ, X) I v x)
    (hval : Tendsto (fun n ↦ u n x) l (𝓝 (v x)))
    (hder : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v x) ∘ u n) x) l
      (𝓝 (fderiv ℝ (extChartAt I (v x) ∘ v) x))) :
    Tendsto (fun n ↦ fderiv ℝ (e ∘ u n) x) l (𝓝 (fderiv ℝ (e ∘ v) x)) := by
  let χ := extChartAt I (v x)
  let q := e ∘ χ.symm
  have hq : ContDiffOn ℝ ∞ q χ.target := contMDiffOn_iff_contDiffOn.1
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (v x)))
  have hread (f : X → M) (hf : MDifferentiableAt 𝓘(ℝ, X) I f x)
      (hfχ : f x ∈ χ.source) :
      fderiv ℝ (e ∘ f) x = (fderiv ℝ q (χ (f x))).comp
        (fderiv ℝ (χ ∘ f) x) := by
    have hdq := (hq.contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (χ.map_source hfχ))).differentiableAt (by simp)
    have hdχ := (mdifferentiableAt_extChartAt (I := I) (x := v x)
      (by simpa only [χ, extChartAt_source] using hfχ)).comp x hf
    have heq : q ∘ (χ ∘ f) =ᶠ[𝓝 x] e ∘ f := by
      filter_upwards [hf.continuousAt.eventually
        ((isOpen_extChartAt_source _).mem_nhds hfχ)] with y hy
      exact congrArg e (χ.left_inv hy)
    rw [← heq.fderiv_eq, fderiv_comp x hdq (mdifferentiableAt_iff_differentiableAt.1 hdχ)]
    rfl
  have hxχ : v x ∈ χ.source := mem_extChartAt_source _
  have hχval := ((continuousOn_extChartAt (v x)).continuousAt
    ((isOpen_extChartAt_source _).mem_nhds hxχ)).tendsto.comp hval
  have hqD := (hq.contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (χ.map_source hxχ))).continuousAt_fderiv (by simp)
  have hcc : Continuous (fun p : (E →L[ℝ] W) × (X →L[ℝ] E) ↦ p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  rw [hread v hv hxχ]
  refine ((hcc.tendsto _).comp ((hqD.tendsto.comp hχval).prodMk_nhds hder)).congr' ?_
  filter_upwards [hu, hval.eventually ((isOpen_extChartAt_source _).mem_nhds hxχ)]
    with n hn hnχ
  exact (hread (u n) hn hnχ).symm

omit [I.Boundaryless] in
/-- Intrinsic C¹ convergence is preserved by a fixed real continuous linear
change of source coordinates. -/
theorem tendsto_tangent_precomp_linearEquiv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : Y ≃L[ℝ] X)
    {ι : Type*} {l : Filter ι} {u : ι → X → M} {v : X → M} {x : Y}
    (hu : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, X) I (u n) (g x))
    (hv : MDifferentiableAt 𝓘(ℝ, X) I v (g x))
    (hC1 : ∀ a, Tendsto
      (fun n ↦ (⟨u n (g x), mfderiv 𝓘(ℝ, X) I (u n) (g x) a⟩ : TangentBundle I M)) l
      (𝓝 ⟨v (g x), mfderiv 𝓘(ℝ, X) I v (g x) a⟩)) (a : Y) :
    Tendsto (fun n ↦ (⟨(u n ∘ g) x,
      mfderiv 𝓘(ℝ, Y) I (u n ∘ g) x a⟩ : TangentBundle I M)) l
      (𝓝 ⟨(v ∘ g) x, mfderiv 𝓘(ℝ, Y) I (v ∘ g) x a⟩) := by
  have hg : MDifferentiableAt 𝓘(ℝ, Y) 𝓘(ℝ, X) g x :=
    (g.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Y) 𝓘(ℝ, X) ∞ g).mdifferentiableAt (by simp)
  have hread (f : X → M) (hf : MDifferentiableAt 𝓘(ℝ, X) I f (g x)) :
      mfderiv 𝓘(ℝ, Y) I (f ∘ g) x a = mfderiv 𝓘(ℝ, X) I f (g x) (g a) := by
    rw [mfderiv_comp x hf hg, mfderiv_eq_fderiv, g.fderiv]
    rfl
  rw [hread v hv]
  refine (hC1 (g a)).congr' ?_
  filter_upwards [hu] with n hn
  exact congrArg (fun b : TangentSpace I (u n (g x)) ↦
    (⟨u n (g x), b⟩ : TangentBundle I M)) (hread (u n) hn).symm

end JainFirst.StripCompactness
