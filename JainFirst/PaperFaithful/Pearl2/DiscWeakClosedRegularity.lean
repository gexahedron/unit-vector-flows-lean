module

public import JainFirst.PaperFaithful.Pearl2.DiscWeakChartChange
public import JainFirst.StableExtraction3BoundaryBubble
import JainFirst.DiscSobolev
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! Interior and boundary bootstrapping of the actual compact-disc
weak equation in a fixed target chart. The smooth disc retains the
physical continuous representative on the entire closed source. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer

open JainFirst.StableExtraction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E H M F H' N V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}
  {J : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompleteSpace V] [FiniteDimensional ℝ V] in
private theorem chartStructure_sq (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {v : V}
    (hv : v ∈ ψ.target) :
    J.chartPushforward ψ.toOpenPartialHomeomorph v * J.chartPushforward ψ.toOpenPartialHomeomorph v = -1 := by
  apply ContinuousLinearMap.ext
  intro w
  change J.chartPushforward ψ.toOpenPartialHomeomorph v (J.chartPushforward ψ.toOpenPartialHomeomorph v w) = -w
  simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
    (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
      ψ.toOpenPartialHomeomorph hv (ψ.mdifferentiableAt (by simp) (ψ.map_target hv))
      (ψ.symm.mdifferentiableAt (by simp) hv) w

/-- A genuine (W^{1,p}) homogeneous Cauchy–Riemann zero on a closed
Lagrangian disc reconstructs a smooth pseudoholomorphic disc. -/
theorem exists_holomorphicDisc_of_chart_weakZero
    (hL : hω.IsLagrangianEmbedding I' j) (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {p : ℝ≥0∞} (hp : 2 < p) (hpf : p ≠ ⊤)
    {u : ℂ → M} (hψ : MapsTo u closedDisc ψ.source) (hb : MapsTo u discBoundary (range j))
    (hw : IsWeakCauchyRiemannOn p closedDisc (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph)
      (fun _ _ ↦ 0) (ψ ∘ u)) :
    ∃ v : HolomorphicDisc I (range j) J, v.val.toFun = u := by
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hAtarget : MapsTo (ψ ∘ u) closedDisc ψ.target := fun _ hz ↦ ψ.map_source (hψ hz)
  have hA : ContDiffOn ℝ ∞ A ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hu : ContinuousOn u closedDisc :=
    (ψ.symm.contMDiffOn.continuousOn.comp hw.continuousOn hAtarget).congr (fun _ hz ↦ (ψ.left_inv (hψ hz)).symm)
  have hwi : IsWeakCauchyRiemannOn p openDisc (fun _ ↦ A) (fun _ _ ↦ 0) (ψ ∘ u) :=
    hw.mono ball_subset_closedBall
  have hCi : ContDiffOn ℝ ∞ (ψ ∘ u) openDisc := by
    have hAS : ContDiffOn ℝ ∞ (fun y : ℂ × V ↦ A y.2) (openDisc ×ˢ ψ.target) :=
      hA.comp (contDiff_snd.contDiffOn (s := openDisc ×ˢ ψ.target)) (fun _ hz ↦ hz.2)
    have hZ : ContDiffOn ℝ ∞ (fun _ : ℂ × V ↦ (0 : V)) (openDisc ×ˢ ψ.target) := contDiffOn_const
    apply TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (Ω := DiscSobolev.disc)
      (W := openDisc ×ˢ ψ.target) (J := fun _ ↦ A) (η := fun _ _ ↦ 0)
      hp (isOpen_ball.prod ψ.open_target) hAS hZ
    · exact fun z hz ↦ ⟨hz, hAtarget (ball_subset_closedBall hz)⟩
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      exact chartStructure_sq ψ (hAtarget (ball_subset_closedBall hz))
    · exact hwi
  have hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u openDisc :=
    (ψ.symm.contMDiffOn.comp hCi.contMDiffOn (hAtarget.mono_left ball_subset_closedBall)).congr
      (fun _ hz ↦ (ψ.left_inv (hψ (ball_subset_closedBall hz))).symm)
  have hC : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u closedDisc := by
    intro x hx
    by_cases hi : x ∈ openDisc
    · exact (hUi.contMDiffAt (isOpen_ball.mem_nhds hi)).contMDiffWithinAt
    have hxn : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
      (le_of_not_gt fun h ↦ hi (mem_ball_zero_iff.2 h))
    have hxne : x ≠ 0 := by
      intro h
      simp [h] at hxn
    obtain ⟨y, hy⟩ := hb (mem_sphere_zero_iff_norm.2 hxn)
    obtain ⟨χ, hχ₀, -, hImage, -, hstd⟩ := exists_lagrangianBoundaryChart hω hJ hL y
    let ρ := halfPlaneRescale x 1
    have hρ : MapsTo ρ boundaryHalfPlane closedDisc := mapsTo_halfPlaneRescale hxn (by norm_num)
    have hρ₀ : ρ 0 = x := by simp [ρ, halfPlaneRescale, Complex.I_ne_zero]
    have hρC : ContinuousOn ρ boundaryHalfPlane :=
      (contDiffOn_halfPlaneRescale (by norm_num : (0 : ℝ) ≤ 1)).continuousOn
    have hcenter : (u ∘ ρ) 0 ∈ χ.source := by simpa only [Function.comp_apply, hρ₀, ← hy] using hχ₀
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hu.comp hρC hρ) 0 (by simp [boundaryHalfPlane]) (χ.open_source.mem_nhds hcenter))
    let Ω : Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
    let S := (Ω : Set ℂ) ∩ boundaryHalfPlane
    let O : Set ℂ := {z | z + Complex.I ≠ 0}
    have hO : IsOpen O := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
    have hSO : S ⊆ O := fun _ hz ↦ add_I_ne_zero_of_im_nonneg hz.2
    have hρ_eq : ρ = fun w : ℂ ↦ x * (Complex.I - w) / (w + Complex.I) := by
      funext w
      simp only [ρ, halfPlaneRescale, ofReal_one, one_mul]
    have hρh : DifferentiableOn ℂ ρ O := by
      intro z hz
      have hn : z + Complex.I ≠ 0 := hz
      have hd := (contDiffAt_mul_I_sub_div_add_I (n := 1) x hn).differentiableAt (by simp)
      rw [hρ_eq]
      exact hd.differentiableWithinAt
    have hρd (z : ℂ) (hz : z ∈ S) : deriv ρ z ≠ 0 := by
      rw [(hasDerivAt_halfPlaneRescale (by norm_num : (0 : ℝ) ≤ 1) hz.2).deriv]
      simpa only [ofReal_one, mul_one, one_mul] using
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) I_ne_zero) hxne)
          (pow_ne_zero 2 (add_I_ne_zero_of_im_nonneg hz.2))
    have hwρ := hw.comp_differentiableOn_homogeneous hO hρh hSO
      ((injOn_halfPlaneRescale hxn (by norm_num : (0 : ℝ) < 1)).mono inter_subset_right)
      hρd (hρ.mono_left inter_subset_right)
      (fun z hz ↦ chartStructure_sq ψ (hAtarget (hρ (interior_subset hz).2)))
    have hsource (z : ℂ) (hz : z ∈ S) : (u ∘ ρ) z ∈ χ.source := hrsub hz
    have hwχ := weakDiscEquation_changeTargetChart J ψ χ
      (u := u ∘ ρ) (hψ.comp (hρ.mono_left inter_subset_right)) hsource hwρ
    have htrace (s : ℝ) (hs : (s : ℂ) ∈ Ω) :
        χ ((u ∘ ρ) s) ∈ boundaryPlane (Module.finrank ℝ F) :=
      (hImage (hsource _ ⟨hs, by simp [boundaryHalfPlane]⟩)).2
        (hb (halfPlaneRescale_mem_discBoundary hxn (by simp)))
    have hsm := (contMDiffOn_boundary_of_adaptedChart χ hp hpf hsource htrace hstd hwχ).1
    let c : ℂ → ℂ := fun z ↦ Complex.I * (x - z) / (x + z)
    have hxx : x + x ≠ 0 := by simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hxne
    have hcA : AnalyticAt ℂ c x := by
      have hi : AnalyticAt ℂ (fun _ : ℂ ↦ Complex.I) x := analyticAt_const
      have hx : AnalyticAt ℂ (fun _ : ℂ ↦ x) x := analyticAt_const
      exact (hi.mul (hx.sub analyticAt_id)).div (hx.add analyticAt_id) hxx
    have hcs : ContDiffAt ℝ ∞ c x := (hcA.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hc₀ : c x = 0 := by simp [c]
    have hcs' : ∀ᶠ z in 𝓝[closedDisc] x, c z ∈ S := by
      have hopen : (Ω : Set ℂ) ∈ 𝓝 (c x) := by
        apply Ω.isOpen.mem_nhds
        change c x ∈ ball 0 r
        rw [hc₀]
        exact mem_ball_self hr
      filter_upwards [hcs.continuousAt.continuousWithinAt hopen, self_mem_nhdsWithin]
        with z hz hzd
      exact ⟨hz, im_I_mul_sub_div_add_nonneg ((mem_closedBall_zero_iff.1 hzd).trans hxn.ge)⟩
    have hdom : closedDisc ∩ c ⁻¹' S ∈ 𝓝[closedDisc] x := inter_mem self_mem_nhdsWithin hcs'
    have hcomp' := (hsm (c x) (hcs'.self_of_nhdsWithin hx)).comp x
      hcs.contMDiffAt.contMDiffWithinAt (show MapsTo c (closedDisc ∩ c ⁻¹' S) S from fun _ hz ↦ hz.2)
    have hcomp := hcomp'.mono_of_mem_nhdsWithin hdom
    have heq : (u ∘ ρ) ∘ c =ᶠ[𝓝[closedDisc] x] u := by
      filter_upwards [nhdsWithin_le_nhds
        ((continuous_const.add continuous_id).continuousAt.eventually_ne hxx)] with z hz
      have hzn : x + z ≠ 0 := by simpa only [Pi.add_apply, id_eq] using hz
      exact congrArg u (by
        simpa only [ρ, halfPlaneRescale, ofReal_one, one_mul, c] using
          mul_I_sub_I_mul_sub_div_add_div_add_I hxne hzn)
    exact hcomp.congr_of_eventuallyEq_of_mem heq.symm hx
  refine ⟨⟨⟨u, hC, hb⟩, ?_⟩, rfl⟩
  intro z hz
  have hDiff := hCi.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have heq := (isWeakCauchyRiemannOn_iff_of_contDiffOn (Ω := DiscSobolev.disc) hDiff
    (hA.continuousOn.comp hDiff.continuousOn (hAtarget.mono_left ball_subset_closedBall))
    continuousOn_const).1 hwi
  let hsource := hψ (ball_subset_closedBall hz)
  have huComp : (ψ.toOpenPartialHomeomorph : M → V) ∘ u = (ψ : M → V) ∘ u := rfl
  have hcr := ((J.toContMDiff ⊤).fderiv_chart_comp_add_eq_zero_iff (ψ := ψ.toOpenPartialHomeomorph)
    ((hUi.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) hsource
    (ψ.mdifferentiableAt (by simp) hsource) (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hsource))).1
      (by simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward, huComp, A] using heq z hz)
  simpa only [mul_one, SmoothAlmostComplexStructure.toContMDiff_apply] using hcr 1

end JainFirst.Floer
