module

public import JainFirst.CompactnessG3dSubsequence
public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Patching disc limits on a compact target

A fixed smooth embedding lets Arzelà–Ascoli produce one limit and one subsequence on the
whole complement of the concentration set. Local smooth retractions recover the
manifold-valued map and its chart derivatives. The Cauchy–Riemann equation then passes to
the limit using spatial convergence of the coordinate fields.
-/

public noncomputable section

open ContinuousLinearMap Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "𝔻" => closedBall (0 : ℂ) 1

variable {E H M W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [I.Boundaryless] in
private theorem fderivWithin_read_extChart {S : Set ℂ} {u : ℂ → M} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S z)
    {p : M} (hp : u z ∈ (extChartAt I p).source) (q : ℂ) :
    fderivWithin ℝ (extChartAt I p ∘ u) S z q =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z q) := by
  have hd := mdifferentiableAt_extChartAt (I := I) (x := p)
    (by simpa only [extChartAt_source I] using hp)
  have hcomp := mfderivWithin_comp (u := univ) z hd.mdifferentiableWithinAt hu
    (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hcomp
  exact DFunLike.congr_fun hcomp (show TangentSpace 𝓘(ℝ, ℂ) z from q)

private theorem chart_derivative_limit {S T : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z)
    (hT : UniqueDiffWithinAt ℝ T z) {u : ℕ → ℂ → M} {v : ℂ → M} {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hu : ∀ n, DifferentiableWithinAt ℝ (e ∘ u n) S z)
    (hv : DifferentiableWithinAt ℝ (e ∘ v) T z)
    (hval : Tendsto (fun n ↦ e (u n z)) atTop (𝓝 (e (v z))))
    (hderiv : Tendsto (fun n ↦ fderivWithin ℝ (e ∘ u n) S z) atTop
      (𝓝 (fderivWithin ℝ (e ∘ v) T z))) :
    Tendsto (fun n ↦ fderivWithin ℝ (extChartAt I (v z) ∘ u n) S z) atTop
      (𝓝 (fderivWithin ℝ (extChartAt I (v z) ∘ v) T z)) := by
  obtain ⟨V, hV, hvV, r, hr, hre⟩ :=
    (he'.isImmersionAt (v z)).exists_contMDiffOn_retraction he
  let χ := extChartAt I (v z)
  let U := V ∩ r ⁻¹' χ.source
  have hχ : IsOpen χ.source := by
    simpa only [χ, extChartAt_source] using (chartAt H (v z)).open_source
  have hU : IsOpen U := hr.continuousOn.isOpen_inter_preimage hV hχ
  have hzU : e (v z) ∈ U := ⟨hvV, by
    show r (e (v z)) ∈ χ.source
    rw [hre _ hvV]
    exact mem_extChartAt_source _⟩
  have hχ' : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := v z))
  have hq : ContDiffOn ℝ 1 (χ ∘ r) U := contMDiffOn_iff_contDiffOn.mp
    ((hχ'.comp (hr.mono inter_subset_left) (fun _ hx ↦ hx.2)).of_le (by simp))
  have hd (A : Set ℂ) (hA : UniqueDiffWithinAt ℝ A z) (f : ℂ → M)
      (hf : DifferentiableWithinAt ℝ (e ∘ f) A z) (hfU : e (f z) ∈ U) :
      fderivWithin ℝ (χ ∘ f) A z =
        (fderiv ℝ (χ ∘ r) (e (f z))).comp (fderivWithin ℝ (e ∘ f) A z) := by
    have hdq := (hq.contDiffAt (hU.mem_nhds hfU)).differentiableAt_one
    have hchain := hdq.hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt
    refine (hchain.congr_of_eventuallyEq ?_ ?_).fderivWithin hA
    · filter_upwards [hf.continuousWithinAt (hV.mem_nhds hfU.1)] with y hy
      exact congrArg χ (hre (f y) hy).symm
    · exact congrArg χ (hre (f z) hfU.1).symm
  rw [hd T hT v hv hzU]
  have hqD : ContinuousAt (fderiv ℝ (χ ∘ r)) (e (v z)) :=
    (hq.contDiffAt (hU.mem_nhds hzU)).continuousAt_fderiv one_ne_zero
  have hc : Continuous (fun p : (W →L[ℝ] E) × (ℂ →L[ℝ] W) ↦ p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  refine ((hc.tendsto _).comp ((hqD.tendsto.comp hval).prodMk_nhds hderiv)).congr' ?_
  filter_upwards [hval.eventually (hU.mem_nhds hzU)] with n hn
  exact (hd S hS (u n) (hu n) hn).symm

/-- Global disc compactness from two local analytic inputs. The small-area estimate is for
relative planar balls whose images fit in a specified metric ball of the smooth embedding.
The derivative equicontinuity input applies after locally uniform convergence and bounds for
the derivatives on compact subsets off the finite set have been obtained. The conclusion
has a single subsequence and finite set, and the limiting equation holds on the closed source
off that set. Spatial C⁰ convergence of the almost complex fields suffices for this last step. -/
theorem exists_C1_subseq_off_finset_of_uniform_disc_estimates
    [CompactSpace M] [FiniteDimensional ℝ W] {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {J : ℕ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ : ∀ n, form.Tames (J n))
    (hJconv : ∀ p : M, ∀ x ∈ (extChartAt I p).target,
      TendstoContDiffAt ℝ 0 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop x)
    {L : Set M} (hL : IsClosed L) {u : ℕ → ℂ → M} {Emax : ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u n) 𝔻)
    (hCR : ∀ n, ∀ z ∈ 𝔻, mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z Complex.I =
      J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z (1 : ℂ)))
    (huL : ∀ n, MapsTo (u n) (sphere 0 1) L)
    (hint : ∀ n, IntegrableOn (boundaryAreaDensity form (u n) 𝔻) 𝔻)
    (hEnergy : ∀ n, ∫ z in 𝔻, boundaryAreaDensity form (u n) 𝔻 z ≤ Emax)
    {η δ B R : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ 𝔻, ∀ r ∈ Ioo 0 R,
      MapsTo (e ∘ u n) (ball x r ∩ 𝔻) (ball (e (u n x)) η) →
      (∫ z in ball x r ∩ 𝔻, boundaryAreaDensity form (u n) 𝔻 z) < δ →
      r ^ 2 * ‖fderivWithin ℝ (e ∘ u n) 𝔻 x‖ ^ 2 ≤
        B * ∫ z in ball x r ∩ 𝔻, boundaryAreaDensity form (u n) 𝔻 z)
    (hjet : ∀ {φ : ℕ → ℕ} {Z : Finset ℂ} {w : ℂ → W},
      StrictMono φ → ContinuousOn w (𝔻 \ ↑Z) → MapsTo w (𝔻 \ ↑Z) (range e) →
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) w atTop (𝔻 \ ↑Z) →
      (∀ K, IsCompact K → K ⊆ 𝔻 \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (e ∘ u (φ n)) 𝔻 z‖ ≤ C) →
      EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) 𝔻) (𝔻 \ ↑Z)) :
    ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M), StrictMono φ ∧ ↑Z ⊆ 𝔻 ∧
      Z.card * min δ ((η / 3) ^ 2 / B) ≤ Emax ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, min δ ((η / 3) ^ 2 / B) ≤
        ∫ y in ball z r ∩ 𝔻, boundaryAreaDensity form (u (φ n)) 𝔻 y) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (𝔻 \ ↑Z) ∧ MapsTo v (sphere 0 1 \ ↑Z) L ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (𝔻 \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) 𝔻)
        (fderivWithin ℝ (e ∘ v) (𝔻 \ ↑Z)) atTop (𝔻 \ ↑Z) ∧
      ∀ z ∈ 𝔻 \ (Z : Set ℂ), mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z Complex.I =
        J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z (1 : ℂ)) := by
  let D := closedBall (0 : ℂ) 1
  have huniq : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall _ _) (by
    change (interior (closedBall (0 : ℂ) 1)).Nonempty
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  let f (n : ℕ) := e ∘ u n
  let a (n : ℕ) := boundaryAreaDensity form (u n) D
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) D :=
    contMDiffOn_iff_contDiffOn.mp
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  have ha (n : ℕ) (z : ℂ) (hz : z ∈ D) : 0 ≤ a n z := by
    change 0 ≤ boundaryAreaDensity form (u n) D z
    rw [boundaryAreaDensity]
    change 0 ≤ form.eval₂ (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) D z (1 : ℂ))
      (mfderivWithin 𝓘(ℝ, ℂ) I (u n) D z Complex.I)
    have hzCR : mfderivWithin 𝓘(ℝ, ℂ) I (u n) D z Complex.I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) D z (1 : ℂ)) := hCR n z hz
    rw [hzCR]
    by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I (u n) D z (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.mp (hJ n)) _ _ h).le
  have hK : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨φ, Z, w, hφ, hZ, hcard, hcost, hw, hwK, hlim, hbd⟩ :=
    exists_locallyUniformlyOn_subseq_off_finset_of_concentration
      (S := D) isClosed_closedBall (convex_closedBall _ _) huniq hK hf
      (fun n z _ ↦ mem_range_self (u n z))
      (lt_min hδ (div_pos (sq_pos_of_pos (div_pos hη (by norm_num))) hB))
      ha hint hEnergy (fun ψ _ z x hz _ hzlim hblow r hr ↦
        eventually_area_ge_of_fderivWithin_tendsto_atTop isClosed_closedBall
          (convex_closedBall _ _) huniq (fun n ↦ hf (ψ n)) (fun n ↦ ha (ψ n))
          (fun n ↦ hint (ψ n)) hη hB hR (fun n ↦ hmv (ψ n)) hz hzlim hblow r hr)
  let T := D \ (Z : Set ℂ)
  have huniqT : UniqueDiffOn ℝ T := huniq.inter Z.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ψ, hψ, hw₁, hlimD⟩ := exists_C1_subseq_of_equicontinuousOn_fderivWithin
    isClosed_closedBall (convex_closedBall _ _) huniq Z (fun n ↦ (hf (φ n)).differentiableOn_one)
    (fun _ hz ↦ hlim.tendsto_at hz) (hjet hφ hw hwK hlim hbd)
    (fun z hz ↦ (hbd {z} isCompact_singleton (singleton_subset_iff.2 hz)).imp
      fun C hC n ↦ hC n z rfl)
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : EqOn (e ∘ v) w T := fun z hz ↦ invFun_eq (hwK hz)
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hlim₀ : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (θ n)) (e ∘ v) atTop T :=
    (hlim.comp_tendsto hψ.tendsto_atTop).congr_right fun z hz ↦ (hev hz).symm
  have hv₁ : ContDiffOn ℝ 1 (e ∘ v) T := hw₁.congr hev
  have hlim₁ : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u (θ n)) D)
      (fderivWithin ℝ (e ∘ v) T) atTop T :=
    hlimD.congr_right fun z hz ↦ (fderivWithin_congr (fun y hy ↦ hev hy) (hev hz)).symm
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v T := by
    intro z hz
    obtain ⟨V, hV, hzV, r, hr, hre⟩ :=
      (he'.isImmersionAt (v z)).exists_contMDiffOn_retraction he
    let S' := T ∩ (e ∘ v) ⁻¹' V
    have h : ContMDiffWithinAt 𝓘(ℝ, ℂ) I 1 (r ∘ (e ∘ v)) S' z :=
      ((hr _ hzV).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp z
        ((contMDiffOn_iff_contDiffOn.mpr hv₁ z hz).mono inter_subset_left) fun _ hy ↦ hy.2
    have hnear : ∀ᶠ y in 𝓝[T] z, e (v y) ∈ V := (hv₁.continuousOn z hz) (hV.mem_nhds hzV)
    exact (h.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hnear)).congr_of_eventuallyEq_of_mem
      (hnear.mono fun y hy ↦ (hre _ hy).symm) hz
  refine ⟨θ, Z, v, hθ, hZ, hcard, fun z hz r hr ↦
    hψ.tendsto_atTop.eventually (hcost z hz r hr), hv, ?_, hlim₀, hlim₁, ?_⟩
  · intro z hz
    have hzT : z ∈ T := ⟨sphere_subset_closedBall hz.1, hz.2⟩
    have hL' : IsClosed (e '' L) :=
      ((isCompact_univ.of_isClosed_subset hL (subset_univ L)).image he.continuous).isClosed
    obtain ⟨y, hy, hy'⟩ := hL'.mem_of_tendsto (hlim₀.tendsto_at hzT)
      (Eventually.of_forall fun n ↦ mem_image_of_mem e (huL (θ n) hz.1))
    exact he.injective hy' ▸ hy
  · intro z hz
    let p := v z
    let χ := extChartAt I p
    have hp : p ∈ χ.source := mem_extChartAt_source _
    have hχ : IsOpen χ.source := by
      simpa only [χ, extChartAt_source] using (chartAt H p).open_source
    have hχc : ContinuousOn χ χ.source := continuousOn_extChartAt p
    have hv₀ := hlim₀.tendsto_at hz
    have hvM : Tendsto (fun n ↦ u (θ n) z) atTop (𝓝 p) := he.isInducing.tendsto_nhds_iff.2 hv₀
    have hsrc : ∀ᶠ n in atTop, u (θ n) z ∈ χ.source := hvM.eventually (hχ.mem_nhds hp)
    have hcoords := chart_derivative_limit (huniq z hz.1) (huniqT z hz)
      he he' (fun n ↦ (hf (θ n)).differentiableOn_one z hz.1)
      (hv₁.differentiableOn_one z hz) hv₀ (hlim₁.tendsto_at hz)
    have hcoeff : Tendsto (fun n ↦ (J (θ n)).inChart p (χ (u (θ n) z))) atTop
        (𝓝 (J₀.inChart p (χ p))) :=
      ((hJconv p _ (χ.map_source hp)).tendsto).comp
        (hθ.tendsto_atTop.prodMk ((hχc.continuousAt (hχ.mem_nhds hp)).tendsto.comp hvM))
    have hceq : ∀ᶠ n in atTop,
        fderivWithin ℝ (χ ∘ u (θ n)) D z Complex.I =
          (J (θ n)).inChart p (χ (u (θ n) z)) (fderivWithin ℝ (χ ∘ u (θ n)) D z 1) := by
      filter_upwards [hsrc] with n hn
      have hread := fderivWithin_read_extChart (huniq z hz.1)
        ((hu (θ n)).mdifferentiableOn (by norm_num) z hz.1) hn
      rw [hread Complex.I, hread 1]
      let q := u (θ n) z
      let d := mfderivWithin 𝓘(ℝ, ℂ) I (u (θ n)) D z
      let dχ := mfderiv I 𝓘(ℝ, E) χ q
      let ξ := d (1 : ℂ)
      have hCR' : d Complex.I = J (θ n) q ξ := hCR (θ n) z hz.1
      have hinv : mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ q) (dχ ξ) = ξ :=
        DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hn) ξ
      have h := (J (θ n)).inChart_extChartAt_apply_eq_mfderiv p hn (dχ ξ)
      change (J (θ n)).inChart p (χ q) (dχ ξ) =
        dχ (J (θ n) q (mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ q) (dχ ξ))) at h
      rw [hinv] at h
      change dχ (d Complex.I) = (J (θ n)).inChart p (χ q) (dχ ξ)
      rw [hCR']
      exact h.symm
    have hc : Continuous (fun p : (E →L[ℝ] E) × (ℂ →L[ℝ] E) ↦ p.1 (p.2 1)) :=
      continuous_fst.clm_apply ((apply ℝ E (1 : ℂ)).continuous.comp continuous_snd)
    have hout := tendsto_nhds_unique_of_eventuallyEq
      (((apply ℝ E Complex.I).continuous.tendsto _).comp hcoords)
      ((hc.tendsto _).comp (hcoeff.prodMk_nhds hcoords)) hceq
    have hread := fderivWithin_read_extChart (huniqT z hz)
      (hv.mdifferentiableOn one_ne_zero z hz) hp
    change fderivWithin ℝ (χ ∘ v) T z Complex.I =
      J₀.inChart p (χ p) (fderivWithin ℝ (χ ∘ v) T z 1) at hout
    rw [hread Complex.I, hread 1, mfderiv_extChartAt_self, J₀.inChart_extChartAt_self] at hout
    exact hout

end JainFirst
