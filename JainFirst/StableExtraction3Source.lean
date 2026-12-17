module

public import JainFirst.StableExtraction3Interior
public import JainFirst.HigherConvergenceJets
public import JainFirst.UniformEllipticHalfPlane
public import JainFirst.StableExtraction2Area
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# C¹ extraction on closed convex planar sources

Local first-derivative bounds give a common subsequence of embedded values.
Interior and adapted boundary estimates then give a common C¹ subsequence.
The same argument applies to the plane and to the closed upper half-plane.
-/

public noncomputable section

open ContinuousLinearMap Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

private theorem exists_relative_subsequence {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [PseudoMetricSpace Y]
    {S : Set X} (hS : IsClosed S) (Z : Finset X)
    {f : ℕ → X → Y} (h : EquicontinuousOn f (S \ ↑Z))
    (hK : ∀ x ∈ S \ (Z : Set X), ∃ K, IsCompact K ∧ ∀ n, f n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g (S \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ ↑Z) := by
  classical
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let U : Set S := Subtype.val ⁻¹' (↑Z : Set X)ᶜ
  have hU : IsOpen U := Z.finite_toSet.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hm : MapsTo (Subtype.val : S → X) U (S \ ↑Z) := fun x hx ↦ ⟨x.2, hx⟩
  have he : EquicontinuousOn (fun n (x : S) ↦ f n x) U := by
    intro x hx
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    exact (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin hm).eventually
      (Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 (h x (hm hx)) ε hε)
  obtain ⟨φ, hφ, v, hv⟩ :=
    he.exists_strictMono_tendstoLocallyUniformlyOn hU (fun x hx ↦ hK x (hm hx))
  let g : X → Y := fun x ↦ if hx : x ∈ S then v ⟨x, hx⟩ else f 0 x
  have hconv : TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ ↑Z) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    let a : ↥(S \ (Z : Set X)) → S := fun x ↦ ⟨x, x.2.1⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    have hmaps : MapsTo a univ U := fun x _ ↦ x.2.2
    have hc := hv.comp a hmaps ha.continuousOn
    rw [tendstoLocallyUniformlyOn_univ] at hc
    have hg : (fun x : ↥(S \ (Z : Set X)) ↦ g x) = v ∘ a :=
      funext fun x ↦ dite_eq_left x.2.1
    change TendstoLocallyUniformly _ (fun x : ↥(S \ (Z : Set X)) ↦ g x) _
    rw [hg]
    exact hc
  exact ⟨φ, g, hφ,
    hconv.continuousOn (Eventually.of_forall fun n ↦ h.continuousOn (φ n)).frequently, hconv⟩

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

private theorem source_chart_derivative_limit {S T : Set ℂ} {z : ℂ}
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

/-- Compact first-derivative bounds and derivative equicontinuity after value
extraction give a manifold-valued C¹ limit on any closed convex planar source.
The within Cauchy–Riemann equation passes to that same limit. -/
theorem exists_C1_subseq_of_closedSource_derivative_equicontinuity
    [CompactSpace M] [FiniteDimensional ℝ W] {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {J : ℕ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJconv : ∀ p : M, ∀ x ∈ (extChartAt I p).target,
      TendstoContDiffAt ℝ 0 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop x)
    {u : ℕ → ℂ → M} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u n) S)
    (hCR : ∀ n, ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I (u n) S z Complex.I =
      J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) S z (1 : ℂ)))
    (hbd : ∀ K, IsCompact K → K ⊆ S → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) S z‖ ≤ C)
    (hjet : ∀ {φ : ℕ → ℕ} {w : ℂ → W}, StrictMono φ → ContinuousOn w S →
      MapsTo w S (range e) →
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) w atTop S →
      EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) S) S) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → M), StrictMono φ ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 1 v S ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop S ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) S)
        (fderivWithin ℝ (e ∘ v) S) atTop S ∧
      ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I v S z Complex.I =
        J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v S z (1 : ℂ)) := by
  let f (n : ℕ) := e ∘ u n
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  have hequi := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
    hS hconv (fun n ↦ (hf n).differentiableOn_one) hbd
  have hK : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨φ, w, hφ, hw, hlim⟩ := exists_relative_subsequence hS (∅ : Finset ℂ)
    (by simpa only [Finset.coe_empty, sdiff_empty, f, Function.comp_def] using hequi)
    (fun x _ ↦ ⟨range e, hK, fun n ↦ mem_range_self (u n x)⟩)
  simp only [Finset.coe_empty, sdiff_empty] at hw hlim
  have hwK : MapsTo w S (range e) := fun x hx ↦
    hK.isClosed.mem_of_tendsto (hlim.tendsto_at hx)
      (Eventually.of_forall fun n ↦ mem_range_self (u (φ n) x))
  obtain ⟨ψ, hψ, hw₁, hlimD⟩ := exists_C1_subseq_of_equicontinuousOn_fderivWithin
    hS hconv huniq (∅ : Finset ℂ) (fun n ↦ (hf (φ n)).differentiableOn_one)
    (fun x hx ↦ hlim.tendsto_at hx.1) (by simpa using hjet hφ hw hwK hlim)
    (fun x hx ↦ (hbd {x} isCompact_singleton (singleton_subset_iff.2 hx.1)).imp
      fun C hC n ↦ hC (φ n) x rfl)
  simp only [Finset.coe_empty, sdiff_empty] at hw₁ hlimD
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : EqOn (e ∘ v) w S := fun z hz ↦ invFun_eq (hwK hz)
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hlim₀ : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (θ n)) (e ∘ v) atTop S :=
    (hlim.comp_tendsto hψ.tendsto_atTop).congr_right fun z hz ↦ (hev hz).symm
  have hv₁ : ContDiffOn ℝ 1 (e ∘ v) S := hw₁.congr hev
  have hlim₁ : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u (θ n)) S)
      (fderivWithin ℝ (e ∘ v) S) atTop S :=
    hlimD.congr_right fun z hz ↦ (fderivWithin_congr (fun y hy ↦ hev hy) (hev hz)).symm
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v S := by
    intro z hz
    obtain ⟨V, hV, hzV, r, hr, hre⟩ :=
      (he'.isImmersionAt (v z)).exists_contMDiffOn_retraction he
    let S' := S ∩ (e ∘ v) ⁻¹' V
    have h : ContMDiffWithinAt 𝓘(ℝ, ℂ) I 1 (r ∘ (e ∘ v)) S' z :=
      ((hr _ hzV).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp z
        ((contMDiffOn_iff_contDiffOn.mpr hv₁ z hz).mono inter_subset_left) fun _ hy ↦ hy.2
    have hnear : ∀ᶠ y in 𝓝[S] z, e (v y) ∈ V := (hv₁.continuousOn z hz) (hV.mem_nhds hzV)
    exact (h.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hnear)).congr_of_eventuallyEq_of_mem
      (hnear.mono fun y hy ↦ (hre _ hy).symm) hz
  refine ⟨θ, v, hθ, hv, hlim₀, hlim₁, ?_⟩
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
    have hcoords := source_chart_derivative_limit (huniq z hz) (huniq z hz)
      he he' (fun n ↦ (hf (θ n)).differentiableOn_one z hz)
      (hv₁.differentiableOn_one z hz) hv₀ (hlim₁.tendsto_at hz)
    have hcoeff : Tendsto (fun n ↦ (J (θ n)).inChart p (χ (u (θ n) z))) atTop
        (𝓝 (J₀.inChart p (χ p))) :=
      ((hJconv p _ (χ.map_source hp)).tendsto).comp
        (hθ.tendsto_atTop.prodMk ((hχc.continuousAt (hχ.mem_nhds hp)).tendsto.comp hvM))
    have hceq : ∀ᶠ n in atTop,
        fderivWithin ℝ (χ ∘ u (θ n)) S z Complex.I =
          (J (θ n)).inChart p (χ (u (θ n) z)) (fderivWithin ℝ (χ ∘ u (θ n)) S z 1) := by
      filter_upwards [hsrc] with n hn
      have hread := fderivWithin_read_extChart (huniq z hz)
        ((hu (θ n)).mdifferentiableOn (by norm_num) z hz) hn
      rw [hread Complex.I, hread 1]
      let q := u (θ n) z
      let d := mfderivWithin 𝓘(ℝ, ℂ) I (u (θ n)) S z
      let dχ := mfderiv I 𝓘(ℝ, E) χ q
      let ξ := d (1 : ℂ)
      have hCR' : d Complex.I = J (θ n) q ξ := hCR (θ n) z hz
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
    have hread := fderivWithin_read_extChart (huniq z hz)
      (hv.mdifferentiableOn one_ne_zero z hz) hp
    change fderivWithin ℝ (χ ∘ v) S z Complex.I =
      J₀.inChart p (χ p) (fderivWithin ℝ (χ ∘ v) S z 1) at hout
    rw [hread Complex.I, hread 1, mfderiv_extChartAt_self, J₀.inChart_extChartAt_self] at hout
    exact hout


end JainFirst.StableExtraction
