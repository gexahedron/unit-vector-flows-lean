module

public import JainFirst.StableExtraction3Source
public import JainFirst.StableExtraction3BoundaryRegularity
public import JainFirst.StableExtraction2Rescaling
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Smooth nonconstant limits of normalized half-plane curves

Compact first-derivative bounds give a C¹ subsequence on the entire closed half-plane.
The boundary bootstrap makes its limit smooth, and a positive normalized derivative
at a converging sequence of points makes that limit nonconstant. Local area convergence
is a conclusion. No subsequence or limiting curve is supplied as a premise.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

private theorem compact_bound_of_eventual
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {f : ℕ → ℂ → V}
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) S)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (hbd : ∃ B, ∀ᶠ n in atTop, ∀ z ∈ K, ‖fderivWithin ℝ (f n) S z‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ K, ‖fderivWithin ℝ (f n) S z‖ ≤ B := by
  classical
  choose b hb using fun n ↦ hK.exists_bound_of_continuousOn
    (((hf n).continuousOn_fderivWithin hS le_rfl).mono hKS)
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  let C := ∑ n ∈ Finset.range N, max (b n) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ ↦ le_max_right _ _
  refine ⟨max B 0 + C, fun n z hz ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn z hz).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hC))
  · have hbC : max (b n) 0 ≤ C := Finset.single_le_sum
      (fun i _ ↦ le_max_right (b i) 0) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
    exact (hb n z hz).trans ((le_max_left _ _).trans
      (hbC.trans (le_add_of_nonneg_left (le_max_right _ _))))

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- Uniform compact first-derivative bounds give a smooth half-plane limit for
varying structures and a compact Lagrangian boundary. Embedded values, first
within derivatives and all compact-subset area integrals converge along one subsequence. -/
theorem exists_smooth_halfPlane_limit_of_compact_derivative_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) boundaryHalfPlane)
    (hcr : ∀ n, ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z : ℂ, z.im = 0 → u n z ∈ range j)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane → ∃ C, ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v boundaryHalfPlane ∧
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z I =
          J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → v z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop boundaryHalfPlane ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ u (σ n)) boundaryHalfPlane)
        (fderivWithin ℝ (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane ∧
      ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
        Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u (σ n)) boundaryHalfPlane z)
          atTop (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z)) := by
  have hclosed : IsClosed boundaryHalfPlane := isClosed_le continuous_const continuous_im
  have huniq : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hbdAll : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C := fun K hK hKS ↦
    compact_bound_of_eventual huniq
      (fun n ↦ contMDiffOn_iff_contDiffOn.1
        ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num))))
      hK hKS (hbd K hK hKS)
  have hjet : ∀ {φ : ℕ → ℕ} {w : ℂ → W}, StrictMono φ →
      ContinuousOn w boundaryHalfPlane → MapsTo w boundaryHalfPlane (range e) →
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) w atTop boundaryHalfPlane →
      EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) boundaryHalfPlane)
        boundaryHalfPlane := by
    intro φ w hφ hw hwM hlim x hx
    have hc : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
        TendstoContDiffAt ℝ 3 (fun n ↦ (J (φ n)).inChart p) (J₀.inChart p) atTop y :=
      fun p y hy ↦ tendstoContDiffAt_iff.2 fun k hk ↦
        ((hconv p y hy).tendsto_iteratedFDeriv hk).comp
          (hφ.tendsto_atTop.prodMap tendsto_id)
    have hb : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane → ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (e ∘ u (φ n)) boundaryHalfPlane z‖ ≤ C :=
      fun K hK hKS ↦ (hbdAll K hK hKS).imp fun C hC n ↦ hC (φ n)
    by_cases hx₀ : x.im = 0
    · have hwL : w x ∈ range (e ∘ j) :=
        (isCompact_range (he.continuous.comp hL.isImmersion.contMDiff.continuous)).isClosed
          |>.mem_of_tendsto (hlim.tendsto_at hx) (Eventually.of_forall fun n ↦ by
            obtain ⟨a, ha⟩ := huL (φ n) x hx₀
            exact ⟨a, congrArg e ha⟩)
      obtain ⟨a, ha⟩ := hwL
      change e (j a) = w x at ha
      suffices ht : EquicontinuousWithinAt
          (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) boundaryHalfPlane)
          (boundaryHalfPlane ∩ univ) x by simpa only [inter_univ] using ht
      apply HigherConvergence.equicontinuousWithinAt_embedded_fderivWithin_of_boundary_halfPlane
        (Ω := univ) he he' hL hJ₀ isOpen_univ (mem_univ x) hx₀ a
        (fun n ↦ by simpa using hu (φ n)) (fun n z hz ↦ hcr (φ n) z hz.1)
        (fun n z _ hz ↦ huL (φ n) z hz) (hc (j a))
        (fun K hK hKS ↦ hb K hK (fun z hz ↦ (hKS hz).1))
      simpa only [inter_univ, ha, Function.comp_def] using
        HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hlim (hw x hx)
    · have hxi : x ∈ interior boundaryHalfPlane := by
        rw [show boundaryHalfPlane = {z : ℂ | 0 ≤ z.im} from rfl,
          interior_setOfPred_le_im]
        exact lt_of_le_of_ne hx (Ne.symm hx₀)
      have h := JainFirst.equicontinuousWithinAt_embedded_fderivWithin_of_interior_source
        he he' huniq (Z := ∅) (fun n ↦ hu (φ n)) (fun n ↦ hcr (φ n))
        (fun p y hy ↦ (hc p y hy).of_le (by decide : 1 ≤ 3))
        (by simpa using hw) (by simpa using hwM) (by simpa using hlim)
        (fun K hK hKS ↦ hb K hK (by simpa using hKS)) (by simpa using hxi)
      simpa using h
  obtain ⟨σ, v, hσ, hv, hval, hder, hvcr⟩ :=
    exists_C1_subseq_of_closedSource_derivative_equicontinuity he he' hclosed
      (convex_halfSpace_im_ge 0) huniq
      (fun p y hy ↦ (hconv p y hy).of_le (by decide : 0 ≤ 3)) hu hcr hbdAll hjet
  have hvL : ∀ z : ℂ, z.im = 0 → v z ∈ range j := by
    intro z hz
    have h := (isCompact_range (he.continuous.comp hL.isImmersion.contMDiff.continuous)).isClosed
      |>.mem_of_tendsto (hval.tendsto_at hz.ge) (Eventually.of_forall fun n ↦ by
        obtain ⟨a, ha⟩ := huL (σ n) z hz
        exact ⟨a, congrArg e ha⟩)
    obtain ⟨a, ha⟩ := h
    exact ⟨a, he.injective ha⟩
  have hvsm := contMDiffOn_of_contMDiffOn_one_lagrangian_halfPlane hL hJ₀
    isOpen_univ (by simpa using hv) (fun z hz ↦ hvcr z hz.1) (fun z _ ↦ hvL z)
  refine ⟨σ, v, hσ, by simpa using hvsm, hvcr, hvL, hval, hder, ?_⟩
  exact fun K hK hKS ↦ tendsto_setIntegral_areaDensity_of_embedded_C1 form he he'
    huniq huniq Subset.rfl (fun n ↦ (hu (σ n)).of_le (by norm_num)) hv hval hder hK hKS

/-- Positive normalized derivatives at converging half-plane points are retained
by C¹ extraction. The resulting smooth limit is nonconstant, including when the
normalization points approach the real edge. -/
theorem exists_nonconstant_smooth_halfPlane_limit_of_normalized_derivatives
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) boundaryHalfPlane)
    (hcr : ∀ n, ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z : ℂ, z.im = 0 → u n z ∈ range j)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane → ∃ C, ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    {p : ℕ → ℂ} {p₀ : ℂ} (hp : ∀ n, p n ∈ boundaryHalfPlane)
    (hp₀ : p₀ ∈ boundaryHalfPlane) (hplim : Tendsto p atTop (𝓝 p₀))
    {η : ℝ} (hη : 0 < η)
    (hnorm : ∀ᶠ n in atTop, η ≤ ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane (p n)‖) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v boundaryHalfPlane ∧
      (∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y) ∧
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z I =
          J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → v z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop boundaryHalfPlane ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ u (σ n)) boundaryHalfPlane)
        (fderivWithin ℝ (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane ∧
      ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
        Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u (σ n)) boundaryHalfPlane z)
          atTop (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z)) := by
  obtain ⟨σ, v, hσ, hv, hvcr, hvL, hval, hder, harea⟩ :=
    exists_smooth_halfPlane_limit_of_compact_derivative_bounds
      he he' hL hJ₀ hconv hu hcr huL hbd
  have huniq : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hev : ContDiffOn ℝ 1 (e ∘ v) boundaryHalfPlane := contMDiffOn_iff_contDiffOn.1
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp)))
  have hpσ : Tendsto (p ∘ σ) atTop (𝓝[boundaryHalfPlane] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hplim.comp hσ.tendsto_atTop,
      Eventually.of_forall fun n ↦ hp (σ n)⟩
  have hd := (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hp₀ hder
    (hev.continuousOn_fderivWithin huniq le_rfl p₀ hp₀)).comp
      (tendsto_id.prodMk hpσ)
  have hpositive : η ≤ ‖fderivWithin ℝ (e ∘ v) boundaryHalfPlane p₀‖ :=
    ge_of_tendsto hd.norm (hσ.tendsto_atTop.eventually hnorm)
  have hnc : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y := by
    by_contra! hconst
    have heq : EqOn (e ∘ v) (fun _ ↦ e (v p₀)) boundaryHalfPlane :=
      fun z hz ↦ congrArg e (hconst z hz p₀ hp₀)
    have hzero : fderivWithin ℝ (e ∘ v) boundaryHalfPlane p₀ = 0 := by
      rw [fderivWithin_congr heq (heq hp₀)]
      exact fderivWithin_const_apply (𝕜 := ℝ) (s := boundaryHalfPlane) (x := p₀) (e (v p₀))
    rw [hzero, norm_zero] at hpositive
    exact hη.not_ge hpositive
  exact ⟨σ, v, hσ, hv, hnc, hvcr, hvL, hval, hder, harea⟩

end JainFirst.StableExtraction
