module

public import JainFirst.StableExtraction3BoundaryBubble
public import JainFirst.StableExtraction3DiscTransport
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# The reparametrized C¹ component in the boundary branch

The normalized finite-distance Hofer branch supplies an actual smooth nonconstant
half-plane limit. Its compact area limits prove finite total area, closedness
permits compactification, and the fixed Cayley source change gives the required
embedded C¹ convergence after genuine closed-disc automorphisms.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- The normalized finite-distance boundary branch produces a nonconstant
full-area disc with embedded C¹ convergence off `1` after genuine automorphisms.
Neither a limiting curve nor convergence nor finite total area is an input. -/
theorem exists_disc_C1_component_of_normalized_boundary_rescaling
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n)) {A : ℝ}
    (harea : ∀ n, (u n).val.area form ≤ A)
    (hdisc : ∀ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant → A ≤ d.val.area form)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {b : ℝ}
    (hc : ∀ n, c n ∈ Floer.closedDisc) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop) (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖ = 1 ∧
      ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (ρ : ℕ → Floer.DiscAutomorphism)
      (d : Floer.HolomorphicDisc Iₘ (range j) J₀),
      StrictMono σ ∧ d.val.Nonconstant ∧ d.val.area form = A ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val ∘ (ρ n).toFun)
        (e ∘ d.val) atTop (Floer.closedDisc \ ({1} : Set ℂ)) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘ (ρ n).toFun) Floer.closedDisc)
        (fderivWithin ℝ (e ∘ d.val) (Floer.closedDisc \ ({1} : Set ℂ))) atTop
          (Floer.closedDisc \ ({1} : Set ℂ)) := by
  obtain ⟨σ, v, hσ, hv, hnc, hcr, hvL, hval, hder, hlim⟩ :=
    exists_nonconstant_halfPlane_limit_of_normalized_disc_rescaling he he' hL hJ₀ hconv
      u hc hε hε₀ hR hb hgap hscale
  have hnn (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      0 ≤ boundaryAreaDensity form v boundaryHalfPlane z := by
    rw [boundaryAreaDensity, hcr z hz]
    by_cases h : mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ₀) _ _ h).le
  obtain ⟨hi, hle⟩ := integrableOn_and_integral_le_of_local_area_limits
    (show IsClosed boundaryHalfPlane from isClosed_le continuous_const continuous_im)
    (continuousOn_boundaryAreaDensity form (uniqueDiffOn_setOfPred_le_im 0)
      (hv.of_le (by simp))) hnn hlim
    (fun K hK hKS ↦ Eventually.of_forall fun n ↦
      (setIntegral_halfPlaneRescale_areaDensity_le (u (σ n)) (hJ (σ n))
        (norm_boundaryDirection _) (hε (σ n)) hK hKS).trans (harea (σ n)))
  obtain ⟨d, hrel, hda, hnonconst⟩ := exists_holomorphicDisc_of_finite_area_halfPlane
    hω hclosed hJ₀ hL hv hcr hvL hi
  have hdnc := hnonconst hnc
  have hdarea : d.val.area form = A :=
    le_antisymm (hda.le.trans hle) (hdisc d hdnc)
  obtain ⟨hvalD, hderD⟩ := embedded_C1_disc_convergence_of_halfPlane_limit
    (d := e ∘ d.val)
    (fun n ↦ norm_boundaryDirection (c (σ n))) (fun n ↦ hε (σ n))
    (fun n ↦ contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((u (σ n)).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))))
    (contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp))))
    (fun z hz ↦ congrArg e (hrel z hz)) hval hder
  exact ⟨σ, fun n ↦ discRescalingAutomorphism (boundaryDirection (c (σ n))) (ε (σ n))
    (norm_boundaryDirection _) (hε (σ n)), d, hσ, hdnc, hdarea, hvalD, hderD⟩

end JainFirst.StableExtraction
