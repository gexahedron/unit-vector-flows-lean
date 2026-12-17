module

public import JainFirst.StripBubble4ClosedEdge
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling

/-!
# Closed-edge jets for the same native concentration subsequence

A fixed positive or negative holomorphic affine coordinate treats the two
closed sides. The local analytic proof uses the actual frozen boundary
structure and the full varying family immediately inside that side.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- Given the same finite concentration subsequence, the closed boundary
charts converge in all within derivatives. This holds for either actual
Lagrangian embedding and arbitrary smooth native dependence on strip time. -/
theorem higher_convergence_homogeneous_closed_edge
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (Z : Finset ℂ) (v : ℂ → M)
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = range j)
    (x : ℂ) (hx₀ : x.im = 0) (hx : boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z)
    (p : M) (hp : v (boundaryAffine upper 0 1 x) ∈ (extChartAt I p).source) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) I ∞
      (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ (u n).complexMap ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
        atTop (boundaryHalfPlane ∩ ball x r) := by
  let g := boundaryAffine upper 0 1
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  let Ω := (g ⁻¹' (Z : Set ℂ)ᶜ) ∩ {z : ℂ | z.im < 1 / 2}
  have hΩ : IsOpen Ω :=
    (Z.finite_toSet.isClosed.isOpen_compl.preimage hg.continuous).inter
      (isOpen_lt continuous_im continuous_const)
  have hxΩ : x ∈ Ω := ⟨hx.2, by change x.im < 1 / 2; rw [hx₀]; norm_num⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip \ (Z : Set ℂ)) := by
    intro z hz
    refine ⟨?_, hz.2.1⟩
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := hz.2.2
    cases upper
    · simpa [g, boundaryAffine, complexStrip] using And.intro h₀ (by linarith : z.im ≤ 1)
    · have hz' : 1 - z.im ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
      simpa [g, boundaryAffine, complexStrip] using hz'
  have hve : ContinuousOn (v ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale := (he.uniformContinuous.comp_tendstoLocallyUniformlyOn
    hval).comp g hm hg.continuous.continuousOn
  have hb (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane ∩ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (g z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad (g '' K) (hK.image hg.continuous)
      (fun _ ⟨z, hz, he⟩ ↦ he ▸ hm (hKS hz))
    exact ⟨C, fun n z hz ↦ hC n (g z) (mem_image_of_mem g hz)⟩
  exact HigherConvergence.higher_convergence_native_closed_edge he.isEmbedding he' hL u hH
    upper hlabel rfl hΩ (fun _ hz ↦ (hm hz).1) hxΩ hx₀ p hp hve hvale hb

end JainFirst.Floer
