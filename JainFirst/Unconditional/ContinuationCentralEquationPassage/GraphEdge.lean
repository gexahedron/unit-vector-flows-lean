module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.EventualEdgeJets
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphClosedEquation
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Boundary elliptic upgrade for the homogeneous continuation graph. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness HigherConvergence ContinuationEndWindowPassage

set_option autoImplicit false

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Iℂ" => 𝓘(ℝ, ℂ)

/-- The actual lower translation or upper half-turn preserves the local
equation, gradient bound, and all limiting jets at an escaping edge. -/
theorem graph_eventual_edge {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {A : SmoothAlmostComplexStructure Iₘ M} (hA_tame : form.Tames A) (upper : Bool)
    {Ω V : Set ℂ} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hm : MapsTo (boundaryAffine upper 0 1) (boundaryHalfPlane ∩ Ω) (complexStrip ∩ V))
    {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0)
    {u : ℕ → ℂ → M} {v : ℂ → M} (p : M) (hp : v x ∈ (extChartAt Iₘ p).source)
    (hu : ∀ n, ContMDiffOn Iℂ Iₘ ∞ (u n) (complexStrip ∩ V))
    (hTail : ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
        mfderiv Iℂ Iₘ (u n) z Complex.I = A (u n z)
          (mfderiv Iℂ Iₘ (u n) z (1 : ℂ))) ∧
      (∀ z ∈ Ω, z.im = 0 → u n (boundaryAffine upper 0 1 z) ∈ range j))
    (hbd : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ V → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ u n) complexStrip z‖ ≤ C)
    (hv : ContinuousOn v (boundaryHalfPlane ∩ Ω))
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ u n ∘ boundaryAffine upper 0 1) (e ∘ v) atTop (boundaryHalfPlane ∩ Ω)) :
    ∃ r > 0, ContMDiffOn Iℂ Iₘ ∞ v (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt Iₘ p ∘ u n ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ ball x r) := by
  let g := boundaryAffine upper 0 1
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hA : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ A.inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target) :=
    (A.contDiffOn_inChart p).comp contDiff_snd.contDiffOn (fun _ hx ↦ hx.2)
  have hS : UniqueDiffOn ℝ (boundaryHalfPlane ∩ Ω) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  refine eventual_edge_jets he he' hL hClosed hA_tame hΩ hx hx₀ p hp
    (u := fun n ↦ u n ∘ g) (J := fun _ ↦ A)
    (fun n ↦ (hu n).comp hg.contMDiff.contMDiffOn hm)
    ?_ ?_ hA ?_ hv hval
  · filter_upwards [hTail] with n hn
    refine ⟨fun z hz ↦ ?_, hn.2⟩
    have h := closed_graph_comp_equation hV (hu n) hn.1 hz
      (hS z hz) hm (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
    simpa only [mfderivWithin_inter (hΩ.mem_nhds hz.2)] using h
  · intro _ _ _
    rfl
  · intro Q hQ hQS
    obtain ⟨C, hC⟩ := hbd (g '' Q) (hQ.image hg.continuous) (fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hm (hQS hq))
    refine ⟨C, fun n z hz ↦ ?_⟩
    have h := StableExtraction.norm_fderivWithin_comp_complex (hS z (hQS hz))
      hm
      (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
      ((contMDiffOn_iff_contDiffOn.1
        ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by simp)))).differentiableOn_one
        _ (hm (hQS hz)))
    rw [(hasDerivAt_boundaryAffine upper 0 1 z).deriv,
      fderivWithin_inter (hΩ.mem_nhds (hQS hz).2),
      fderivWithin_inter (hV.mem_nhds (hm (hQS hz)).2)] at h
    change ‖fderivWithin ℝ ((e ∘ u n) ∘ g) boundaryHalfPlane z‖ ≤ C
    rw [h]
    have habs : ‖(if upper then -((1 : ℝ) : ℂ) else ((1 : ℝ) : ℂ))‖ = 1 := by cases upper <;> simp
    rw [habs, mul_one]
    exact hC n (g z) (mem_image_of_mem g hz)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_eventual_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_eventual_edge
