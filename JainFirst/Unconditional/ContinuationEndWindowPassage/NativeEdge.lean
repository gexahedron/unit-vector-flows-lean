module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.EventualEdgeJets
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ClosedWindowEquation
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Native edge-jet upgrade on a fixed physical endpoint window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness HigherConvergence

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
theorem native_eventual_edge {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {P : StripData form} (upper : Bool)
    {Ω V : Set ℂ} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hm : MapsTo (boundaryAffine upper 0 1) (boundaryHalfPlane ∩ Ω) (complexStrip ∩ V))
    {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0)
    {u : ℕ → ℂ → M} {v : ℂ → M} (p : M) (hp : v x ∈ (extChartAt Iₘ p).source)
    (hu : ∀ n, ContMDiffOn Iℂ Iₘ ∞ (u n) complexStrip)
    (hTail : ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
        mfderiv Iℂ Iₘ (u n) z Complex.I = (P.complexStructure.freezeSmooth z.im) (u n z)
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
  let J (z : ℂ) := P.complexStructure.freezeSmooth (g z).im
  let J₀ := P.complexStructure.freezeSmooth (if upper then 1 else 0)
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hJ₀ : form.Tames J₀ := by
    rw [SmoothTwoForm.tames_iff]
    intro y a ha
    change 0 < form.eval₂ y a ((P.complexStructure.freezeSmooth
      (if upper then 1 else 0)).toEndomorphism y a)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact P.tame _ y a ha
  have hA : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target) := by
    have hc : ContDiff ℝ ∞ (fun q : ℂ × E ↦ ((g q.1).im, q.2)) :=
      (Complex.imCLM.contDiff.comp (hg.comp contDiff_fst)).prodMk contDiff_snd
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using
      (contDiffOn_native_structure_inChart P p).comp hc.contDiffOn
        (fun _ (hq : _ ∈ univ ×ˢ (extChartAt Iₘ p).target) ↦ ⟨mem_univ _, hq.2⟩)
  have hS : UniqueDiffOn ℝ (boundaryHalfPlane ∩ Ω) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  refine eventual_edge_jets he he' hL hClosed hJ₀ hΩ hx hx₀ p hp
    (u := fun n ↦ u n ∘ g) (J := J)
    (fun n ↦ (hu n).comp hg.contMDiff.contMDiffOn (fun q hq ↦ (hm hq).1))
    ?_ ?_ hA ?_ hv hval
  · filter_upwards [hTail] with n hn
    refine ⟨fun z hz ↦ ?_, hn.2⟩
    have h := closed_window_comp_equation hV ((hu n).mono inter_subset_left) hn.1 hz
      (hS z hz) hm (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
    simpa only [mfderivWithin_inter (hΩ.mem_nhds hz.2)] using h
  · intro z hz hz0
    have ht : (g z).im = if upper then 1 else 0 := by
      cases upper <;> simp [g, boundaryAffine, hz0]
    simp only [J, ht, J₀]
  · intro Q hQ hQS
    obtain ⟨C, hC⟩ := hbd (g '' Q) (hQ.image hg.continuous) (fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hm (hQS hq))
    refine ⟨C, fun n z hz ↦ ?_⟩
    have h := StableExtraction.norm_fderivWithin_comp_complex (hS z (hQS hz))
      (show MapsTo g (boundaryHalfPlane ∩ Ω) complexStrip from fun _ hq ↦ (hm hq).1)
      (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
      ((contMDiffOn_iff_contDiffOn.1
        ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by simp)))).differentiableOn_one
        _ (hm (hQS hz)).1)
    rw [(hasDerivAt_boundaryAffine upper 0 1 z).deriv,
      fderivWithin_inter (hΩ.mem_nhds (hQS hz).2)] at h
    change ‖fderivWithin ℝ ((e ∘ u n) ∘ g) boundaryHalfPlane z‖ ≤ C
    rw [h]
    have habs : ‖(if upper then -((1 : ℝ) : ℂ) else ((1 : ℝ) : ℂ))‖ = 1 := by cases upper <;> simp
    rw [habs, mul_one]
    exact hC n (g z) (mem_image_of_mem g hz)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.native_eventual_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.native_eventual_edge
