module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGradient
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback
public import JainFirst.Unconditional.ContinuationEndWindowPassage.GradientReadout
import all JainFirst.StripCompactnessRescaling

/-! Compact-local first-jet bounds persist under a smooth readout from the
literal embedded physical graph and the fixed real/complex source chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness Extraction.SmallEnergy ContinuationEndWindowPassage ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {E H M Y Y' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

theorem embedded_graph_compact_gradient
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {G : R2 × Y → Y'} (hG : ContDiff ℝ 1 G)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ complexStrip)
    (hGrad : ∃ B, ∀ n, ∀ q ∈ L '' Q,
      ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip q‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ
      ((G ∘ fun q ↦ (q, i (stripMap (u n).map q))) ∘ L) complexStrip z‖ ≤ B := by
  obtain ⟨B,hB⟩ := hGrad
  let K' := (L '' Q) ×ˢ (i '' K)
  have hK' : IsCompact K' := (hQ.image Complex.equivRealProdCLM.continuous).prod
    (hK.image hi.continuous)
  obtain ⟨C,hC,hGC⟩ := exists_uniform_embedding_readback_derivative hG hK' (V := R2)
  refine ⟨C * (1 + max B 0),fun n z hz ↦ ?_⟩
  let f := i ∘ stripMap (u n).map
  let g (q : R2) := (q,f q)
  have hzR : L z ∈ closedStrip := hQS hz
  have hd : DifferentiableWithinAt ℝ f closedStrip (L z) :=
    ((contMDiffOn_iff_contDiffOn.1
      (hi.comp_contMDiffOn ((u n).smooth.of_le (by simp)))).differentiableOn_one) _ hzR
  have hu := uniqueDiffOn_closedStrip _ hzR
  have hKz : g (L z) ∈ K' := ⟨mem_image_of_mem L hz, mem_image_of_mem i (hConf n hzR)⟩
  have hg := hGC g closedStrip (L z) hKz hu (differentiableWithinAt_id.prodMk hd)
  have hgD : ‖fderivWithin ℝ g closedStrip (L z)‖ ≤ 1 + max B 0 := by
    change ‖fderivWithin ℝ (fun q ↦ (id q,f q)) closedStrip (L z)‖ ≤ _
    rw [differentiableWithinAt_id.fderivWithin_prodMk hd hu, fderivWithin_id hu,
      ContinuousLinearMap.opNorm_prod]
    exact max_le (by simp) ((hB n (L z) (mem_image_of_mem L hz)).trans (by
      linarith [le_max_left B 0]))
  have hA := hg.trans (mul_le_mul_of_nonneg_left hgD hC)
  have hpre : L ⁻¹' closedStrip = complexStrip := rfl
  have hchain := Complex.equivRealProdCLM.comp_right_fderivWithin (f := G ∘ g) (s := closedStrip)
    (x := z) (by rw [hpre]; exact Extraction.uniqueDiffOn_complexStrip z (hQS hz))
  rw [hpre] at hchain
  change ‖fderivWithin ℝ ((G ∘ g) ∘ L) complexStrip z‖ ≤ _
  rw [hchain]
  calc _ ≤ _ * ‖(L : ℂ →L[ℝ] R2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left EquationPassage.norm_equivRealProdCLM_le (norm_nonneg _)
    _ = _ := mul_one _
    _ ≤ _ := hA

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.embedded_graph_compact_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.embedded_graph_compact_gradient
