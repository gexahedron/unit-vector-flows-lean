module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Window
import all JainFirst.StripCompactnessRescaling

/-!
# Smooth graph convergence on the punctured closed strip

On a bounded source window both residual coordinates stay in compact sets.
The same graph sequence is used on every such window. Only the index from
which the graph equation holds depends on the window.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationChordEnds ContinuationHomotopySmallEnergy Pairwise.NativeRelativeContinuation
  ContinuationCentralEquationPassage Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M Y E₁ H₁ N₁ E₀ H₀ N₀ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ, R2) IG)
local notation "X" => (R2 × (R2 × M))

variable [CompactSpace M]

theorem lifted_jets
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate) (F : SmoothFamily form)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {i : M → Y} (hi : Isometry i) (hi' : IsImmersion I 𝓘(ℝ, Y) ∞ i)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → R2 → M} {v : R2 → M} (Z : Finset R2)
    (hw : ∀ n, ContMDiffOn IR I ∞ (w n) closedStrip)
    (hval : TendstoLocallyUniformlyOn w v atTop (closedStrip ∩ (Z : Set R2)ᶜ))
    (hEq : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ openStrip ∩ A,
      ContinuationEquationAt ((sourceShiftSmoothFamily F (b n)).data (a n)) (w n) z)
    (htr₀ : ∀ n (z : R2), z.2 = 0 → w n z ∈ range j₀)
    (htr₁ : ∀ n (z : R2), z.2 = 1 → w n z ∈ range j₁)
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ closedStrip ∩ (Z : Set R2)ᶜ → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ≤ C) :
    let u := fun n ↦ lifted (a n) (b n) (w n)
    let g := lifted a₀ b₀ v
    let V := (Z : Set R2)ᶜ
    ContMDiffOn IC IP ∞ (g ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : X) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IP p ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt IP p ∘ g ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (g ∘ L) ⁻¹' (extChartAt IP p).source) := by
  intro u g V
  have hu (n : ℕ) : ContMDiffOn IR IP ∞ (u n) closedStrip :=
    lifted_smooth _ _ (hw n)
  have hc : TendstoLocallyUniformlyOn u g atTop (closedStrip ∩ V) := lifted_values ha hb hval
  have hg : ContinuousOn g (closedStrip ∩ V) := hc.continuousOn
    (Eventually.of_forall fun n ↦ (hu n).continuousOn.mono inter_subset_left).frequently
  apply continuation_bounded_windows_glue (w := u) (v := g) Z
  intro W A hW hWV hA hWA
  let B := insert a₀ (range a)
  let S := insert b₀ (range b)
  let shift (p : R2 × ℝ) := p.1 + (p.2,0)
  let K : Set X := (graphBoundaryLine 0 '' B) ×ˢ ((shift '' (A ×ˢ S)) ×ˢ univ)
  have hK : IsCompact K :=
    (ha.isCompact_insert_range.image (continuous_id.prodMk continuous_const)).prod
      (((hA.prod hb.isCompact_insert_range).image
        (continuous_fst.add (continuous_snd.prodMk continuous_const))).prod isCompact_univ)
  have hwK (n : ℕ) : MapsTo (u n) (closedStrip ∩ W) K := fun z hz ↦
    ⟨⟨a n,mem_insert_of_mem _ (mem_range_self n),rfl⟩,
      ⟨(z,b n),⟨hWA hz.2,mem_insert_of_mem _ (mem_range_self n)⟩,rfl⟩,mem_univ _⟩
  have hvK : MapsTo g (closedStrip ∩ W) K := fun z hz ↦
    ⟨⟨a₀,mem_insert _ _,rfl⟩,⟨(z,b₀),⟨hWA hz.2,mem_insert _ _⟩,rfl⟩,mem_univ _⟩
  let e := Prod.map (id : R2 → R2) (Prod.map (id : R2 → R2) i)
  have he : Isometry e := isometry_id.prodMap (isometry_id.prodMap hi)
  have he' : IsImmersion IP 𝓘(ℝ, R2 × (R2 × Y)) ∞ e :=
    source_graph_embedding_isImmersion (source_graph_embedding_isImmersion hi')
  have hsub : closedStrip ∩ W ⊆ closedStrip ∩ V := fun _ hz ↦ ⟨hz.1,hWV hz.2⟩
  refine physical_window_jets hf F hj₀ hj₁ hc₀ hc₁ he he' hW hK hwK hvK
    (fun n ↦ (hu n).mono inter_subset_left) (hg.mono hsub) (hc.mono hsub) ?_ ?_ ?_ ?_
  · filter_upwards [hEq A hA] with n hn z hz
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    exact (lifted_equation_iff hf F (a n) (b n)
      (((hw n).contMDiffAt hzn).mdifferentiableAt (by simp))).2 (hn z ⟨hz.1,hWA hz.2⟩)
  · intro n z _ h0
    exact ⟨rfl,show z.2 + 0 = 0 by rw [add_zero,h0],htr₀ n z h0⟩
  · intro n z _ h1
    exact ⟨rfl,show z.2 + 0 = 1 by rw [add_zero,h1],htr₁ n z h1⟩
  intro Q hQ hQS
  apply lifted_gradient (hi'.contMDiff.of_le (by simp)) a b w hw (fun _ hz ↦ (hQS hz).1)
  apply hgrad _ (hQ.image Complex.equivRealProdCLM.continuous)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(hQS hz).1,hWV (hQS hz).2⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
