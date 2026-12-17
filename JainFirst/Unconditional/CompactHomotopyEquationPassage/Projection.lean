module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Upgrade
import all JainFirst.StripCompactnessRescaling

/-!
# Projection to the actual physical limit

Take the first derivatives of the lifted graph to pass its equation.
Projection then gives all the native chart derivatives. The continuity
of the brane constraints is used on the original physical curves.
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

theorem physical_limit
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
    let V := (Z : Set R2)ᶜ
    SmoothJets I w v V ∧
    (∀ z ∈ openStrip ∩ V, ContinuationEquationAt ((sourceShiftSmoothFamily F b₀).data a₀) v z) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 0 → v z ∈ range j₀) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 1 → v z ∈ range j₁) := by
  intro V
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  let u := fun n ↦ lifted (a n) (b n) (w n)
  let g := lifted a₀ b₀ v
  let J := frozenFamilyStructure (physicalGraphFamily hf F)
  have hu (n : ℕ) : ContMDiffOn IR IP ∞ (u n) closedStrip := lifted_smooth _ _ (hw n)
  have hc : TendstoLocallyUniformlyOn u g atTop (closedStrip ∩ V) := lifted_values ha hb hval
  obtain ⟨hg,hj⟩ := lifted_jets hf F hj₀ hj₁ hc₀ hc₁ hi hi' ha hb Z hw hval hEq htr₀ htr₁ hgrad
  have hjr : SmoothJets IP u g V := real_jets hg hj
  have hgraph : ∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (g z)) (mfderiv IR IP g z).toLinearMap := by
    refine graph_limit_equation J hV hu hc hjr ?_
    intro z hz
    filter_upwards [hEq {z} isCompact_singleton] with n hn
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    exact (lifted_equation_iff hf F (a n) (b n)
      (((hw n).contMDiffAt hzn).mdifferentiableAt (by simp))).2 (hn z ⟨hz.1,mem_singleton _⟩)
  let P : X → M := Prod.snd ∘ Prod.snd
  have hP : ContMDiff IP I ∞ P := contMDiff_snd.comp contMDiff_snd
  have hcv : MapsTo L (complexStrip ∩ L ⁻¹' V) (closedStrip ∩ V) :=
    fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have huc (n : ℕ) : ContMDiffOn IC IP ∞ (u n ∘ L) (complexStrip ∩ L ⁻¹' V) :=
    (hu n).comp hL.contMDiffOn (fun _ hz ↦ (hcv hz).1)
  have hs : SmoothJets I w v V := by
    refine real_jets (hP.comp_contMDiffOn hg) ?_
    exact closed_graph_jets_readback hP (hV.preimage Complex.equivRealProdCLM.continuous)
      huc hg (hc.comp L hcv hL.continuous.continuousOn) hj
  refine ⟨hs,?_,?_,?_⟩
  · intro z hz
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    have hd := (hs.1.contMDiffAt (inter_mem hzn (hV.mem_nhds hz.2))).mdifferentiableAt (by simp)
    exact (lifted_equation_iff hf F a₀ b₀ hd).1 (hgraph z hz)
  · intro z hz h0
    exact hc₀.mem_of_tendsto (hval.tendsto_at hz) (Eventually.of_forall fun n ↦ htr₀ n z h0)
  intro z hz h1
  exact hc₁.mem_of_tendsto (hval.tendsto_at hz) (Eventually.of_forall fun n ↦ htr₁ n z h1)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
