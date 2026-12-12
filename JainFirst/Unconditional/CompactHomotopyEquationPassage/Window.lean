module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Tame
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-!
# Compact windows of the parameter graph

Use a large base area coefficient for the source graph. The parameter
plane is an additional product with no connection term. Both lifted
branes use its real axis, while the two distinct boundary lines are in
the original source plane.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationHomotopySmallEnergy Pairwise.NativeRelativeContinuation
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

theorem physical_window_jets {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    (F : SmoothFamily form)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : X → Y} (he : Isometry e) (he' : IsImmersion IP 𝓘(ℝ, Y) ∞ e)
    {u : ℕ → R2 → X} {v : R2 → X} {V : Set R2} (hV : IsOpen V)
    {K : Set X} (hK : IsCompact K)
    (hwK : ∀ n, MapsTo (u n) (closedStrip ∩ V) K)
    (hvK : MapsTo v (closedStrip ∩ V) K)
    (hu : ∀ n, ContMDiffOn IR IP ∞ (u n) (closedStrip ∩ V))
    (hv : ContinuousOn v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (closedStrip ∩ V))
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ openStrip ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((frozenFamilyStructure (physicalGraphFamily hf F)).almostComplexStructureAt (u n z))
        (mfderiv IR IP (u n) z).toLinearMap)
    (htr₀ : ∀ n, ∀ z ∈ closedStrip ∩ V, z.2 = 0 →
      u n z ∈ {q : R2 | q.2 = 0} ×ˢ ({q : R2 | q.2 = 0} ×ˢ range j₀))
    (htr₁ : ∀ n, ∀ z ∈ closedStrip ∩ V, z.2 = 1 →
      u n z ∈ {q : R2 | q.2 = 0} ×ˢ ({q : R2 | q.2 = 1} ×ˢ range j₁))
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ u n ∘ L) complexStrip z‖ ≤ C) :
    ContMDiffOn IC IP ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : X) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IP p ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt IP p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt IP p).source) := by
  let J := physicalGraphFamily hf F
  let K' := insert (v 0) K
  have hH (p : X) (w : TangentSpace IG p.2) :
      (J.tangentEndomorphism p w).1 = (-w.1.2,w.1.1) :=
    (congrArg Prod.fst (physicalGraphFamily_apply hf F p w)).trans
      (physicalGraph_horizontal hf (F.data p.1.1) p.2 w)
  have hVt (p : X) (_hp : p ∈ K')
      (w : TangentSpace I p.2.2) (hw : w ≠ 0) :
      0 < form.eval₂ p.2.2 w (J.tangentEndomorphism p (0,w)).2 := by
    dsimp only [J]
    rw [physicalGraphFamily_apply]
    exact physicalGraph_vertical_tame hf (F.data p.1.1) p.2 w hw
  obtain ⟨C,hC,hT⟩ := exists_uniform_graph_taming form J hH (hK.insert (v 0)) hVt
  let Ω := (graphPlaneForm C hC.ne').prod form
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  let Ωp := (graphPlaneForm 1 one_ne_zero).prod Ω
  have hΩp : Ωp.IsNondegenerate := (graphPlane_nondegenerate 1 one_ne_zero).prod hΩ
  have ht : K' ⊆ graphTameLocus Ωp (frozenFamilyStructure J) :=
    fun p hp ↦ frozenFamilyStructure_tame_at Ω J p (hT p hp)
  have hG₀ := graphProductLabel_isLagrangian C hC.ne' 0 hf hj₀
  have hG₁ := graphProductLabel_isLagrangian C hC.ne' 1 hf hj₁
  refine tame_window_jets hΩp (frozenFamilyStructure J)
    (graphProductLabel_isLagrangian 1 one_ne_zero 0 hΩ hG₀)
    (graphProductLabel_isLagrangian 1 one_ne_zero 0 hΩ hG₁)
    (graphProductLabel_closed 0 (graphProductLabel_closed 0 hc₀))
    (graphProductLabel_closed 0 (graphProductLabel_closed 1 hc₁)) he he' hV hu hv
    (ht (mem_insert _ _)) (fun n _ hz ↦ ht (mem_insert_of_mem _ (hwK n hz)))
    (fun _ hz ↦ ht (mem_insert_of_mem _ (hvK hz))) hval hEq ?_ ?_ hgrad
  · intro n z hz h0
    rw [graphProductLabel_range,graphProductLabel_range]
    exact htr₀ n z hz h0
  intro n z hz h1
  rw [graphProductLabel_range,graphProductLabel_range]
  exact htr₁ n z hz h1

end JainFirst.Unconditional.CompactHomotopyEquationPassage
