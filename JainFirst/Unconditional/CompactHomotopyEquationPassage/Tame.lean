module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
import all JainFirst.StripCompactnessRescaling

/-!
# Local convergence for an eventual equation

On each bounded source window the equation stabilizes as a graph equation
on a fixed open tame locus. An initial segment may lie outside the window
of coefficient agreement. We discard it just for this local argument.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationCentralEquationPassage Floer StripCompactness ContinuationCentralSmallEnergy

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

theorem tame_window_jets {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    (J : SmoothAlmostComplexStructure I M)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : M → Y} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, Y) ∞ e)
    {u : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn IR I ∞ (u n) (closedStrip ∩ V))
    (hv : ContinuousOn v (closedStrip ∩ V))
    (hbase : v 0 ∈ graphTameLocus Ω J)
    (hU : ∀ n, MapsTo (u n) (closedStrip ∩ V) (graphTameLocus Ω J))
    (hvU : MapsTo v (closedStrip ∩ V) (graphTameLocus Ω J))
    (hval : TendstoLocallyUniformlyOn u v atTop (closedStrip ∩ V))
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ openStrip ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u n z)) (mfderiv IR I (u n) z).toLinearMap)
    (htr₀ : ∀ n, ∀ z ∈ (closedStrip ∩ V), z.2 = 0 → u n z ∈ range j₀)
    (htr₁ : ∀ n, ∀ z ∈ (closedStrip ∩ V), z.2 = 1 → u n z ∈ range j₁)
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ u n ∘ L) complexStrip z‖ ≤ C) :
    ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source) := by
  let U : Opens M := ⟨graphTameLocus Ω J,graphTameLocus_isOpen Ω J⟩
  let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω
  have hJU : ΩU.Tames (restrictGraphStructure J U) :=
    restrictGraphStructure_tame U (fun _ hp ↦ hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEq
  let k := fun n : ℕ ↦ max n N
  have hk : ∀ᶠ n in atTop, k n = n :=
    (eventually_ge_atTop N).mono (fun _ h ↦ max_eq_left h)
  have hc : TendstoLocallyUniformlyOn (fun n ↦ u (k n)) v atTop (closedStrip ∩ V) := by
    refine hval.congr_inseparable ?_
    filter_upwards [hk] with n hn z _
    exact .of_eq (by rw [hn])
  have hg (Q : Set ℂ) (hQ : IsCompact Q) (hQS : Q ⊆ complexStrip ∩ L ⁻¹' V) :
      ∃ C, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ (e ∘ u (k n) ∘ L) complexStrip z‖ ≤ C := by
    obtain ⟨C,hC⟩ := hgrad Q hQ hQS
    exact ⟨C,fun n ↦ hC (k n)⟩
  obtain ⟨hs,hj⟩ := open_graph_window_smooth_readback hΩ J U ⟨v 0,hbase⟩ hJU
    hj₀ hj₁ hc₀ hc₁ he he' (P := id) contMDiff_id hV
    (fun n ↦ hu (k n)) hv (fun n ↦ hU (k n)) hvU hc
    (fun n ↦ hN (k n) (le_max_right _ _)) (fun n ↦ htr₀ (k n))
    (fun n ↦ htr₁ (k n)) hg
  refine ⟨hs,fun p m ↦ ?_⟩
  refine (hj p m).congr_inseparable ?_
  filter_upwards [hk] with n hn z _
  exact .of_eq (by rw [hn]; rfl)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
