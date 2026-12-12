module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Projection

/-!
# Passage to a specified coefficient limit

Given the compact-target gradient bound and an exact reading of the
coefficient family, extract one subsequence. The same finite set and
the same physical maps are used through every chart derivative.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationChordEnds ContinuationHomotopySmallEnergy Pairwise.NativeRelativeContinuation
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

local notation "W" => relativeBall

variable {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
    {x y : ℕ → C(ChordInterval,M)}

def NativeLimit {low high : Set M}
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (s : ℕ → ℝ) (D' : ContinuationData form) (d B : ℝ) : Prop :=
  ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M), StrictMono σ ∧
    Concentrates u s σ Z d B ∧
    TendstoLocallyUniformlyOn (recentered u s ∘ σ) v atTop (closedStrip ∩ (Z : Set R2)ᶜ) ∧
    SmoothJets I (recentered u s ∘ σ) v (Z : Set R2)ᶜ ∧
    (∀ z ∈ openStrip ∩ (Z : Set R2)ᶜ, ContinuationEquationAt D' v z) ∧
    (∀ z ∈ closedStrip ∩ (Z : Set R2)ᶜ, z.2 = 0 → v z ∈ low) ∧
    (∀ z ∈ closedStrip ∩ (Z : Set R2)ᶜ, z.2 = 1 → v z ∈ high)

variable [CompactSpace M]

theorem native_passage (hf : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {i : M → Y} (hi : Isometry i) (hi' : IsImmersion I 𝓘(ℝ, Y) ∞ i)
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ range j₀) (fun _ ↦ range j₁) (x n) (y n))
    (s : ℕ → ℝ) {D' : ContinuationData form} (hlim : CoefficientLimit D s D')
    {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : ∀ n, (u n).energy ≤ B)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity (D n) (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity (D n) (u n).map q)) :
    NativeLimit u s D' (δ/2) B := by
  obtain ⟨σ,Z,v,hσ,hZ,hv,hgrad⟩ :=
    native_values hi (hi'.contMDiff.of_le (by simp)) u s hδ hC hB hEstimate
  obtain ⟨F,a,b,α,β,ha,hb,hA,h'⟩ := hlim.subseq hσ
  have heq : D' = (sourceShiftSmoothFamily F β).data α :=
    data_eq_of_agreesAt (fun z ↦ (h' z).trans (shifted_agrees F β α z).symm)
  rw [heq]
  refine ⟨σ,Z,v,hσ,hZ,hv,?_⟩
  refine physical_limit hf F hj₀ hj₁ hc₀ hc₁ hi hi' ha hb Z
    (fun n ↦ (u (σ n)).compactStripShift_smooth (s (σ n))) hv ?_ ?_ ?_ hgrad
  · intro A hcompact
    filter_upwards [hA A hcompact] with n hn z hz
    exact shifted_continuation_equation_of_agrees (u (σ n)) (s (σ n)) hz.1
      ((hn z hz.2).trans (shifted_agrees F (b n) (a n) z).symm)
  · intro n z hz
    exact shifted_continuation_lower_of_agrees (u (σ n)) (s (σ n))
      (lower' := fun _ ↦ range j₀) hz rfl
  intro n z hz
  exact shifted_continuation_upper_of_agrees (u (σ n)) (s (σ n))
    (upper' := fun _ ↦ range j₁) hz rfl

end JainFirst.Unconditional.CompactHomotopyEquationPassage
