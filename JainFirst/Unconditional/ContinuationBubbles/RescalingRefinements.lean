module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingCases
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CommonLevelSubsequence

/-! Further selection of the actual normalized graph limits. The limiting
map, source chart, normalized derivative, confinement and edge are not
selected again. The same assertion then works at every canonical jet. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : M → W} {J : SmoothAlmostComplexStructure I M}
  {K label : Set M} {w : ℕ → ℂ → M} {c : ℕ → ℂ} {ε R : ℕ → ℝ}
  {ρ : ℕ → ℕ}

/-- The exact plane limit, including its tangent bundle convergence and
every chart jet, survives with exactly the old normalized point. -/
theorem PlaneGraphRescalingLimit.refine (h : PlaneGraphRescalingLimit e J K w c ε)
    (hρ : StrictMono ρ) :
    PlaneGraphRescalingLimit e J K (w ∘ ρ) (c ∘ ρ) (ε ∘ ρ) := by
  obtain ⟨v,hv,hEq,hN,hK,hVal,hTan,hJets⟩ := h
  refine ⟨v,hv,hEq,hN,hK,?_,fun z a ↦ (hTan z a).comp hρ.tendsto_atTop,
    fun p k ↦ level_window_convergence_subsequence (hJets p k) hρ⟩
  rw [← tendstoLocallyUniformlyOn_univ] at hVal ⊢
  exact level_window_convergence_subsequence hVal hρ

/-- The exact half-plane limit keeps its normalized point, sign, actual
closed edge trace and all within-source jets of the same limit map. -/
theorem HalfPlaneGraphRescalingLimit.refine {upper : Bool} {b : ℝ}
    (h : HalfPlaneGraphRescalingLimit e J K label upper b w c ε) (hρ : StrictMono ρ) :
    HalfPlaneGraphRescalingLimit e J K label upper b (w ∘ ρ) (c ∘ ρ) (ε ∘ ρ) := by
  obtain ⟨v,hv,hEq,hTrace,hN,hK,hVal,hJets⟩ := h
  exact ⟨v,hv,hEq,hTrace,hN,hK,level_window_convergence_subsequence hVal hρ,
    fun p k ↦ level_window_convergence_subsequence (hJets p k) hρ⟩

/-- The three branches are those of the actual graph extraction. The two
finite branches distinguish the original lower and upper labels. -/
def RescaledGraphBranch (e : M → W) (J : SmoothAlmostComplexStructure I M)
    (K lowerLabel upperLabel : Set M) (z₀ : ℂ)
    (w : ℕ → ℂ → M) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  (Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
    Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
    PlaneGraphRescalingLimit e J K w c ε) ∨
  (z₀.im = 0 ∧ ∃ b ≥ 0, Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b) ∧
    HalfPlaneGraphRescalingLimit e J K lowerLabel false b w c ε) ∨
  (z₀.im = 1 ∧ ∃ b ≥ 0, Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 b) ∧
    HalfPlaneGraphRescalingLimit e J K upperLabel true b w c ε)

theorem RescaledGraphBranch.refine {z₀ : ℂ} {lowerLabel upperLabel : Set M}
    (h : RescaledGraphBranch e J K lowerLabel upperLabel z₀ w c ε) (hρ : StrictMono ρ) :
    RescaledGraphBranch e J K lowerLabel upperLabel z₀ (w ∘ ρ) (c ∘ ρ) (ε ∘ ρ) := by
  rcases h with ⟨h₀,h₁,hP⟩ | ⟨hz,b,hb,hGap,hP⟩ | ⟨hz,b,hb,hGap,hP⟩
  · exact Or.inl ⟨h₀.comp hρ.tendsto_atTop,h₁.comp hρ.tendsto_atTop,hP.refine hρ⟩
  · exact Or.inr (Or.inl ⟨hz,b,hb,hGap.comp hρ.tendsto_atTop,hP.refine hρ⟩)
  · exact Or.inr (Or.inr ⟨hz,b,hb,hGap.comp hρ.tendsto_atTop,hP.refine hρ⟩)

/-- The Hofer window certifies the literal gradients on the original
closed strip, not a new normalized graph outside the original window. -/
structure GraphHoferScales (e : M → W) (w : ℕ → ℂ → M)
    (z₀ : ℂ) (c : ℕ → ℂ) (ε R : ℕ → ℝ) : Prop where
  centre_in_strip : ∀ n, c n ∈ complexStrip
  scale_pos : ∀ n, 0 < ε n
  centre_limit : Tendsto c atTop (𝓝 z₀)
  scale_zero : Tendsto ε atTop (𝓝 0)
  radius_infty : Tendsto R atTop atTop
  shrinks : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0)
  norm_and_bound : ∀ᶠ n in atTop,
    ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
    ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2

omit [MetricSpace M] in
theorem GraphHoferScales.refine {z₀ : ℂ} (h : GraphHoferScales e w z₀ c ε R)
    (hρ : StrictMono ρ) : GraphHoferScales e (w ∘ ρ) z₀ (c ∘ ρ) (ε ∘ ρ) (R ∘ ρ) :=
  ⟨fun n ↦ h.centre_in_strip (ρ n),fun n ↦ h.scale_pos (ρ n),
    h.centre_limit.comp hρ.tendsto_atTop,h.scale_zero.comp hρ.tendsto_atTop,
    h.radius_infty.comp hρ.tendsto_atTop,h.shrinks.comp hρ.tendsto_atTop,
    hρ.tendsto_atTop.eventually h.norm_and_bound⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PlaneGraphRescalingLimit.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PlaneGraphRescalingLimit.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.HalfPlaneGraphRescalingLimit.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.HalfPlaneGraphRescalingLimit.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.RescaledGraphBranch.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.RescaledGraphBranch.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.GraphHoferScales.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.GraphHoferScales.refine
