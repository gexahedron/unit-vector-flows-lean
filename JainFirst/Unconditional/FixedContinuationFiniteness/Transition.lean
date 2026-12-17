module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Collapse
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore

/-! The transition term converges before punctures have been excluded. The same collar integral also identifies the limiting area along independently chosen cap cuts. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)

open JainFirst.Floer.FixedTransition JainFirst.Floer.PlanarGraphContinuation

variable (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
  {σ₀ σ₁ ρ : ℝ → ℝ} {R l r : ℝ} {Hm Hp : ℝ → M → ℝ}
  (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
  (hρ : ContDiff ℝ 1 ρ) (h : ClockEnds ρ R l r)
  (he : D.CylindricalEnds R Hm Hp)

include h₀ h₁ hρ h he in
theorem transition_along {K : Set M} (hK : IsCompact K)
    (hc : ∀ n, MapsTo (stripMap (u n).map) closedStrip K) :
    Tendsto (fun n ↦ transition π σ₀ σ₁ ρ (u (S.subsequence n))) atTop
      (𝓝 (transition π σ₀ σ₁ ρ C.central.strip)) := by
  refine FixedTransition.transition_limit π h₀ h₁ hρ h he
    (fun n ↦ u (S.subsequence n)) C.central.strip hK (fun n ↦ hc _)
    (physicalPunctures Zc).finite_toSet ?_
  intro z hz hne
  rw [C.central.agrees z ⟨hz,hne⟩]
  exact C.central.level.2.2.2.2.1.tendsto_at ⟨hz,hne⟩

include h₀ h₁ hρ h he in
theorem area_of_cap_cuts (hf : form.IsNondegenerate)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    (v : ContinuationStrip D lower upper input output)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    {capped : ℕ → ℝ} {A : ℝ} (hA : Tendsto capped atTop (𝓝 A))
    (hC : Tendsto (fun n ↦ capped n -
      ((∫ z in Icc (a n) (b n) ×ˢ Width,
        stripSymplecticAreaDensity form (stripMap v.map) z) +
          collarArea σ₀ σ₁ ρ (v.lowerCoordinate π) (a n) (b n))) atTop (𝓝 0)) :
    v.energy = A + endpoint π σ₀ σ₁ r Hp input - endpoint π σ₀ σ₁ l Hm output +
      transition π σ₀ σ₁ ρ v := by
  have hw := v.tendsto_integral_symplecticArea_full_windows_with_curvature hf he hHm hHp ha hb
  have hc := FixedTransition.collar_limit π h₀ h₁ hρ h v ha hb
  have hh := tendsto_nhds_unique (hA.sub (hw.add hc)) hC
  unfold endpoint transition
  linarith

end JainFirst.Unconditional.FixedContinuationFiniteness
