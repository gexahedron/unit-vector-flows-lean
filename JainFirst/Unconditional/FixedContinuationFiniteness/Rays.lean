module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Separated
public import JainFirst.Unconditional.FixedContinuationFiniteness.Collapse
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The ordered extraction at index zero has a single centre. Separated full chords then give uniform convergence on each exterior ray. -/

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

open JainFirst.StripCompactness

include C in
theorem uniform_tails (hf : form.IsNondegenerate) {P : StripData form}
    {L₀ L₁ : Set M}
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P) (fun _ ↦ L₀) (fun _ ↦ L₁) P P
      L₀ L₁ L₀ L₁)
    {K : Set M} (hK : IsCompact K) (b : Bool) {r : ℝ}
    (hRay : (if b then Ici r else Iic r) ⊆ exactEndpointLocus D P lower upper L₀ L₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hEsc : ∀ (w : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ),
      Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ}, (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset Point) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    (hfinite : Finite (HamiltonianChord P L₀ L₁))
    (hx : ∃ x : HamiltonianChord P L₀ L₁, x.val = if b then input else output)
    (hB : ∀ n, (u n).energy ≤ B)
    (hres : ∀ W : Set Point, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hχ : 0 < χ)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy)) :
    UniformEnd b (fun n ↦ slice (u (S.subsequence n))) (if b then input else output) := by
  let G := Set.range (fun x : HamiltonianChord P L₀ L₁ ↦ x.val)
  have hg : G.Finite := Set.finite_range _
  refine uniform_of_separated b _ _ (fun n ↦ continuous_slice _) ?_ hg hx ?_
  · intro n
    cases b
    · exact tendsto_slice_atBot _
    · exact tendsto_slice_atTop _
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_slice_near_chord hf hLLE hK b hRay hε₀ hEsc u hB
    S.centre S.zeroIndex S.literal_zero hres ε hε
  refine ⟨max R 1, ?_⟩
  filter_upwards [hR] with n hn s hs
  have hh : (if b then 0 < s else s < 0) ∧ R ≤ |s| := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢
    · constructor <;> linarith [le_abs_self (-s),abs_neg s,le_max_left R 1,le_max_right R 1]
    · constructor <;> linarith [le_abs_self s,le_max_left R 1,le_max_right R 1]
  obtain ⟨x,hx'⟩ := hn s hh.1 (fun i ↦ by
    rw [no_escaping_level C hf hχ hE i,S.literal_zero,sub_zero]
    exact hh.2)
  exact ⟨x.val,⟨x,rfl⟩,hx'⟩

end JainFirst.Unconditional.FixedContinuationFiniteness
