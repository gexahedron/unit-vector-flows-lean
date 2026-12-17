module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Rays
public import JainFirst.Unconditional.FixedContinuationFiniteness.Square
public import JainFirst.Unconditional.FixedContinuationFiniteness.Finite
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! At fixed state index zero an energy identity and regularity force the original physical maps to be eventually equal on the extraction subsequence. -/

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

theorem limit_of_mass (hf : form.IsNondegenerate)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ lo b)
      (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip D lower upper input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset Point) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (lo b) (hi b) (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) lower upper (lo false) (hi false))
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) lower upper (lo true) (hi true))
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b)))
    (hout : ∃ x : HamiltonianChord (ends false) (lo false) (hi false), x.val = output)
    (hinp : ∃ x : HamiltonianChord (ends true) (lo true) (hi true), x.val = input)
    (hB : ∀ n, (u n).energy ≤ B)
    (hres : ∀ W : Set Point, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hχ : 0 < χ) (hδ : 0 < δc) (hm : C.Matched)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy)) :
    Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 C.central.strip.map) := by
  obtain ⟨ho,hi'⟩ := unbroken_paths C hf hχ hE hm
  refine square_convergence C (no_central_punctures C hf hδ hE) ho hi' ?_ ?_
  · obtain ⟨ε,hε,h⟩ := hEsc false
    exact uniform_tails C hf (hLLE false) (htarget false) false (r := rN) hRayN
      hε h (hfinite false) hout hB hres hχ hE
  · obtain ⟨ε,hε,h⟩ := hEsc true
    exact uniform_tails C hf (hLLE true) (htarget true) true (r := rP) hRayP
      hε h (hfinite true) hinp hB hres hχ hE

end JainFirst.Unconditional.FixedContinuationFiniteness

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer MeasureTheory JainFirst.Analysis
local notation "Point" => (ℝ × ℝ)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.ContinuationData JainFirst.StripCompactness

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
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {param : HilbertParameters}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip (family.data param) lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)


theorem eventual_equality (hf : form.IsNondegenerate)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ lo b)
      (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip (family.data param) lower upper input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset Point) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity (family.data param) (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (lo b) (hi b) (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus (family.data param) (ends false) lower upper (lo false) (hi false))
    (hRayP : Ici rP ⊆ exactEndpointLocus (family.data param) (ends true) lower upper (lo true) (hi true))
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b)))
    (hout : ∃ x : HamiltonianChord (ends false) (lo false) (hi false), x.val = output)
    (hinp : ∃ x : HamiltonianChord (ends true) (lo true) (hi true), x.val = input)
    (hB : ∀ n, (u n).energy ≤ B)
    (hres : ∀ W : Set Point, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hχ : 0 < χ) (hδ : 0 < δc) (hm : C.Matched)
    (k : Fin (N+1) → ℤ) (hn : ∀ i, 0 ≤ k i)
    (hstat : ∀ i (hi : i ≠ S.zeroIndex), k i = 0 → (C.level ⟨i,hi⟩).strip.energy = 0)
    (his : k S.zeroIndex = 0 → Isolated (family := family) (a := param) C.central.strip)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 ((∑ i, levelEnergy C i) - Real.pi * ((∑ i, k i) : ℤ)))) :
    ∀ᶠ n in atTop, (u (S.subsequence n)).map = C.central.strip.map := by
  have he := energy_at_center C hf k hn hstat hE
  obtain ⟨ho,hi'⟩ := unbroken_paths C hf hχ he hm
  have ht := limit_of_mass C hf hLLE htarget hEsc hRayN hRayP hfinite hout hinp hB hres
    hχ hδ hm he
  exact equal_eventually C.central.strip hi' ho (his (zero_indices C hf k hn hE _))
    (fun n ↦ u (S.subsequence n)) ht

end JainFirst.Unconditional.FixedContinuationFiniteness
