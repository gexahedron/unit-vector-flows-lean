module

public import JainFirst.Unconditional.ContinuationLevelClass.NeckCloseness
public import JainFirst.Unconditional.ContinuationChordMatching.Chain

/-!
# Actual neck closeness of an existing matched continuation chain

The literal source sequence and its retained centre refinement are used.
The vanishing escaping-window clause supplies the original chord readings.
No new chain, punctures or limiting maps are chosen, and all three
complementary regions use the corresponding existing full chord.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Uniform original physical slice closeness for each sufficiently wide
fixed cut, on the same selected chain for which the chords were matched. -/
theorem matchedChain_eventually_original_neck_closeness (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ lo b)
      (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip D lower upper input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (lo b) (hi b) (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) lower upper (lo false) (hi false))
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) lower upper (lo true) (hi true))
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b)))
    (u : ℕ → ContinuationStrip D lower upper input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc) (hMatch : C.Matched)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      (∀ j : Fin N, S.centre j.castSucc n + R ≤ S.centre j.succ n - R) ∧
      (∀ s ≤ S.centre 0 n - R, dist (slice (u (S.subsequence n)) s) output < θ) ∧
      (∀ s ≥ S.centre (Fin.last N) n + R, dist (slice (u (S.subsequence n)) s) input < θ) ∧
      (∀ (j : Fin N) s, s ∈ Icc (S.centre j.castSucc n + R) (S.centre j.succ n - R) →
        dist (slice (u (S.subsequence n)) s) (C.inPath j.castSucc) < θ) := by
  let Fs : Bool → Set C(ChordInterval, M) :=
    fun b ↦ range (fun x : HamiltonianChord (ends b) (lo b) (hi b) ↦ x.val)
  have hmem : ∀ {b b' : Bool}, b = b' → ∀ x : HamiltonianChord (ends b) (lo b) (hi b),
      x.val ∈ Fs b' := by
    rintro b b' rfl x
    exact ⟨x, rfl⟩
  have hsep (b : Bool) : ∃ ρ > 0, ∀ x ∈ Fs b, ∀ y ∈ Fs b, x ≠ y → ρ ≤ dist x y := by
    have := hfinite b
    exact exists_pos_separation_of_finite (Set.finite_range _)
  have hneck (b : Bool) : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → (∀ i, R ≤ |s - S.centre i n|) →
      ∃ x ∈ Fs b, dist (slice (u (S.subsequence n)) s) x < ε := by
    intro ε hε
    obtain ⟨ε₀, hε₀, hE⟩ := hEsc b
    have hRay : (if b then Ici (if b then rP else rN) else Iic (if b then rP else rN)) ⊆
        exactEndpointLocus D (ends b) lower upper (lo b) (hi b) := by
      cases b
      · simpa using hRayN
      · simpa using hRayP
    obtain ⟨R₀, hR₀⟩ := eventually_slice_near_chord hf (hLLE b) (htarget b) b hRay hε₀ hE u hB
      S.centre S.zeroIndex S.literal_zero hres ε hε
    refine ⟨R₀, hR₀.mono fun n hn s hs hfar ↦ ?_⟩
    obtain ⟨x, hx⟩ := hn s hs hfar
    exact ⟨x.val, ⟨x, rfl⟩, hx⟩
  let lev : Fin (N + 1) → ℝ → C(ChordInterval, M) := fun i ↦
    if h : i = S.zeroIndex then slice C.central.strip else slice (C.level ⟨i, h⟩).strip.toContinuation
  have hℓ (i : Fin (N + 1)) : C.outPath i ∈ Fs (decide (S.zeroIndex < i)) := by
    unfold MatchedLevelChain.outPath
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h]
      subst i
      exact hmem (decide_eq_false (lt_irrefl _)).symm C.central.outChord
    · rw [dite_eq_right h]
      exact hmem (C.level_sign ⟨i, h⟩) (C.level ⟨i, h⟩).outChord
  have hr (i : Fin (N + 1)) : C.inPath i ∈ Fs (decide (S.zeroIndex ≤ i)) := by
    unfold MatchedLevelChain.inPath
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h]
      subst i
      exact hmem (decide_eq_true (le_refl _)).symm C.central.inChord
    · rw [dite_eq_right h]
      have hd : decide (S.zeroIndex < i) = decide (S.zeroIndex ≤ i) :=
        decide_eq_decide.2 ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm h)⟩
      exact hmem ((C.level_sign ⟨i, h⟩).trans hd) (C.level ⟨i, h⟩).inChord
  have htop (i : Fin (N + 1)) : Tendsto (lev i) atTop (𝓝 (C.inPath i)) := by
    unfold MatchedLevelChain.inPath
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h, show lev i = slice C.central.strip from dite_eq_left h]
      exact tendsto_slice_atTop C.central.strip
    · rw [dite_eq_right h, show lev i = slice (C.level ⟨i, h⟩).strip.toContinuation from dite_eq_right h]
      exact tendsto_slice_atTop _
  have hconv (i : Fin (N + 1)) : ∃ R : ℝ, ∀ s ≥ R,
      Tendsto (fun n ↦ slice (u (S.subsequence n)) (S.centre i n + s)) atTop (𝓝 (lev i s)) := by
    by_cases h : i = S.zeroIndex
    · rw [show lev i = slice C.central.strip from dite_eq_left h]
      obtain ⟨-, -, -, -, hval, -⟩ := C.central.level
      obtain ⟨R₀, hR₀⟩ := tendsto_slice_of_level_central hval C.central.strip C.central.agrees
      refine ⟨R₀, fun s hs ↦ (hR₀ s (hs.trans (le_abs_self s))).congr fun n ↦ ?_⟩
      rw [h, S.literal_zero]
    · rw [show lev i = slice (C.level ⟨i, h⟩).strip.toContinuation from dite_eq_right h]
      obtain ⟨R₀, hR₀⟩ := tendsto_slice_of_level_escaping (C.level ⟨i, h⟩).profile.limit
        (C.level ⟨i, h⟩).strip.toContinuation (C.level ⟨i, h⟩).agrees
      exact ⟨R₀, fun s hs ↦ hR₀ s (hs.trans (le_abs_self s))⟩
  have hout : output ∈ Fs false := by
    rw [← hMatch.1]
    simpa only [decide_eq_false (Fin.not_lt_zero S.zeroIndex)] using hℓ 0
  have hin : input ∈ Fs true := by
    rw [← hMatch.2.1]
    simpa only [decide_eq_true (Fin.le_last S.zeroIndex)] using hr (Fin.last N)
  have hmono (n : ℕ) : Monotone (fun i ↦ S.centre i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · exact (S.increasing n i j h).le
    · exact le_rfl
  exact eventual_neck_closeness_of_signed_chord_readings (fun n ↦ slice (u (S.subsequence n)))
    (fun _ ↦ continuous_slice _) S.centre S.zeroIndex S.literal_zero hmono
    (fun i j hij ↦ S.divergence i j hij) Fs hsep hneck lev C.inPath hr htop hconv hout hin
    (fun _ ↦ tendsto_slice_atBot _) (fun _ ↦ tendsto_slice_atTop _) θ hθ

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.matchedChain_eventually_original_neck_closeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.matchedChain_eventually_original_neck_closeness
