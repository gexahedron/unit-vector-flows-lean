module

public import JainFirst.Unconditional.ContinuationChordMatching.Matching
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevelsCore
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedContinuationCore

/-!
# The matched chain of completed continuation levels

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

Generic form, for one continuation datum `D` with tracks `lower`, `upper`, end data `ends false` (negative
collar) and `ends true` (positive collar) with labels `lo b`, `hi b`, and one bounded-energy sequence `u` of
native continuation strips between the fixed outer chords `output` (at `-∞`) and `input` (at `+∞`).

The INPUT is the output of the published actions on one selection, taken as given objects:
* `continuation-maps--ordered-levels`: the ordered centre refinement `S` (subsequence `S.subsequence`, centres
  `S.centre i`, the zero centre `S.zeroIndex`), the central limit `vc` with its punctures `Zc` and clauses
  `OrderedCentralLevelOn`, and the vanishing escaping-window clause `hres`;
* `continuation-maps--central-removable-singularities`: the filled levels `OrderedFilledPunctureLevels` of the
  SAME `S`, `Zc`, `vc` (the filled central map, and for every escaping index its sign, profile at the centre
  `S.centre i` along `S.subsequence`, and filled map);
* `continuation-maps--central-level-chord-ends`: the chord-end statement `LimitLevelsComplete` of `D` and of the
  two autonomous end data.

The OUTPUT (`exists_matchedLevelChain`) is a `MatchedLevelChain` for exactly these objects: the central level
completed to a native `ContinuationStrip D lower upper xPos xNeg` agreeing with `vc` off its punctures, every
escaping level completed to a native `Strip` of its end datum agreeing with its recorded limit off its
punctures, the escaping levels below the zero centre on the negative end datum and those above on the positive
one, and `Matched`: the `-∞` chord of the lowest level is the original output chord, the `+∞` chord of the
highest level is the original input chord, and consecutive levels share the identical full chord (equal
paths `C(ChordInterval, M)`, chords of their common end datum). No level, subsequence or centre is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

section Structures

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (ends : Bool → StripData form) (lo hi target : Bool → Set M)

/-- **A completed escaping level** of the sequence `u` at the centres `c` along `σ`: the escaping profile
retained by the ordered-levels extraction (sign, punctures `Z`, limit `v` of the translated strips, charge
window), completed to a native `Strip` of the end datum of its sign whose map agrees with the limit off the
punctures. -/
structure CompletedEscapingLevel (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : ℕ → ℝ) (δ B χ : ℝ) where
  /-- The end of the escape (`true`: the positive collar). -/
  sign : Bool
  /-- The recorded punctures. -/
  Z : Finset R2
  /-- The recorded limit of the translated strips. -/
  v : ℂ → M
  /-- The recorded charge window. -/
  Q : Set R2
  /-- The longitudinal radius of the charge window. -/
  R : ℝ
  /-- The escaping profile of the extraction at these centres along this subsequence. -/
  profile : NativeEscapingProfile (ends sign) (lo sign) (hi sign) (target sign) u σ c sign δ B χ Z v Q R
  /-- The complete chord at `-∞`. -/
  outChord : HamiltonianChord (ends sign) (lo sign) (hi sign)
  /-- The complete chord at `+∞`. -/
  inChord : HamiltonianChord (ends sign) (lo sign) (hi sign)
  /-- The completed level. -/
  strip : Strip (ends sign) inChord outChord
  /-- The completed level is the recorded limit off the punctures. -/
  agrees : ∀ z ∈ closedStrip \ (Z : Set R2), stripMap strip.map z = realRead v z

/-- **The completed central level** of the sequence `u` along `σ`: the central level retained by the
ordered-levels extraction (`OrderedCentralLevelOn`, limit `vc`, punctures `Zc`), completed to a native
`ContinuationStrip` of `D` between complete chords of the negative and positive end data, agreeing with `vc`
off the punctures. -/
structure CompletedCentralLevel (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (δc B : ℝ) (Zc : Finset ℂ) (vc : R2 → M) where
  /-- The central level clauses of the extraction. -/
  level : OrderedCentralLevelOn u σ δc B Zc vc
  /-- The complete chord of the negative end datum at `-∞`. -/
  outChord : HamiltonianChord (ends false) (lo false) (hi false)
  /-- The complete chord of the positive end datum at `+∞`. -/
  inChord : HamiltonianChord (ends true) (lo true) (hi true)
  /-- The completed central level. -/
  strip : ContinuationStrip D lower upper inChord.val outChord.val
  /-- The completed level is the central limit off the punctures. -/
  agrees : ∀ z ∈ closedStrip \ (physicalPunctures Zc : Set R2), stripMap strip.map z = vc z

/-- **The chain of completed levels** of one selection of the ordered-levels extraction: the completed central
level and, for every other centre `S.centre i`, a completed escaping level at that centre along
`S.subsequence`, on the negative end datum below the zero centre and on the positive one above it. -/
structure MatchedLevelChain (u : ℕ → ContinuationStrip D lower upper input output)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) (δc δe B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → M) where
  /-- The completed central level. -/
  central : CompletedCentralLevel ends lo hi u S.subsequence δc B Zc vc
  /-- The completed escaping levels. -/
  level : (i : {i : Fin (N + 1) // i ≠ S.zeroIndex}) →
    CompletedEscapingLevel ends lo hi target u S.subsequence (S.centre i) δe B χ
  /-- The levels below the zero centre are on the negative end, those above on the positive end. -/
  level_sign : ∀ i, (level i).sign = decide (S.zeroIndex < i.1)

variable {ends lo hi target}

/-- The full chord at `-∞` of the level of index `i`. -/
def MatchedLevelChain.outPath {u : ℕ → ContinuationStrip D lower upper input output}
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc) (i : Fin (N + 1)) :
    C(ChordInterval, M) :=
  if h : i = S.zeroIndex then C.central.outChord.val else (C.level ⟨i, h⟩).outChord.val

/-- The full chord at `+∞` of the level of index `i`. -/
def MatchedLevelChain.inPath {u : ℕ → ContinuationStrip D lower upper input output}
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc) (i : Fin (N + 1)) :
    C(ChordInterval, M) :=
  if h : i = S.zeroIndex then C.central.inChord.val else (C.level ⟨i, h⟩).inChord.val

/-- **The chain is matched between the original outer chords**: the `-∞` chord of the lowest level is the
original output chord, the `+∞` chord of the highest level is the original input chord, and consecutive levels
share the identical full chord. -/
def MatchedLevelChain.Matched {u : ℕ → ContinuationStrip D lower upper input output}
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc) : Prop :=
  C.outPath 0 = output ∧ C.inPath (Fin.last N) = input ∧
    ∀ j : Fin N, C.inPath j.castSucc = C.outPath j.succ

end Structures

section Main

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

private theorem not_tendsto_atTop_and_atBot {f : ℕ → ℝ} (h₁ : Tendsto f atTop atTop)
    (h₂ : Tendsto f atTop atBot) : False := by
  obtain ⟨n, hn₁, hn₂⟩ := ((h₁.eventually (eventually_ge_atTop 1)).and
    (h₂.eventually (eventually_le_atBot 0))).exists
  linarith

/-- **Action `continuation-maps--level-chord-matching`, generic form.** See the module docstring. The
hypotheses besides the extraction output (`S`, `hCentral`, `hres`) and its filled levels (`hFilled`) are
properties of the fixed problem: nondegeneracy of the form, the chord-end statements of `D` and of the two end
data, the escaping-limit theorem of each end (the form in which the ordered-levels producers publish it, with
the compact region `target b` of the limits), the exact collar rays of `D`, finiteness of the complete chords of
each end datum, the outer chords being complete chords, and the energy bound of the sequence. -/
theorem exists_matchedLevelChain (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (hLLC : LimitLevelsComplete D lower upper (ends false) (ends true) (lo false) (hi false)
      (lo true) (hi true))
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
    (hout : ∃ x : HamiltonianChord (ends false) (lo false) (hi false), x.val = output)
    (hinp : ∃ x : HamiltonianChord (ends true) (lo true) (hi true), x.val = input)
    (u : ℕ → ContinuationStrip D lower upper input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {Kc : Set M} {Zc : Finset ℂ} {vc : R2 → M}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hFilled : OrderedFilledPunctureLevels ends lo hi target Kc u S δe B χ Zc vc) :
    ∃ C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc, C.Matched := by
  classical
  obtain ⟨wc, hwc, sign, Z, v, Q, R, w, hEnds, -⟩ := hFilled
  -- completion of every level
  obtain ⟨xNegC, xPosC, UC, hUC⟩ := complete_central_level hLLC hwc
  have hcomp (i : {i : Fin (N + 1) // i ≠ S.zeroIndex}) :
      ∃ (xN xP : HamiltonianChord (ends (sign i)) (lo (sign i)) (hi (sign i)))
        (U : Strip (ends (sign i)) xP xN), ∀ z ∈ closedStrip, stripMap U.map z = w i z :=
    complete_escaping_level (hLLE (sign i)) (hEnds i).2
  choose xN xP U hU using hcomp
  -- the sign of every escaping level is the side of its centre
  have hsign (i : {i : Fin (N + 1) // i ≠ S.zeroIndex}) : sign i = decide (S.zeroIndex < i.1) := by
    have hesc := (hEnds i).1.escape
    rcases lt_or_gt_of_ne i.2 with hlt | hgt
    · rw [decide_eq_false (not_lt.2 hlt.le)]
      cases hs : sign i
      · rfl
      · rw [hs] at hesc
        exact (not_tendsto_atTop_and_atBot (by simpa using hesc) (S.negative_collar hlt)).elim
    · rw [decide_eq_true hgt]
      cases hs : sign i
      · rw [hs] at hesc
        exact (not_tendsto_atTop_and_atBot (S.positive_collar hgt) (by simpa using hesc)).elim
      · rfl
  let C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc :=
    { central := ⟨hCentral, xNegC, xPosC, UC, fun z hz ↦ (hUC z hz.1).trans (hwc.eq_off hz)⟩
      level := fun i ↦ ⟨sign i, Z i, v i, Q i, R i, (hEnds i).1, xN i, xP i, U i,
        fun z hz ↦ (hU i z hz.1).trans ((hEnds i).2.eq_off hz)⟩
      level_sign := hsign }
  refine ⟨C, ?_⟩
  -- the chord sets of the two end data
  let Fs : Bool → Set C(ChordInterval, M) :=
    fun b ↦ range (fun x : HamiltonianChord (ends b) (lo b) (hi b) ↦ x.val)
  have hmem : ∀ {b b' : Bool}, b = b' → ∀ x : HamiltonianChord (ends b) (lo b) (hi b),
      x.val ∈ Fs b' := by
    rintro b b' rfl x
    exact ⟨x, rfl⟩
  have hsep (b : Bool) : ∃ ρ > 0, ∀ x ∈ Fs b, ∀ y ∈ Fs b, x ≠ y → ρ ≤ dist x y := by
    have := hfinite b
    exact exists_pos_separation_of_finite (Set.finite_range _)
  -- the neck readings on each side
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
  -- the slices of the completed levels
  let lev : Fin (N + 1) → ℝ → C(ChordInterval, M) := fun i ↦
    if h : i = S.zeroIndex then slice UC else slice (U ⟨i, h⟩).toContinuation
  have houtP (i : Fin (N + 1)) :
      C.outPath i = if h : i = S.zeroIndex then xNegC.val else (xN ⟨i, h⟩).val := rfl
  have hinP (i : Fin (N + 1)) :
      C.inPath i = if h : i = S.zeroIndex then xPosC.val else (xP ⟨i, h⟩).val := rfl
  have hℓ (i : Fin (N + 1)) : C.outPath i ∈ Fs (decide (S.zeroIndex < i)) := by
    rw [houtP]
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h]
      subst h
      exact hmem (decide_eq_false (lt_irrefl _)).symm xNegC
    · rw [dite_eq_right h]
      exact hmem (hsign ⟨i, h⟩) (xN ⟨i, h⟩)
  have hr (i : Fin (N + 1)) : C.inPath i ∈ Fs (decide (S.zeroIndex ≤ i)) := by
    rw [hinP]
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h]
      subst h
      exact hmem (decide_eq_true (le_refl _)).symm xPosC
    · rw [dite_eq_right h]
      have hd : decide (S.zeroIndex < i) = decide (S.zeroIndex ≤ i) :=
        decide_eq_decide.2 ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm h)⟩
      exact hmem ((hsign ⟨i, h⟩).trans hd) (xP ⟨i, h⟩)
  have hbot (i : Fin (N + 1)) : Tendsto (lev i) atBot (𝓝 (C.outPath i)) := by
    rw [houtP]
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h, show lev i = slice UC from dite_eq_left h]
      exact tendsto_slice_atBot UC
    · rw [dite_eq_right h, show lev i = slice (U ⟨i, h⟩).toContinuation from dite_eq_right h]
      exact tendsto_slice_atBot _
  have htop (i : Fin (N + 1)) : Tendsto (lev i) atTop (𝓝 (C.inPath i)) := by
    rw [hinP]
    by_cases h : i = S.zeroIndex
    · rw [dite_eq_left h, show lev i = slice UC from dite_eq_left h]
      exact tendsto_slice_atTop UC
    · rw [dite_eq_right h, show lev i = slice (U ⟨i, h⟩).toContinuation from dite_eq_right h]
      exact tendsto_slice_atTop _
  have hconv (i : Fin (N + 1)) : ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      Tendsto (fun n ↦ slice (u (S.subsequence n)) (S.centre i n + s)) atTop (𝓝 (lev i s)) := by
    by_cases h : i = S.zeroIndex
    · rw [show lev i = slice UC from dite_eq_left h]
      obtain ⟨-, -, -, -, hval, -⟩ := hCentral
      obtain ⟨R₀, hR₀⟩ := tendsto_slice_of_level_central hval UC
        (fun z hz ↦ (hUC z hz.1).trans (hwc.eq_off hz))
      refine ⟨R₀, fun s hs ↦ (hR₀ s hs).congr fun n ↦ ?_⟩
      rw [h, S.literal_zero]
    · rw [show lev i = slice (U ⟨i, h⟩).toContinuation from dite_eq_right h]
      exact tendsto_slice_of_level_escaping (hEnds ⟨i, h⟩).1.limit (U ⟨i, h⟩).toContinuation
        (fun z hz ↦ (hU ⟨i, h⟩ z hz.1).trans ((hEnds ⟨i, h⟩).2.eq_off hz))
  obtain ⟨xo, hxo⟩ := hout
  obtain ⟨xi, hxi⟩ := hinp
  have hxo' : output ∈ Fs false := ⟨xo, hxo⟩
  have hxi' : input ∈ Fs true := ⟨xi, hxi⟩
  show C.outPath 0 = output ∧ C.inPath (Fin.last N) = input ∧
    ∀ j : Fin N, C.inPath j.castSucc = C.outPath j.succ
  exact matched_of_readings (fun n ↦ slice (u (S.subsequence n))) (fun n ↦ continuous_slice _)
    S.centre S.zeroIndex S.literal_zero (fun n i j hij ↦ S.increasing n i j hij)
    (fun i j hij ↦ S.divergence i j hij) Fs hsep hneck lev C.outPath C.inPath hℓ hr hbot htop
    hconv hxo' hxi' (fun n ↦ tendsto_slice_atBot _)
    (fun n ↦ tendsto_slice_atTop _)

end Main

end JainFirst.Unconditional.ContinuationChordMatching
