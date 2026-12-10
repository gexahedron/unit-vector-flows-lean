module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual
public import JainFirst.Unconditional.ContinuationChordMatching.Neck

/-!
# Original native tail and joining-neck control

Energy exhaustion of the two supplied component readings rules out mass at
every escaping third centre.  The existing endpoint compactness theorem then
puts every remote slice near a full original chord.  The finite chord sets
and the original component readings identify those chords on the joining
neck and on both infinite tails.  No new subsequence, centre, component,
or preglue is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Readings

variable {M : Type*} [MetricSpace M]

/-- Compact reading on the closed physical strip gives uniform reading
of each full transverse slice at the same original centre. -/
theorem compactReading_tendsto_slice
    {w : ℕ → C(Square, M)} {a : ℕ → ℝ} {v : C(Square, M)}
    (h : CompactReading w a v) (s : ℝ) :
    Tendsto (fun n ↦ (w n).curry (stripParameter (a n + s))) atTop
      (𝓝 (v.curry (stripParameter s))) := by
  apply tendsto_of_tendstoUniformlyOn_segment
    (h ({s} ×ˢ Icc (0 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
      (fun _ hz ↦ hz.2))
  · intro n t
    change (w n) (stripParameter (a n + s), t) =
      stripMap (w n) ((s, (t : ℝ)) + (a n, 0))
    simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, chordParameter_coe, add_comm]
  · intro t
    change v (stripParameter s, t) = stripMap v (s, (t : ℝ))
    simp only [stripMap, chordParameter_coe]

end Readings

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M}

variable (hω : form.IsNondegenerate)
  (ends : Bool → StripData form) (lo hi target : Bool → Set M)
  (input : HamiltonianChord (ends true) (lo true) (hi true))
  (output : HamiltonianChord (ends false) (lo false) (hi false))
  (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b))
    (fun _ ↦ lo b) (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
  (htarget : ∀ b, IsCompact (target b))
  (hEsc : ∀ b : Bool, ∃ ε₀ > 0,
    ∀ (v : ℕ → ContinuationStrip D lower upper input.val output.val) (c : ℕ → ℝ),
      Tendsto c atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (v n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset Point) (f : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ,
            continuationDensity D (v (τ n)).map (q + (c (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (lo b) (hi b) (target b)
          (fun n ↦ shiftedComplexMap (v (τ n)) (c (τ n))) Z f)
  {rN rP : ℝ}
  (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) lower upper (lo false) (hi false))
  (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) lower upper (lo true) (hi true))

include hω hLLE htarget hEsc hRayN hRayP in
/-- The original endpoint compactness theorem turns two-level energy
exhaustion into proximity to one of the original full signed-end chords.
It applies simultaneously to both tails and the joining interval. -/
theorem native_twoLevel_near_chord
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    {B : ℝ} (hB : ∀ n, (w n).energy ≤ B) (a : ℕ → ℝ)
    (hres : ∀ W : Set Point, IsCompact W → W ⊆ closedStrip → ∀ c : ℕ → ℝ,
      Tendsto (fun n ↦ |c n|) atTop atTop →
      Tendsto (fun n ↦ |c n - a n|) atTop atTop →
      Tendsto (fun n ↦ continuationNativeWindowMass w W n (c n)) atTop (𝓝 0)) :
    ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → R ≤ |s| → R ≤ |s - a n| →
      ∃ x ∈ range (fun x : HamiltonianChord (ends b) (lo b) (hi b) ↦ x.val),
        dist (slice (w n) s) x < ε := by
  let c : Fin 2 → ℕ → ℝ := fun i n ↦ if i = 0 then 0 else a n
  have hc : ∀ n, c (0 : Fin 2) n = 0 := by simp [c]
  have hres' (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip)
      (b : ℕ → ℝ)
      (hb : ∀ i, Tendsto (fun n ↦ |b n - c i n|) atTop atTop) :
      Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) :=
    hres W hW hWS b (by simpa [c] using hb (0 : Fin 2))
      (by simpa [c] using hb (1 : Fin 2))
  intro b ε hε
  obtain ⟨ε₀,hε₀,hE⟩ := hEsc b
  have hRay :
      (if b then Ici (if b then rP else rN) else Iic (if b then rP else rN)) ⊆
        exactEndpointLocus D (ends b) lower upper (lo b) (hi b) := by
    cases b
    · simpa using hRayN
    · simpa using hRayP
  obtain ⟨R,hR⟩ := eventually_slice_near_chord hω (hLLE b) (htarget b) b hRay
    hε₀ hE w hB (σ := id) c (0 : Fin 2) hc hres' ε hε
  refine ⟨R, hR.mono ?_⟩
  intro n hn s hs hz ha
  obtain ⟨x,hx⟩ := hn s hs (fun i ↦ by
    fin_cases i
    · simpa [c] using hz
    · simpa [c] using ha)
  exact ⟨x.val, ⟨x,rfl⟩, hx⟩

variable (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b)))

include hω hLLE htarget hEsc hRayN hRayP hfinite in
/-- Negative breaking confinement from the literal original smooth
readings and energy sum.  The same supplied centre controls both tails
and the entire joining interval.  Energy boundedness and remote-window
vanishing are derived here, not added as assumptions. -/
theorem negative_native_complementary_control
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends false) (lo false) (hi false))
    (centre : ContinuationStrip D lower upper input.val middle.val)
    (u : Strip (ends false) middle output) (a : ℕ → ℝ)
    (ha : Tendsto a atTop atBot)
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      a n + R ≤ -R ∧
      (∀ s ≤ a n - R, dist (slice (w n) s) output.val < θ) ∧
      (∀ s ≥ R, dist (slice (w n) s) input.val < θ) ∧
      (∀ s ∈ Icc (a n + R) (-R), dist (slice (w n) s) middle.val < θ) := by
  have hExact : D.ExactOnStripData (ends false) (Iic rN) :=
    ⟨fun s hs ↦ (hRayN hs).1, fun s hs ↦ (hRayN hs).2.1⟩
  obtain ⟨B,hB⟩ := hEnergy.bddAbove_range
  have hres (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip)
      (b : ℕ → ℝ) (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
      (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop) :
      Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) :=
    negativeSmoothReading_residualWindowMass hω hExact w centre u a b ha
      hCentral hEndpoint hEnergy W hW hWS hb hba
  have hnear := native_twoLevel_near_chord hω ends lo hi target input output
    hLLE htarget hEsc hRayN hRayP w (fun n ↦ hB (mem_range_self n)) a hres
  let F : Bool → Set C(ChordInterval, M) := fun b ↦
    range (fun x : HamiltonianChord (ends b) (lo b) (hi b) ↦ x.val)
  have hsep (b : Bool) :
      ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y := by
    have := hfinite b
    exact exists_pos_separation_of_finite (Set.finite_range _)
  apply negative_complementary_control (fun n ↦ slice (w n))
    (fun _ ↦ continuous_slice _) a ha F hsep hnear
    (slice centre) (slice u.toContinuation) output.val middle.val input.val
    ⟨output,rfl⟩ ⟨middle,rfl⟩ ⟨input,rfl⟩
  · intro s
    simpa [slice] using compactReading_tendsto_slice hCentral.values s
  · intro s
    exact compactReading_tendsto_slice hEndpoint.values s
  · exact tendsto_slice_atTop centre
  · exact tendsto_slice_atTop u.toContinuation
  · exact fun _ ↦ tendsto_slice_atBot _
  · exact fun _ ↦ tendsto_slice_atTop _
  · exact hθ

include hω hLLE htarget hEsc hRayN hRayP hfinite in
/-- Positive breaking confinement, with all original full chords and
the unchanged original positive centres. -/
theorem positive_native_complementary_control
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends true) (lo true) (hi true))
    (centre : ContinuationStrip D lower upper middle.val output.val)
    (u : Strip (ends true) input middle) (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop)
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      R ≤ a n - R ∧
      (∀ s ≤ -R, dist (slice (w n) s) output.val < θ) ∧
      (∀ s ≥ a n + R, dist (slice (w n) s) input.val < θ) ∧
      (∀ s ∈ Icc R (a n - R), dist (slice (w n) s) middle.val < θ) := by
  have hExact : D.ExactOnStripData (ends true) (Ici rP) :=
    ⟨fun s hs ↦ (hRayP hs).1, fun s hs ↦ (hRayP hs).2.1⟩
  obtain ⟨B,hB⟩ := hEnergy.bddAbove_range
  have hres (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip)
      (b : ℕ → ℝ) (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
      (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop) :
      Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) :=
    positiveSmoothReading_residualWindowMass hω hExact w centre u a b ha
      hCentral hEndpoint hEnergy W hW hWS hb hba
  have hnear := native_twoLevel_near_chord hω ends lo hi target input output
    hLLE htarget hEsc hRayN hRayP w (fun n ↦ hB (mem_range_self n)) a hres
  let F : Bool → Set C(ChordInterval, M) := fun b ↦
    range (fun x : HamiltonianChord (ends b) (lo b) (hi b) ↦ x.val)
  have hsep (b : Bool) :
      ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y := by
    have := hfinite b
    exact exists_pos_separation_of_finite (Set.finite_range _)
  apply positive_complementary_control (fun n ↦ slice (w n))
    (fun _ ↦ continuous_slice _) a ha F hsep hnear
    (slice centre) (slice u.toContinuation) output.val middle.val input.val
    ⟨output,rfl⟩ ⟨middle,rfl⟩ ⟨input,rfl⟩
  · intro s
    simpa [slice] using compactReading_tendsto_slice hCentral.values s
  · intro s
    exact compactReading_tendsto_slice hEndpoint.values s
  · exact tendsto_slice_atTop centre
  · exact tendsto_slice_atTop u.toContinuation
  · exact fun _ ↦ tendsto_slice_atBot _
  · exact fun _ ↦ tendsto_slice_atTop _
  · exact hθ

end JainFirst.Unconditional.ContinuationPreglueCloseness
