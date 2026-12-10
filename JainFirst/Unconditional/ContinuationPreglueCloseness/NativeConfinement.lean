module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl

/-! The two signs of the original breaking-confinement theorem on one
fixed native problem.  Every quantified sequence and component retains its
complete original chord paths and its literal physical energy. -/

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

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Whole-neck and two-tail confinement for both original breaking
signs.  The central level remains at zero, and every conclusion keeps the
supplied autonomous representative and its exact original centres. -/
def NativeBreakingConfinement (D : ContinuationData form)
    (lower upper : ChordInterval → Set M)
    (ends : Bool → StripData form) (lo hi : Bool → Set M) : Prop :=
  (∀ (input : HamiltonianChord (ends true) (lo true) (hi true))
    (output : HamiltonianChord (ends false) (lo false) (hi false))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends false) (lo false) (hi false))
    (centre : ContinuationStrip D lower upper input.val middle.val)
    (u : Strip (ends false) middle output) (a : ℕ → ℝ),
    Tendsto a atTop atBot →
    SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map →
    SmoothReading (I := I) (fun n ↦ (w n).map) a u.map →
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)) →
    ∀ θ > 0, ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      a n + R ≤ -R ∧
      (∀ s ≤ a n - R, dist (slice (w n) s) output.val < θ) ∧
      (∀ s ≥ R, dist (slice (w n) s) input.val < θ) ∧
      (∀ s ∈ Icc (a n + R) (-R), dist (slice (w n) s) middle.val < θ)) ∧
  (∀ (input : HamiltonianChord (ends true) (lo true) (hi true))
    (output : HamiltonianChord (ends false) (lo false) (hi false))
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends true) (lo true) (hi true))
    (centre : ContinuationStrip D lower upper middle.val output.val)
    (u : Strip (ends true) input middle) (a : ℕ → ℝ),
    Tendsto a atTop atTop →
    SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map →
    SmoothReading (I := I) (fun n ↦ (w n).map) a u.map →
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)) →
    ∀ θ > 0, ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      R ≤ a n - R ∧
      (∀ s ≤ -R, dist (slice (w n) s) output.val < θ) ∧
      (∀ s ≥ a n + R, dist (slice (w n) s) input.val < θ) ∧
      (∀ s ∈ Icc R (a n - R), dist (slice (w n) s) middle.val < θ))

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Original endpoint compactness, exact collars, complete limit chords
and finite original chord sets suffice for both signs of confinement.
The proof uses the supplied components' energy sum to obtain every
remote-window estimate; it does not assume a neck estimate. -/
theorem nativeBreakingConfinement_of_originalEnds
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    (hω : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b))
      (fun _ ↦ lo b) (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ (input : HamiltonianChord (ends true) (lo true) (hi true))
      (output : HamiltonianChord (ends false) (lo false) (hi false)) (b : Bool),
      ∃ ε₀ > 0,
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
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b))) :
    NativeBreakingConfinement D lower upper ends lo hi := by
  constructor
  · intro input output w middle centre u a ha hCentral hEndpoint hEnergy θ hθ
    exact negative_native_complementary_control hω ends lo hi target input output
      hLLE htarget (hEsc input output) hRayN hRayP hfinite
      w middle centre u a ha hCentral hEndpoint hEnergy θ hθ
  · intro input output w middle centre u a ha hCentral hEndpoint hEnergy θ hθ
    exact positive_native_complementary_control hω ends lo hi target input output
      hLLE htarget (hEsc input output) hRayN hRayP hfinite
      w middle centre u a ha hCentral hEndpoint hEnergy θ hθ

end JainFirst.Unconditional.ContinuationPreglueCloseness
