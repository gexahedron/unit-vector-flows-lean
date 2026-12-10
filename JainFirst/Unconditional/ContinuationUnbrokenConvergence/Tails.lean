module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Generic
public import JainFirst.Unconditional.ContinuationChordMatching.Neck

/-!
# Uniform original endpoint control when the only centre is zero

The ordered-level extraction already makes the energy of every compact
window escaping all retained centres tend to zero.  With no escaping level,
the sole centre is zero.  The published neck theorem then places every far
slice near a complete chord of the identical endpoint datum.  Finiteness of
that chord set, continuity of each slice path, and the original full end of
each source strip identify this chord throughout the infinite ray.

No uniform asymptotic constant for the source strips is assumed, and no new
subsequence or extracted level is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Every sufficiently far slice of the original subsequence is uniformly
near its original endpoint path.  The sign chooses the positive/input or
negative/output end; the residual clause is that of a sole centre at zero. -/
theorem eventually_uniform_endpoint_tail
    (hf : form.IsNondegenerate) {P : StripData form} {L₀ L₁ : Set M}
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P)
      (fun _ ↦ L₀) (fun _ ↦ L₁) P P L₀ L₁ L₀ L₁)
    {K : Set M} (hK : IsCompact K) (b : Bool) {r : ℝ}
    (hRay : (if b then Ici r else Iic r) ⊆ exactEndpointLocus D P lower upper L₀ L₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hEsc : ∀ (w : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ),
      Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ,
            continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit P L₀ L₁ K
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    (hFinite : Finite (HamiltonianChord P L₀ L₁))
    (hEndpoint : ∃ x : HamiltonianChord P L₀ L₁,
      x.val = if b then input else output)
    (u : ℕ → ContinuationStrip D lower upper input output) {Bd : ℝ}
    (hBd : ∀ n, (u n).energy ≤ Bd) {σ : ℕ → ℕ}
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      Tendsto (fun n ↦ |a n|) atTop atTop →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (σ n) (a n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then R ≤ s else s ≤ -R) →
      dist (slice (u (σ n)) s) (if b then input else output) < ε := by
  letI := hFinite
  let F : Set C(ChordInterval, M) := Set.range (fun x : HamiltonianChord P L₀ L₁ ↦ x.val)
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_separation_of_finite
    (Set.finite_range (fun x : HamiltonianChord P L₀ L₁ ↦ x.val))
  intro ε hε
  let η : ℝ := min ε (ρ / 2)
  have hη : 0 < η := lt_min hε (half_pos hρ)
  have hηε : η ≤ ε := min_le_left _ _
  have hηρ : η ≤ ρ / 2 := min_le_right _ _
  have hsepη : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * η ≤ dist x y := by
    intro x hx y hy hxy
    have h := hsep x hx y hy hxy
    linarith
  have hzero : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i : Fin 1, Tendsto (fun n ↦ |a n - (fun (_ : Fin 1) (_ : ℕ) ↦ (0 : ℝ)) i n|)
        atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (σ n) (a n)) atTop (𝓝 0) := by
    intro W hW hWS a ha
    apply hres W hW hWS a
    simpa only [sub_zero] using ha 0
  obtain ⟨R₀, hnear⟩ := eventually_slice_near_chord hf hLLE hK b hRay hε₀ hEsc u hBd
    (σ := σ) (N := 0) (fun _ _ ↦ 0) 0 (fun _ ↦ rfl) hzero η hη
  let R : ℝ := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hEnd : (if b then input else output) ∈ F := hEndpoint
  refine ⟨R, hR, ?_⟩
  filter_upwards [hnear] with n hn
  cases b with
  | false =>
    have hPin : ∀ s : ℝ, s ≤ -R →
        ∃ x ∈ F, dist (slice (u (σ n)) s) x < η := by
      intro s hs
      have hsneg : s < 0 := by linarith
      obtain ⟨x, hx⟩ := hn s (by simpa using hsneg) (fun _ ↦ by
        simp only [sub_zero, abs_of_neg hsneg]
        linarith)
      exact ⟨x.val, ⟨x, rfl⟩, hx⟩
    intro s hs
    exact lt_of_lt_of_le
      (dist_lt_of_near_atBot (continuous_slice _) hη hsepη hEnd
        (tendsto_slice_atBot _) hPin hs) hηε
  | true =>
    have hPin : ∀ s : ℝ, R ≤ s →
        ∃ x ∈ F, dist (slice (u (σ n)) s) x < η := by
      intro s hs
      have hspos : 0 < s := hR.trans_le hs
      obtain ⟨x, hx⟩ := hn s (by simpa using hspos) (fun _ ↦ by
        simp only [sub_zero, abs_of_pos hspos]
        exact hR₀R.trans hs)
      exact ⟨x.val, ⟨x, rfl⟩, hx⟩
    intro s hs
    exact lt_of_lt_of_le
      (dist_lt_of_near_atTop (continuous_slice _) hη hsepη hEnd
        (tendsto_slice_atTop _) hPin hs) hηε

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
