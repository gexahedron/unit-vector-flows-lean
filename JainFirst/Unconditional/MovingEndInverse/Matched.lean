module

public import JainFirst.Unconditional.MovingEndInverse.Seen
public import JainFirst.Unconditional.ContinuationChordMatching.Matching

/-! Match full chord paths by working in the finite union of both endpoint sets.
Translate the first centre to zero for the abstract path lemma only. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable {input output : C(ChordInterval,M)}

def NearBetween (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) input output)
    {ι : Type} (σ : ℕ → ℕ) (c : ι → ℕ → ℝ) (F : Set C(ChordInterval,M)) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, (∀ i, R ≤ |s - c i n|) →
    ∃ x ∈ F, dist (slice (u (σ n)) s) x < ε

theorem seen_matched (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) input output)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N+1) → ℕ → ℝ)
    (hinc : ∀ n i j, i < j → c i n < c j n)
    (hdiv : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    {F : Set C(ChordInterval,M)} (hF : F.Finite)
    (hout : output ∈ F) (hin : input ∈ F)
    (hn : NearBetween u σ c F)
    {A : Fin (N+1) → ContinuationData form} {l h : Fin (N+1) → ChordInterval → Set M}
    {i o : Fin (N+1) → C(ChordInterval,M)}
    (v : ∀ j, ContinuationStrip (A j) (l j) (h j) (i j) (o j))
    (hi : ∀ j, i j ∈ F) (ho : ∀ j, o j ∈ F)
    (hv : ∀ j, ∃ Z, Seen (x := fun _ ↦ input) (y := fun _ ↦ output) u σ (c j) Z (v j)) :
    o 0 = output ∧ i (Fin.last N) = input ∧ ∀ j : Fin N, i j.castSucc = o j.succ := by
  let p n s := slice (u (σ n)) (c 0 n + s)
  let a j n := c j n - c 0 n
  have hp (n : ℕ) : Continuous (p n) :=
    (continuous_slice _).comp (continuous_const.add continuous_id)
  refine matched_of_readings p hp a 0 (fun n ↦ sub_self _) (fun n i j h ↦
    sub_lt_sub_right (hinc n i j h) _) ?_ (fun _ ↦ F)
    (fun _ ↦ exists_pos_separation_of_finite hF) ?_ (fun j ↦ slice (v j)) o i ho hi
    (fun _ ↦ tendsto_slice_atBot _) (fun _ ↦ tendsto_slice_atTop _) ?_ hout hin ?_ ?_
  · intro j k hjk
    simpa only [a,sub_sub_sub_cancel_right] using hdiv j k hjk
  · intro _ ε hε
    obtain ⟨R,hR⟩ := hn ε hε
    refine ⟨R,?_⟩
    filter_upwards [hR] with n hl s _ hs
    apply hl
    intro j
    rw [show c 0 n + s - c j n = s - a j n by unfold a; ring]
    exact hs j
  · intro j
    obtain ⟨Z,hZ⟩ := hv j
    obtain ⟨R,hR⟩ := hZ.slices
    refine ⟨R, fun s hs ↦ (hR s hs).congr' (Eventually.of_forall fun n ↦ ?_)⟩
    dsimp only [p,a]
    rw [show c 0 n + (c j n - c 0 n + s) = c j n + s by ring]
  · exact fun n ↦ (tendsto_slice_atBot _).comp (tendsto_atBot_add_const_left _ (c 0 n) tendsto_id)
  exact fun n ↦ (tendsto_slice_atTop _).comp (tendsto_atTop_add_const_left _ (c 0 n) tendsto_id)

end JainFirst.Unconditional.MovingEndInverse
