module

public import JainFirst.Unconditional.MovingEndInverse.Matched
public import JainFirst.Unconditional.MovingTransitionIntegral.Graph

/-! Keep the boundary clock and both complete paths on each completed level. -/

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

open MovingTransitionIntegral

structure Layer (form : SmoothTwoForm I M) where
  data : ContinuationData form
  lower : ChordInterval → Set M
  upper : ChordInterval → Set M
  input : C(ChordInterval,M)
  output : C(ChordInterval,M)
  strip : ContinuationStrip data lower upper input output
  clock : ℝ → ℝ
  start : ℝ
  finish : ℝ

variable {A : ContinuationData form} {l h : ChordInterval → Set M}
  {i o : C(ChordInterval,M)}

def bundle (w : ContinuationStrip A l h i o) (ρ : ℝ → ℝ) (r s : ℝ) : Layer form :=
  ⟨A,l,h,i,o,w,ρ,r,s⟩

def LegAt (A : ContinuationData form) (l : ChordInterval → Set M)
    (P : StripData form) (L₀ L₁ U : Set M)
    (ρ : ℝ → ℝ) (r s : ℝ) (X : Layer form) : Prop :=
  ∃ (y : HamiltonianChord P L₀ U) (x : HamiltonianChord P L₁ U)
    (w : ContinuationStrip A l (fun _ ↦ U) x.val y.val), X = bundle w ρ r s

def EndAt (P : StripData form) (L₀ U : Set M) (r : ℝ) (X : Layer form) : Prop :=
  LegAt (ContinuationData.ofStripData P) (fun _ ↦ L₀) P L₀ L₀ U (fun _ ↦ r) r r X

theorem EndAt.flat {P : StripData form} {L₀ : Set M} {r : ℝ} {X : Layer form}
    (h : EndAt P L₀ U r X) : Flat P X.data X.clock r r := by
  obtain ⟨y,x,w,rfl⟩ := h
  exact ⟨rfl,fun _ ↦ rfl,rfl⟩

variable (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)

def Observed (σ : ℕ → ℕ) (a : ℕ → ℝ) (X : Layer form) : Prop :=
  ∃ Z, Seen (x := fun _ ↦ i) (y := fun _ ↦ o) u σ a Z X.strip

def Fits {n : ℕ} (X : Fin (n+1) → Layer form) (i o : C(ChordInterval,M)) : Prop :=
  (X 0).output = o ∧ (X (Fin.last n)).input = i ∧
  ∀ j : Fin n, (X j.castSucc).input = (X j.succ).output

def Linked {n : ℕ} (X : Fin (n+1) → Layer form) (r : ℝ) : Prop :=
  (X 0).start = r ∧ (X (Fin.last n)).finish = r ∧
  ∀ j : Fin n, (X j.castSucc).finish = (X j.succ).start

theorem fits_of_observed {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N+1) → ℕ → ℝ)
    (hinc : ∀ n i j, i < j → c i n < c j n)
    (hdiv : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    {F : Set C(ChordInterval,M)} (hF : F.Finite) (ho : o ∈ F) (hi : i ∈ F)
    (hn : NearBetween u σ c F) (X : Fin (N+1) → Layer form)
    (hm : ∀ j, (X j).output ∈ F ∧ (X j).input ∈ F)
    (hv : ∀ j, Observed u σ (c j) (X j)) :
    Fits X i o :=
  seen_matched u σ c hinc hdiv hF ho hi hn
    (A := fun j ↦ (X j).data) (l := fun j ↦ (X j).lower) (h := fun j ↦ (X j).upper)
    (i := fun j ↦ (X j).input) (o := fun j ↦ (X j).output) (fun j ↦ (X j).strip)
    (fun j ↦ (hm j).2) (fun j ↦ (hm j).1) hv

theorem observed_energy_le {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N+1) → ℕ → ℝ)
    (hdiv : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (X : Fin (N+1) → Layer form) (hv : ∀ j, Observed u σ (c j) (X j))
    {L : ℝ} (hL : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 L)) :
    ∑ j, (X j).strip.energy ≤ L := by
  refine seen_energy_le (x := fun _ ↦ i) (y := fun _ ↦ o) c ?_
    (A := fun j ↦ (X j).data) (l := fun j ↦ (X j).lower) (h := fun j ↦ (X j).upper)
    (i := fun j ↦ (X j).input) (o := fun j ↦ (X j).output)
    (fun j ↦ (X j).strip) (u := u) hv hL
  intro j k hj
  rcases hj.lt_or_gt with h|h
  · exact tendsto_atTop_mono (fun n ↦ (le_abs_self _).trans_eq (abs_sub_comm _ _)) (hdiv j k h)
  exact tendsto_atTop_mono (fun n ↦ le_abs_self _) (hdiv k j h)

end JainFirst.Unconditional.MovingEndInverse
