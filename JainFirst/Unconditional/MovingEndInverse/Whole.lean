module

public import JainFirst.Unconditional.MovingEndInverse.Matched
public import JainFirst.Unconditional.FixedContinuationFiniteness.Separated
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.PaperInterface

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Uniform convergence of the original maps up to the two compactification edges from a single unpunctured limit and the finite set of possible end paths. -/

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

open JainFirst.Unconditional.FixedContinuationFiniteness
variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {X : Layer form}

local notation "saw" => Seen (x := fun _ ↦ i) (y := fun _ ↦ o)
local notation "paid" => Pays (high := fun _ _ ↦ U) (x := fun _ ↦ i) (y := fun _ ↦ o)

open JainFirst.NativeInterface.V2 Floer.V4
local notation "Width" => Icc (0 : ℝ) 1

theorem on_principal_rectangle (ha : ∀ n, a n = 0)
    (h : (saw) u σ a ∅ X.strip) (l r : ℝ) :
    TendstoUniformlyOn (fun n ↦ stripMap (u (σ n)).map)
      (stripMap X.strip.map) atTop (Icc l r ×ˢ Width) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc.prod isCompact_Icc)).1
  have hw : Icc l r ×ˢ Width ⊆ closedStrip \ ((∅ : Finset R2) : Set R2) :=
    fun q hq ↦ ⟨hq.2,by simp⟩
  simpa only [ha,Prod.mk_zero_zero,add_zero] using h.values.mono hw

theorem end_control {N : ℕ} {c : Fin (N+1) → ℕ → ℝ}
    (hc : ∀ j n, c j n = 0) {F : Set C(ChordInterval,M)}
    (hF : F.Finite) (ho : o ∈ F) (hi : i ∈ F)
    (hn : NearBetween u σ c F) (b : Bool) :
    UniformEnd b (fun n ↦ slice (u (σ n))) (if b then i else o) := by
  refine uniform_of_separated b _ _ (fun n ↦ continuous_slice _) ?_ hF ?_ ?_
  · intro n
    cases b
    · exact tendsto_slice_atBot _
    · exact tendsto_slice_atTop _
  · split <;> assumption
  intro ε hε
  obtain ⟨R,hR⟩ := hn ε hε
  refine ⟨R,?_⟩
  filter_upwards [hR] with n hn s hs
  refine hn s fun j ↦ ?_
  rw [hc,sub_zero]
  cases b
  · exact le_trans (le_neg.mpr (show s ≤ -R from hs)) (neg_le_abs _)
  · exact le_trans hs (le_abs_self _)

theorem whole_convergence (haZ : ∀ n, a n = 0) (h : (saw) u σ a ∅ X.strip)
    (ho : X.output = o) (hi' : X.input = i)
    (hN : UniformEnd false (fun n ↦ slice (u (σ n))) o)
    (hP : UniformEnd true (fun n ↦ slice (u (σ n))) i) :
    Tendsto (fun n ↦ (u (σ n)).map) atTop (𝓝 X.strip.map) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hd : 0 < ε/4 := by positivity
  obtain ⟨rN,hrN⟩ := hN _ hd
  obtain ⟨rP,hrP⟩ := hP _ hd
  have htN := (tendsto_slice_atBot X.strip).mono_right
    (le_of_eq (congrArg nhds ho))
  have htP := (tendsto_slice_atTop X.strip).mono_right
    (le_of_eq (congrArg nhds hi'))
  obtain ⟨a,ha⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.mp htN _ hd).and
    (eventually_le_atBot (-rN)))
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp htP _ hd).and
    (eventually_ge_atTop rP))
  have hc := Metric.tendstoUniformlyOn_iff.mp (on_principal_rectangle u (X := X) haZ h a b) _ hd
  filter_upwards [hrN,hrP,hc] with n hn hp hm
  let w := u (σ n)
  have he (s : ℝ) (t : ChordInterval) :
      dist (slice w s t) (slice X.strip s t) ≤ ε/2 := by
    by_cases h : s ≤ a
    · have h₁ := (ContinuousMap.dist_le hd.le).mp
        (hn s (ha s h).2).le t
      have h₂ := (ContinuousMap.dist_le hd.le).mp (ha s h).1.le t
      exact le_trans (dist_triangle_right _ _ (o t)) (by linarith)
    by_cases h' : b ≤ s
    · have h₁ := (ContinuousMap.dist_le hd.le).mp (hp s (hb s h').2).le t
      have h₂ := (ContinuousMap.dist_le hd.le).mp (hb s h').1.le t
      exact le_trans (dist_triangle_right _ _ (i t)) (by linarith)
    rw [slice_apply_eq_stripMap,slice_apply_eq_stripMap,dist_comm]
    exact (hm (s,t) ⟨⟨(not_le.mp h).le,(not_le.mp h').le⟩,t.property⟩).le.trans
      (by linarith)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (half_pos hε).le]
  rintro ⟨p,t⟩
  change dist (w.map (p,t)) (X.strip.map (p,t)) ≤ ε / 2
  rcases p.property.1.eq_or_lt with h | h
  · have h₀ : p = chordStart := Subtype.ext h.symm
    rw [h₀,w.atOutput,X.strip.atOutput,ho,dist_self]
    exact (half_pos hε).le
  rcases p.property.2.eq_or_lt with h' | h'
  · have h₁ : p = chordFinish := Subtype.ext h'
    rw [h₁,w.atInput,X.strip.atInput,hi',dist_self]
    exact (half_pos hε).le
  simpa only [slice_apply, stripParameter_finiteStripParameter p ⟨h,h'⟩] using
    he (finiteStripParameter p) t


end JainFirst.Unconditional.MovingEndInverse
