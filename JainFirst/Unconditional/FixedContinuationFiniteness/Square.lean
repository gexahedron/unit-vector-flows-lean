module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Separated
public import JainFirst.Unconditional.FixedContinuationFiniteness.Collapse
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.PaperInterface

/-! From a single completed central level to convergence on the whole compactified strip. Both outer Hamiltonian paths are retained. -/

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

open JainFirst.Floer.V4

theorem on_rectangles (hZ : Zc = ∅) (a b : ℝ) :
    TendstoUniformlyOn (fun n ↦ stripMap (u (S.subsequence n)).map)
      (stripMap C.central.strip.map) atTop (Icc a b ×ˢ Width) := by
  let W := Icc a b ×ˢ Width
  have hw (q : Point) (hq : q ∈ W) :
      q ∈ closedStrip ∩ (physicalPunctures Zc : Set Point)ᶜ := by
    refine ⟨hq.2, ?_⟩
    simp [hZ,physicalPunctures]
  have hc : TendstoUniformlyOn (fun n ↦ stripMap (u (S.subsequence n)).map)
      vc atTop W :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
      (C.central.level.2.2.2.2.1.mono fun q hq ↦ hw q hq)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with n hn q hq
  rw [C.central.agrees q (hw q hq)]
  exact hn q hq

theorem square_convergence (hZ : Zc = ∅)
    (ho : C.central.outChord.val = output) (hi' : C.central.inChord.val = input)
    (hN : UniformEnd false (fun n ↦ slice (u (S.subsequence n))) output)
    (hP : UniformEnd true (fun n ↦ slice (u (S.subsequence n))) input) :
    Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 C.central.strip.map) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hd : 0 < ε/4 := by positivity
  obtain ⟨rN,hrN⟩ := hN _ hd
  obtain ⟨rP,hrP⟩ := hP _ hd
  have htN := (tendsto_slice_atBot C.central.strip).mono_right
    (le_of_eq (congrArg nhds ho))
  have htP := (tendsto_slice_atTop C.central.strip).mono_right
    (le_of_eq (congrArg nhds hi'))
  obtain ⟨a,ha⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.mp htN _ hd).and
    (eventually_le_atBot (-rN)))
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp htP _ hd).and
    (eventually_ge_atTop rP))
  have hc := Metric.tendstoUniformlyOn_iff.mp (on_rectangles C hZ a b) _ hd
  filter_upwards [hrN,hrP,hc] with n hn hp hm
  let w := u (S.subsequence n)
  have he (s : ℝ) (t : ChordInterval) :
      dist (slice w s t) (slice C.central.strip s t) ≤ ε/2 := by
    by_cases h : s ≤ a
    · have h₁ := (ContinuousMap.dist_le hd.le).mp
        (hn s (ha s h).2).le t
      have h₂ := (ContinuousMap.dist_le hd.le).mp (ha s h).1.le t
      exact le_trans (dist_triangle_right _ _ (output t)) (by linarith)
    by_cases h' : b ≤ s
    · have h₁ := (ContinuousMap.dist_le hd.le).mp (hp s (hb s h').2).le t
      have h₂ := (ContinuousMap.dist_le hd.le).mp (hb s h').1.le t
      exact le_trans (dist_triangle_right _ _ (input t)) (by linarith)
    rw [slice_apply_eq_stripMap,slice_apply_eq_stripMap,dist_comm]
    exact (hm (s,t) ⟨⟨(not_le.mp h).le,(not_le.mp h').le⟩,t.property⟩).le.trans
      (by linarith)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (half_pos hε).le]
  rintro ⟨p,t⟩
  change dist (w.map (p,t)) (C.central.strip.map (p,t)) ≤ ε / 2
  rcases p.property.1.eq_or_lt with h | h
  · have h₀ : p = chordStart := Subtype.ext h.symm
    rw [h₀,w.atOutput,C.central.strip.atOutput,ho,dist_self]
    exact (half_pos hε).le
  rcases p.property.2.eq_or_lt with h' | h'
  · have h₁ : p = chordFinish := Subtype.ext h'
    rw [h₁,w.atInput,C.central.strip.atInput,hi',dist_self]
    exact (half_pos hε).le
  simpa only [slice_apply, stripParameter_finiteStripParameter p ⟨h,h'⟩] using
    he (finiteStripParameter p) t

end JainFirst.Unconditional.FixedContinuationFiniteness
