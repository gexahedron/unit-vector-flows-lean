module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Tails
public import JainFirst.Unconditional.ContinuationChordMatching.Chain

/-!
# The original unbroken continuation subsequence on the full square

The input is the given ordered refinement with no escaping level, no central
concentration point, and its matched completed central level. The proof
retains that exact refinement, subsequence and map. The original residual
window clause supplies uniform control of both infinite tails; the original
central convergence supplies the finite window.

This module proves the topological part of the unbroken action. Preservation
of the actual retained Fredholm index is a separate, explicitly named
class/index obligation; it is not inferred from convergence or regularity.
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
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

section Endpoints

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {input output input' output' : C(ChordInterval, M)}

/-- Read the same continuation strip at provably identical complete ends.
All maps, derivatives, tracks and energy data are literally preserved. -/
def sameEndStrip (w : ContinuationStrip D lower upper input' output')
    (hi : input' = input) (ho : output' = output) :
    ContinuationStrip D lower upper input output where
  map := w.map
  atOutput t := by simpa only [ho] using w.atOutput t
  atInput t := by simpa only [hi] using w.atInput t
  atLower := w.atLower
  atUpper := w.atUpper
  smooth := w.smooth
  equation := w.equation
  finiteEnergy := w.finiteEnergy

@[simp] theorem sameEndStrip_map (w : ContinuationStrip D lower upper input' output')
    (hi : input' = input) (ho : output' = output) :
    (sameEndStrip w hi ho).map = w.map := rfl

end Endpoints

section Convergence

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The matched central-only limit has the original full outer chords and
the original subsequence converges to its literal map on the whole square.
The only analytic inputs are the published endpoint, residual-window and
central-level clauses on the same retained continuation problem. -/
theorem converges_of_matched_central_only
    (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b))
      (fun _ ↦ lo b) (fun _ ↦ hi b) (ends b) (ends b) (lo b) (hi b) (lo b) (hi b))
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0,
      ∀ (w : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ),
      Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ,
            continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (lo b) (hi b) (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) lower upper (lo false) (hi false))
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) lower upper (lo true) (hi true))
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (lo b) (hi b)))
    (u : ℕ → ContinuationStrip D lower upper input output) {B : ℝ}
    (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
    {F : ContinuationCentreFamily Pred 0}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {vc : R2 → M}
    (C : MatchedLevelChain ends lo hi target u S δc δe B χ ∅ vc)
    (hC : C.Matched)
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n))
        atTop (𝓝 0)) :
    ∃ w : ContinuationStrip D lower upper input output,
      w.map = C.central.strip.map ∧
      (∀ z ∈ closedStrip, stripMap w.map z = vc z) ∧
      Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 w.map) := by
  have hzero (i : Fin (0 + 1)) : i = S.zeroIndex := by
    apply Fin.ext
    have hi := i.isLt
    have hz := S.zeroIndex.isLt
    omega
  have hout : C.central.outChord.val = output := by
    simpa only [MatchedLevelChain.outPath, dite_eq_left (hzero 0)] using hC.1
  have hin : C.central.inChord.val = input := by
    simpa only [MatchedLevelChain.inPath, dite_eq_left (hzero (Fin.last 0))] using hC.2.1
  let w := sameEndStrip C.central.strip hin hout
  have hw : w.map = C.central.strip.map := rfl
  have hagrees : ∀ z ∈ closedStrip, stripMap w.map z = vc z := by
    intro z hz
    exact C.central.agrees z ⟨hz, by simp [physicalPunctures]⟩
  have hloc : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (u (S.subsequence n)).map) vc atTop closedStrip := by
    simpa [physicalPunctures] using C.central.level.2.2.2.2.1
  have hres0 : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      Tendsto (fun n ↦ |a n|) atTop atTop →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n))
        atTop (𝓝 0) := by
    intro W hW hWS a ha
    apply hres W hW hWS a
    intro i
    have hi0 : i = S.zeroIndex := hzero i
    simpa only [hi0, S.literal_zero, sub_zero] using ha
  have htails (b : Bool) : ∀ ε > 0, ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s : ℝ, (if b then R ≤ s else s ≤ -R) →
        dist (slice (u (S.subsequence n)) s) (if b then input else output) < ε := by
    obtain ⟨ε₀, hε₀, hE⟩ := hEsc b
    have hRay : (if b then Ici (if b then rP else rN) else Iic (if b then rP else rN)) ⊆
        exactEndpointLocus D (ends b) lower upper (lo b) (hi b) := by
      cases b
      · simpa using hRayN
      · simpa using hRayP
    have hEnd : ∃ x : HamiltonianChord (ends b) (lo b) (hi b),
        x.val = if b then input else output := by
      cases b
      · exact ⟨C.central.outChord, hout⟩
      · exact ⟨C.central.inChord, hin⟩
    exact eventually_uniform_endpoint_tail hf (hLLE b) (htarget b) b hRay hε₀ hE
      (hfinite b) hEnd u hB hres0
  refine ⟨w, hw, hagrees, ?_⟩
  apply tendsto_compactified_maps_of_core_and_tails
    (fun n ↦ (u (S.subsequence n)).map) w.map
  · intro n t
    exact ⟨((u (S.subsequence n)).atOutput t).trans (w.atOutput t).symm,
      ((u (S.subsequence n)).atInput t).trans (w.atInput t).symm⟩
  · intro R _hR ε hε
    have hK : IsCompact (Icc (-R) R ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hKS : Icc (-R) R ×ˢ Icc (0 : ℝ) 1 ⊆ closedStrip := fun _ hz ↦ hz.2
    have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      (hloc.mono hKS)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε] with n hn s hs t
    have h := hn (s, (t : ℝ)) ⟨abs_le.1 hs, t.property⟩
    rw [dist_comm, ← hagrees (s, (t : ℝ)) t.property] at h
    simpa only [stripMap, chordParameter_coe] using h
  · intro ε hε
    obtain ⟨RN, hRN, hn⟩ := htails false ε hε
    obtain ⟨RP, hRP, hp⟩ := htails true ε hε
    refine ⟨max RN RP, hRN.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hn, hp] with n hn hp
    constructor
    · intro s hs t
      have h := hn s (by simpa using hs.trans (neg_le_neg (le_max_left RN RP)))
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := slice (u (S.subsequence n)) s) (g := output) t).trans_lt h
      simpa only [slice_apply, w.atOutput] using ht
    · intro s hs t
      have h := hp s (by simpa using (le_max_right RN RP).trans hs)
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := slice (u (S.subsequence n)) s) (g := input) t).trans_lt h
      simpa only [slice_apply, w.atInput] using ht

end Convergence

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
