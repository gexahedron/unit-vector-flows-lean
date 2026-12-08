module

public import JainFirst.Unconditional.ContinuationChordMatching.Chain
import all JainFirst.StripCompactnessRescaling

/-!
# A completed escaping level is determined by its centre

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The published ordered-levels and removal outputs are existentials: several of them may supply escaping
profiles (sign, punctures, limit) of the same sequence `u ∘ σ` at the same centres `c`. They all describe the
same level.

* `escapingProfile_sign_eq`: two escaping profiles of the same sequence at the same centres have the same sign
  (the side of the escape of the centres).
* `escapingProfile_limits_agree`: their limits agree on the closed strip off the union of their puncture sets
  (uniqueness of the locally uniform limit of the same translated strips).
* `completedEscaping_same`: two `CompletedEscapingLevel`s with the same `u`, `σ`, `c` have equal strip maps off
  the union of their puncture sets and equal FULL chords at both ends.

This is what consumers holding other witnesses at the same centre use: whichever witness of the published
existentials they hold, the completed level at that centre is the same, and so are the chords it matches.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- A point of the closed strip off a finite set, read as a complex number, is an unpunctured point of the
complex strip. -/
theorem equivRealProd_symm_mem_complexUnpunctured {Z : Finset R2} {z : R2} (hz : z ∈ closedStrip)
    (hZ : z ∉ (Z : Set R2)) : Complex.equivRealProdCLM.symm z ∈ complexUnpunctured Z := by
  refine ⟨?_, ?_⟩
  · change (Complex.equivRealProdCLM.symm z).im ∈ Icc (0 : ℝ) 1
    rw [Complex.equivRealProdCLM_symm_apply_im]
    exact hz
  · simpa using hZ

/-- **The sign of an escaping profile is determined by its centres**: two escaping profiles (of any end data,
labels and windows) of the same sequence at the same centres have the same sign. -/
theorem escapingProfile_sign_eq {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {c : ℕ → ℝ} {P P' : StripData form} {L₀ L₁ K L₀' L₁' K' : Set M} {s s' : Bool}
    {δ A χ δ' A' χ' : ℝ} {Z Z' : Finset R2} {v v' : ℂ → M} {Q Q' : Set R2} {R R' : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ c s δ A χ Z v Q R)
    (h' : NativeEscapingProfile P' L₀' L₁' K' u σ c s' δ' A' χ' Z' v' Q' R') : s = s' := by
  have e := h.escape
  have e' := h'.escape
  cases s <;> cases s'
  · rfl
  · obtain ⟨n, hn₁, hn₂⟩ := (((by simpa using e : Tendsto c atTop atBot).eventually
      (eventually_le_atBot 0)).and (((by simpa using e' : Tendsto c atTop atTop).eventually
      (eventually_ge_atTop 1)))).exists
    linarith
  · obtain ⟨n, hn₁, hn₂⟩ := (((by simpa using e' : Tendsto c atTop atBot).eventually
      (eventually_le_atBot 0)).and (((by simpa using e : Tendsto c atTop atTop).eventually
      (eventually_ge_atTop 1)))).exists
    linarith
  · rfl

/-- **The limit of an escaping profile is determined by its centres**: two escaping profiles of the same
sequence at the same centres have limits that agree on the closed strip off the union of their punctures. -/
theorem escapingProfile_limits_agree {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {c : ℕ → ℝ} {P P' : StripData form} {L₀ L₁ K L₀' L₁' K' : Set M} {s s' : Bool}
    {δ A χ δ' A' χ' : ℝ} {Z Z' : Finset R2} {v v' : ℂ → M} {Q Q' : Set R2} {R R' : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ c s δ A χ Z v Q R)
    (h' : NativeEscapingProfile P' L₀' L₁' K' u σ c s' δ' A' χ' Z' v' Q' R') :
    ∀ z ∈ closedStrip \ ((Z ∪ Z' : Finset R2) : Set R2), realRead v z = realRead v' z := by
  intro z hz
  have hz1 : z ∉ (Z : Set R2) := fun hm ↦
    hz.2 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hm)))
  have hz2 : z ∉ (Z' : Set R2) := fun hm ↦
    hz.2 (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hm)))
  exact tendsto_nhds_unique
    (h.limit.2.2.1.tendsto_at (equivRealProd_symm_mem_complexUnpunctured hz.1 hz1))
    (h'.limit.2.2.1.tendsto_at (equivRealProd_symm_mem_complexUnpunctured hz.1 hz2))

/-- **Uniqueness of the completed escaping level at a centre.** Two completed escaping levels of the same
sequence `u` at the same centres `c` along the same subsequence `σ` (for instance completed from two different
witnesses of the published existentials) have the same strip map off the union of their puncture sets and the
same FULL chords at `+∞` and at `-∞`. Consumers holding other witnesses at the same centre therefore get the
same completed level and the same matched chords. -/
theorem completedEscaping_same {ends : Bool → StripData form} {lo hi target : Bool → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {c : ℕ → ℝ} {δ B χ : ℝ}
    (L L' : CompletedEscapingLevel ends lo hi target u σ c δ B χ) :
    (∀ z ∈ closedStrip \ ((L.Z ∪ L'.Z : Finset R2) : Set R2),
      stripMap L.strip.map z = stripMap L'.strip.map z) ∧
    L.inChord.val = L'.inChord.val ∧ L.outChord.val = L'.outChord.val := by
  have hv : ∀ z ∈ closedStrip \ ((L.Z ∪ L'.Z : Finset R2) : Set R2),
      stripMap L.strip.map z = stripMap L'.strip.map z := by
    intro z hz
    have hz1 : z ∉ (L.Z : Set R2) := fun hm ↦
      hz.2 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hm)))
    have hz2 : z ∉ (L'.Z : Set R2) := fun hm ↦
      hz.2 (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hm)))
    rw [L.agrees z ⟨hz.1, hz1⟩, L'.agrees z ⟨hz.1, hz2⟩]
    exact escapingProfile_limits_agree L.profile L'.profile z hz
  obtain ⟨R, hR⟩ := exists_abs_fst_lt (L.Z ∪ L'.Z)
  have hslice (s : ℝ) (hs : R ≤ |s|) :
      slice L.strip.toContinuation s = slice L'.strip.toContinuation s := by
    ext t
    rw [slice_apply_eq_stripMap, slice_apply_eq_stripMap]
    exact hv _ (segment_subset_of_abs hR hs (Set.mk_mem_prod (Set.mem_singleton s) t.2))
  refine ⟨hv, ?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_slice_atTop L.strip.toContinuation)
      ((tendsto_slice_atTop L'.strip.toContinuation).congr' ?_)
    filter_upwards [eventually_ge_atTop (|R|)] with s hs
    exact (hslice s ((le_abs_self R).trans (hs.trans (le_abs_self s)))).symm
  · refine tendsto_nhds_unique (tendsto_slice_atBot L.strip.toContinuation)
      ((tendsto_slice_atBot L'.strip.toContinuation).congr' ?_)
    filter_upwards [eventually_le_atBot (-|R|)] with s hs
    have : R ≤ |s| := by
      have h1 : R ≤ |R| := le_abs_self R
      have h2 : -s ≤ |s| := neg_le_abs s
      linarith
    exact (hslice s this).symm

end JainFirst.Unconditional.ContinuationChordMatching
