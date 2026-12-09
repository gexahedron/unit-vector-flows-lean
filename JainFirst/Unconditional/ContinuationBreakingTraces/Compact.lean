module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly

/-!
# Boundary positions from the retained preglue clauses; fixed-brane breakings

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`).

The eventual neck threshold of the record comes from ONE compact set of lower and one of upper
boundary positions that contains the boundary of every long preglue. The frames lane proves this
from an exact collar (`exists_negative_boundaryCompacts`, Assembly.lean; `exists_negative_compactImage`,
Neck.lean), using the collar only to produce the preglue clauses `NegativeBreakingPreglueAt`. Here
the same proofs start from the clauses themselves, which are the field `preglue_at` of every
retained family (`negative_boundaryCompacts_of_at`, `positive_boundaryCompacts_of_at`,
`negative_compactImage_of_at`, `positive_compactImage_of_at`); nothing is re-chosen.

`nonempty_negativeBoundaryTraces`, `nonempty_positiveBoundaryTraces`: every member of
`NegativeBreakingFrames` / `PositiveBreakingFrames` (hence of `NegativeCompactFrames` /
`PositiveCompactFrames`) of a datum with constant tracks `L₀`, `L₁` and fixed embedded branes with
supports `L₀`, `L₁` has boundary traces (`BreakingBoundaryTraces`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Positions

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}

/-- **Boundary positions of a negative breaking from its preglue clauses.** From the preglue clauses
at a threshold `R₀` (the field `preglue_at` of a retained family): one compact set of lower and one
of upper boundary positions, inside the two boundary sets, contains the boundary of every long
preglue. (The proof of `exists_negative_boundaryCompacts` with the clauses given.) -/
theorem negative_boundaryCompacts_of_at {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val) (u : Strip P x y) {R₀ : ℝ}
    (hR₀ : NegativeBreakingPreglueAt C w u R₀) :
    ∃ K₀ K₁ : Set M, IsCompact K₀ ∧ K₀ ⊆ L₀ ∧ IsCompact K₁ ∧ K₁ ⊆ L₁ ∧
      ∀ᶠ R : ℝ in atTop, ∀ c, negativeBreakingPreglue C w u R (c, chordStart) ∈ K₀ ∧
        negativeBreakingPreglue C w u R (c, chordFinish) ∈ K₁ := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨boundaryCompact₀ C u.map w.map ε, boundaryCompact₁ C u.map w.map ε,
    isCompact_boundaryCompact₀ C _ _ hball,
    boundaryCompact₀_subset C (fun c ↦ u.atLower c) (fun c ↦ w.atLower c) hball,
    isCompact_boundaryCompact₁ C _ _ hball,
    boundaryCompact₁_subset C (fun c ↦ u.atUpper c) (fun c ↦ w.atUpper c) hball, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro c
  by_cases hb : c ≤ stripParameter (-(R / 2) - 1)
  · rw [hA.beyond_compact (c, chordStart) hb, hA.beyond_compact (c, chordFinish) hb,
      compactStripShift_apply, compactStripShift_apply]
    exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), Or.inl (Or.inl ⟨_, rfl⟩)⟩
  by_cases hc : stripParameter (-(R / 2) + 1) ≤ c
  · rw [hA.central_compact (c, chordStart) hc, hA.central_compact (c, chordFinish) hc]
    exact ⟨Or.inl (Or.inr ⟨_, rfl⟩), Or.inl (Or.inr ⟨_, rfl⟩)⟩
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (p := (c, chordStart)) (lt_of_not_ge hb)
    (lt_of_not_ge hc)
  have hcs : c = stripParameter s := congrArg Prod.fst hp
  subst hcs
  have hwin : |s + R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : ((s, (0 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h1 : ((s, (1 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  obtain ⟨hus0, hun0, hws0, hwn0⟩ := hW (s, 0) (by simp) (le_of_lt hwin)
  obtain ⟨hus1, hun1, hws1, hwn1⟩ := hW (s, 1) (by simp) (le_of_lt hwin)
  have hsp (t : ℝ) : ((s, t) + (R, 0) : Point) = (s + R, t) := Prod.ext rfl (add_zero t)
  constructor
  · rw [← stripMap_lower, hA.formula _ h0]
    unfold ChordFlowCoordinates.negativeFormula
    rw [C.flow_zero, C.negativeSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (norm_cutoff_combination_lt hun0 hwn0 _).le⟩,
      rfl⟩
    have hu : C.straight u.map ((s, (0 : ℝ)) + (R, 0)) ∈ L₀ := by
      rw [hsp, C.straight_lower, stripMap_lower]
      exact u.atLower _
    have hw : C.straight w.map (s, (0 : ℝ)) ∈ L₀ := by
      rw [C.straight_lower, stripMap_lower]
      exact w.atLower _
    exact C.lowerPlane.add_mem (C.lowerPlane.smul_mem _ ((C.lower_image hus0).mpr hu))
      (C.lowerPlane.smul_mem _ ((C.lower_image hws0).mpr hw))
  · rw [← stripMap_upper, hA.formula _ h1]
    unfold ChordFlowCoordinates.negativeFormula
    rw [C.negativeSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr
      (norm_cutoff_combination_lt hun1 hwn1 _).le⟩, rfl⟩, rfl⟩
    have hu : C.straight u.map ((s, (1 : ℝ)) + (R, 0)) ∈ C.flow 1 ⁻¹' L₁ := by
      rw [hsp]
      change C.back 1 (stripMap u.map (s + R, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
    have hw : C.straight w.map (s, (1 : ℝ)) ∈ C.flow 1 ⁻¹' L₁ := by
      change C.back 1 (stripMap w.map (s, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (w.atUpper _)
    exact C.upperPlane.add_mem (C.upperPlane.smul_mem _ ((C.upper_image hus1).mpr hu))
      (C.upperPlane.smul_mem _ ((C.upper_image hws1).mpr hw))

/-- **Boundary positions of a positive breaking from its preglue clauses** (the proof of
`exists_positive_boundaryCompacts` with the clauses given). -/
theorem positive_boundaryCompacts_of_at {output : C(ChordInterval, M)}
    {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output) (u : Strip P y x) {R₀ : ℝ}
    (hR₀ : PositiveBreakingPreglueAt C w u R₀) :
    ∃ K₀ K₁ : Set M, IsCompact K₀ ∧ K₀ ⊆ L₀ ∧ IsCompact K₁ ∧ K₁ ⊆ L₁ ∧
      ∀ᶠ R : ℝ in atTop, ∀ c, positiveBreakingPreglue C w u R (c, chordStart) ∈ K₀ ∧
        positiveBreakingPreglue C w u R (c, chordFinish) ∈ K₁ := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨boundaryCompact₀ C u.map w.map ε, boundaryCompact₁ C u.map w.map ε,
    isCompact_boundaryCompact₀ C _ _ hball,
    boundaryCompact₀_subset C (fun c ↦ u.atLower c) (fun c ↦ w.atLower c) hball,
    isCompact_boundaryCompact₁ C _ _ hball,
    boundaryCompact₁_subset C (fun c ↦ u.atUpper c) (fun c ↦ w.atUpper c) hball, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro c
  by_cases hb : stripParameter (R / 2 + 1) ≤ c
  · rw [hA.beyond_compact (c, chordStart) hb, hA.beyond_compact (c, chordFinish) hb,
      compactStripShift_apply, compactStripShift_apply]
    exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), Or.inl (Or.inl ⟨_, rfl⟩)⟩
  by_cases hc : c ≤ stripParameter (R / 2 - 1)
  · rw [hA.central_compact (c, chordStart) hc, hA.central_compact (c, chordFinish) hc]
    exact ⟨Or.inl (Or.inr ⟨_, rfl⟩), Or.inl (Or.inr ⟨_, rfl⟩)⟩
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (p := (c, chordStart)) (lt_of_not_ge hc)
    (lt_of_not_ge hb)
  have hcs : c = stripParameter s := congrArg Prod.fst hp
  subst hcs
  have hwin : |s - R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : ((s, (0 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h1 : ((s, (1 : ℝ)) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  obtain ⟨hws0, hwn0, hus0, hun0⟩ := hW (s, 0) (by simp) (le_of_lt hwin)
  obtain ⟨hws1, hwn1, hus1, hun1⟩ := hW (s, 1) (by simp) (le_of_lt hwin)
  have hsp (t : ℝ) : ((s, t) - (R, 0) : Point) = (s - R, t) := Prod.ext rfl (sub_zero t)
  constructor
  · rw [← stripMap_lower, hA.formula _ h0]
    unfold ChordFlowCoordinates.positiveFormula
    rw [C.flow_zero, C.positiveSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (norm_cutoff_combination_lt hwn0 hun0 _).le⟩,
      rfl⟩
    have hu : C.straight u.map ((s, (0 : ℝ)) - (R, 0)) ∈ L₀ := by
      rw [hsp, C.straight_lower, stripMap_lower]
      exact u.atLower _
    have hw : C.straight w.map (s, (0 : ℝ)) ∈ L₀ := by
      rw [C.straight_lower, stripMap_lower]
      exact w.atLower _
    exact C.lowerPlane.add_mem (C.lowerPlane.smul_mem _ ((C.lower_image hws0).mpr hw))
      (C.lowerPlane.smul_mem _ ((C.lower_image hus0).mpr hu))
  · rw [← stripMap_upper, hA.formula _ h1]
    unfold ChordFlowCoordinates.positiveFormula
    rw [C.positiveSplice_window w.map u.map hwin]
    refine Or.inr ⟨_, ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr
      (norm_cutoff_combination_lt hwn1 hun1 _).le⟩, rfl⟩, rfl⟩
    have hu : C.straight u.map ((s, (1 : ℝ)) - (R, 0)) ∈ C.flow 1 ⁻¹' L₁ := by
      rw [hsp]
      change C.back 1 (stripMap u.map (s - R, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
    have hw : C.straight w.map (s, (1 : ℝ)) ∈ C.flow 1 ⁻¹' L₁ := by
      change C.back 1 (stripMap w.map (s, 1)) ∈ _
      rw [stripMap_upper]
      exact C.back_mem_upper (w.atUpper _)
    exact C.upperPlane.add_mem (C.upperPlane.smul_mem _ ((C.upper_image hws1).mpr hw))
      (C.upperPlane.smul_mem _ ((C.upper_image hus1).mpr hu))

/-- **One compact image of a negative breaking from its preglue clauses** (the proof of
`exists_negative_compactImage` with the clauses given; any tracks). -/
theorem negative_compactImage_of_at {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) {R₀ : ℝ}
    (hR₀ : NegativeBreakingPreglueAt C w u R₀) :
    ∃ Kimg : Set M, IsCompact Kimg ∧
      ∀ᶠ R : ℝ in atTop, ∀ p : Square, negativeBreakingPreglue C w u R p ∈ Kimg := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨range w.map ∪ range u.map ∪ windowImage C (2 * ε),
    ((isCompact_range w.map.continuous).union (isCompact_range u.map.continuous)).union
      (isCompact_windowImage C hball), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro p
  by_cases hc : stripParameter (-(R / 2) + 1) ≤ p.1
  · rw [hA.central_compact p hc]
    exact Or.inl (Or.inl (mem_range_self p))
  by_cases hb : p.1 ≤ stripParameter (-(R / 2) - 1)
  · rw [hA.beyond_compact p hb, compactStripShift_apply]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (lt_of_not_ge hb) (lt_of_not_ge hc)
  have hz : ((s, (p.2 : ℝ)) : Point) ∈ Floer.closedStrip := p.2.property
  have hstrip : negativeBreakingPreglue C w u R p =
      stripMap (negativeBreakingPreglue C w u R) (s, (p.2 : ℝ)) := by
    rw [hp]
    change _ = negativeBreakingPreglue C w u R (stripParameter s, chordParameter (p.2 : ℝ))
    rw [show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  have hwin : |(s, (p.2 : ℝ)).1 + R / 2| < 1 := by
    change |s + R / 2| < 1
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨_, hu₁, _, hw₁⟩ := hW (s, (p.2 : ℝ)) p.2.property (le_of_lt hwin)
  rw [hstrip, hA.formula _ hz]
  unfold ChordFlowCoordinates.negativeFormula
  rw [C.negativeSplice_window w.map u.map hwin]
  refine Or.inr ⟨((p.2 : ℝ), _), ⟨p.2.property, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_cutoff_combination_lt hu₁ hw₁ _).le

/-- **One compact image of a positive breaking from its preglue clauses** (the proof of
`exists_positive_compactImage` with the clauses given; any tracks). -/
theorem positive_compactImage_of_at {output : C(ChordInterval, M)}
    {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) {R₀ : ℝ}
    (hR₀ : PositiveBreakingPreglueAt C w u R₀) :
    ∃ Kimg : Set M, IsCompact Kimg ∧
      ∀ᶠ R : ℝ in atTop, ∀ p : Square, positiveBreakingPreglue C w u R p ∈ Kimg := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  refine ⟨range w.map ∪ range u.map ∪ windowImage C (2 * ε),
    ((isCompact_range w.map.continuous).union (isCompact_range u.map.continuous)).union
      (isCompact_windowImage C hball), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro p
  by_cases hc : p.1 ≤ stripParameter (R / 2 - 1)
  · rw [hA.central_compact p hc]
    exact Or.inl (Or.inl (mem_range_self p))
  by_cases hb : stripParameter (R / 2 + 1) ≤ p.1
  · rw [hA.beyond_compact p hb, compactStripShift_apply]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (lt_of_not_ge hc) (lt_of_not_ge hb)
  have hz : ((s, (p.2 : ℝ)) : Point) ∈ Floer.closedStrip := p.2.property
  have hstrip : positiveBreakingPreglue C w u R p =
      stripMap (positiveBreakingPreglue C w u R) (s, (p.2 : ℝ)) := by
    rw [hp]
    change _ = positiveBreakingPreglue C w u R (stripParameter s, chordParameter (p.2 : ℝ))
    rw [show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  have hwin : |(s, (p.2 : ℝ)).1 - R / 2| < 1 := by
    change |s - R / 2| < 1
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨_, hw₁, _, hu₁⟩ := hW (s, (p.2 : ℝ)) p.2.property (le_of_lt hwin)
  rw [hstrip, hA.formula _ hz]
  unfold ChordFlowCoordinates.positiveFormula
  rw [C.positiveSplice_window w.map u.map hwin]
  refine Or.inr ⟨((p.2 : ℝ), _), ⟨p.2.property, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_cutoff_combination_lt hw₁ hu₁ _).le

end Positions

/-! ## Breakings with fixed branes -/

section Breakings

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb} {K : ContinuationData form} {δ : ℝ}
  {P : StripData form} {L₀ L₁ : Set M}
  (low high : BraneData I M) [low.model.Boundaryless] [high.model.Boundaryless]
  [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]

/-- **Boundary traces of every negative breaking with fixed branes.** Every member `T` of
`NegativeBreakingFrames` (in particular every member of `NegativeCompactFrames`) of a datum with
constant tracks `L₀`, `L₁` and fixed embedded branes `low`, `high` with these supports has boundary
traces: one radius fixed with `T` and a threshold beyond `T.start`. The boundary positions come from
`T.preglue_at`, the forward implication from the field `lower_fibre` / `upper_fibre`. -/
theorem nonempty_negativeBoundaryTraces
    (hlowE : IsSmoothEmbedding low.model I ∞ low.embedding)
    (hhighE : IsSmoothEmbedding high.model I ∞ high.embedding)
    (hl : low.support = L₀) (hh : high.support = L₁)
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F (fun _ ↦ low) (fun _ ↦ high) δ C w u) :
    Nonempty (BreakingBoundaryTraces T.toBreakingFrameFamily) := by
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hev⟩ := negative_boundaryCompacts_of_at C w u T.preglue_at
  exact nonempty_boundaryTraces_of_fixedBranes T.toBreakingFrameFamily low high hlowE hhighE
    (fun _ ↦ rfl) (fun _ ↦ rfl) hK₀ (hl ▸ hK₀L) hK₁ (hh ▸ hK₁L) hev

/-- **Boundary traces of every positive breaking with fixed branes** (as
`nonempty_negativeBoundaryTraces`, for `PositiveBreakingFrames` / `PositiveCompactFrames`). -/
theorem nonempty_positiveBoundaryTraces
    (hlowE : IsSmoothEmbedding low.model I ∞ low.embedding)
    (hhighE : IsSmoothEmbedding high.model I ∞ high.embedding)
    (hl : low.support = L₀) (hh : high.support = L₁)
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F (fun _ ↦ low) (fun _ ↦ high) δ C w u) :
    Nonempty (BreakingBoundaryTraces T.toBreakingFrameFamily) := by
  obtain ⟨K₀, K₁, hK₀, hK₀L, hK₁, hK₁L, hev⟩ := positive_boundaryCompacts_of_at C w u T.preglue_at
  exact nonempty_boundaryTraces_of_fixedBranes T.toBreakingFrameFamily low high hlowE hhighE
    (fun _ ↦ rfl) (fun _ ↦ rfl) hK₀ (hl ▸ hK₀L) hK₁ (hh ▸ hK₁L) hev

end Breakings

end JainFirst.Unconditional.ContinuationBreakingTraces
