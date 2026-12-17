module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Core
public import JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces

/-!
# Boundary traces of an admissible family with fixed branes

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`).

Facts about ONE framed section (`FramedSectionAt`, any member, any neck length), read off its fields:
the fibre maps `v ↦ tube.tube (z, v)` are smooth, injective and have injective derivative on the ball
of the fixed radius (`tube_smooth`, `tube_injective`, `tube_frame_symm`), the fixed readout reads them
(`readout_tube`), their centre is the centre map (`centre_map`), and the trace planes have the
dimension of the brane (`lower_tangent` / `upper_tangent` at the centre, `0 ∈ core`).

`nonempty_boundaryTraces_of_fixedBranes`: for an admissible retained family `T`
(`BreakingFrameFamily`) whose lower and upper branes are fixed embedded branes `low`, `high`, and two
compact sets of brane points containing, for every large neck length, the lower and upper boundary
values of the centre family: `BreakingBoundaryTraces T`. The radius is the minimum of the two radii of
`exists_uniform_traceRadius` for the fixed readout over the fixed feature set (independent of the
neck length); the threshold is the maximum of `T.start` and the eventual threshold of the boundary
positions. The forward implication is the field `lower_fibre` / `upper_fibre`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]

/-- `chordParameter 0` is the lower edge. -/
theorem chordParameter_zero_eq : chordParameter (0 : ℝ) = chordStart :=
  projIcc_of_mem zero_le_one chordStart.property

/-- `chordParameter 1` is the upper edge. -/
theorem chordParameter_one_eq : chordParameter (1 : ℝ) = chordFinish :=
  projIcc_of_mem zero_le_one chordFinish.property

/-! ## One framed section -/

section Section

variable {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb} {A : FixedCoefficients incl F}
  {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M} {input output : C(ChordInterval, M)}
  {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- The fibre map of the tube at a point of the closed strip is smooth on the ball of the fixed
radius. -/
theorem fibre_contMDiffOn {z : Point} (hz : z ∈ Floer.closedStrip) :
    ContMDiffOn 𝓘(ℝ, X) I ∞ (fun v ↦ W.tube.tube (z, v)) (ball 0 A.radius) := by
  rw [← W.tube_radius]
  exact W.tube.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    (fun v hv ↦ ⟨hz, hv⟩)

/-- The fibre map of the tube is injective on the ball of the fixed radius. -/
theorem fibre_injOn (z : Point) : InjOn (fun v ↦ W.tube.tube (z, v)) (ball 0 A.radius) := by
  rw [← W.tube_radius]
  exact W.tube.tube_injective z

/-- The fibre map of the tube has injective derivative on the ball of the fixed radius (its
derivative is the inverse of the tube frame). -/
theorem fibre_mfderiv_injective (z : Point) {q : X} (hq : q ∈ ball (0 : X) A.radius) :
    Injective (mfderiv 𝓘(ℝ, X) I (fun v ↦ W.tube.tube (z, v)) q) := by
  rw [← W.tube_radius] at hq
  intro a b hab
  apply (W.tube.tube_frame z q hq).symm.injective
  rw [W.tube.tube_frame_symm z q hq a, W.tube.tube_frame_symm z q hq b]
  exact hab

/-- The fixed readout reads the fibre map of the tube (`readout_tube`). -/
theorem fibre_readout {z : Point} (hz : z ∈ Floer.closedStrip) {q : X}
    (hq : q ∈ ball (0 : X) A.radius) :
    incl (W.tube.tube (z, q)) = A.readout (stripMap W.features z, q) :=
  (W.readout_tube z hz q hq).symm

/-- The centre of the fibre map is the value of the centre map. -/
theorem tube_zero (z : Point) :
    W.tube.tube (z, 0) = centre (stripParameter z.1, chordParameter z.2) := by
  calc W.tube.tube (z, 0)
      = W.tube.compactTube ((stripParameter z.1, chordParameter z.2), 0) :=
        (W.tube.compactTube_pullback z 0).symm
    _ = W.tube.map 0 (stripParameter z.1, chordParameter z.2) := (W.tube.map_zero _).symm
    _ = centre (stripParameter z.1, chordParameter z.2) := DFunLike.congr_fun W.centre_map _

/-- The centre value at a lower boundary point. -/
theorem tube_zero_lower (s : ℝ) : W.tube.tube ((s, 0), 0) = centre (stripParameter s, chordStart) := by
  rw [(tube_zero W), chordParameter_zero_eq]

/-- The centre value at an upper boundary point. -/
theorem tube_zero_upper (s : ℝ) :
    W.tube.tube ((s, 1), 0) = centre (stripParameter s, chordFinish) := by
  rw [(tube_zero W), chordParameter_one_eq]

/-- The centre of the actual map of the zero state at a strip point is the centre of the fibre. -/
theorem stripMap_map_zero (z : Point) : stripMap (W.tube.map 0) z = W.tube.tube (z, 0) := by
  change W.tube.map 0 (stripParameter z.1, chordParameter z.2) = _
  rw [W.tube.map_zero]
  exact W.tube.compactTube_pullback z 0

/-- **The lower trace planes have the dimension of the lower brane** at that source position (from
`lower_tangent` at the centre), for a brane presentation with injective embedding and injective
differential. -/
theorem finrank_planes_false (B : BraneData I M) (hinj : Injective B.embedding)
    (hD : ∀ y, Injective (mfderiv B.model I B.embedding y)) (s : ℝ)
    (hlow : lowerBrane (stripParameter s) = B) :
    finrank ℝ (W.planes false s) = finrank ℝ B.modelSpace := by
  have _ : FiniteDimensional ℝ B.modelSpace := B.finiteDimension
  set p := stripMap (W.tube.map 0) (s, 0) with hpdef
  have hp : p ∈ B.support := by
    have h := W.lower_fibre s 0 (W.planes false s).zero_mem (mem_ball_self A.radius_pos)
    rw [← W.lower_support, hlow, ← (stripMap_map_zero W)] at h
    exact h
  obtain ⟨y₀, hy₀⟩ := hp
  let e := W.tube.frame 0 (s, 0)
  let T' : Submodule ℝ (TangentSpace I p) :=
    (B.tangent y₀).map (tangentSpaceCast I (B.embedding y₀) p).toLinearEquiv.toLinearMap
  have hPl : W.planes false s = T'.map e.toLinearEquiv.toLinearMap := by
    ext a
    constructor
    · intro ha
      have hes : e (e.symm a) ∈ W.planes false s := by rw [e.apply_symm_apply]; exact ha
      have h := (W.lower_tangent 0 W.tube.zero_mem_core s (e.symm a)).1 hes
      rw [hlow] at h
      obtain ⟨y, hy, hv⟩ := h
      obtain rfl : y = y₀ := hinj (hy.trans hy₀.symm)
      exact ⟨e.symm a, hv, e.apply_symm_apply a⟩
    · rintro ⟨w, hw, rfl⟩
      have h := (W.lower_tangent 0 W.tube.zero_mem_core s w).2 (by rw [hlow]; exact ⟨y₀, hy₀, hw⟩)
      exact h
  rw [hPl, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  exact LinearMap.finrank_range_of_inj (hD y₀)

/-- **The upper trace planes have the dimension of the upper brane** at that source position. -/
theorem finrank_planes_true (B : BraneData I M) (hinj : Injective B.embedding)
    (hD : ∀ y, Injective (mfderiv B.model I B.embedding y)) (s : ℝ)
    (hhigh : upperBrane (stripParameter s) = B) :
    finrank ℝ (W.planes true s) = finrank ℝ B.modelSpace := by
  have _ : FiniteDimensional ℝ B.modelSpace := B.finiteDimension
  set p := stripMap (W.tube.map 0) (s, 1) with hpdef
  have hp : p ∈ B.support := by
    have h := W.upper_fibre s 0 (W.planes true s).zero_mem (mem_ball_self A.radius_pos)
    rw [← W.upper_support, hhigh, ← (stripMap_map_zero W)] at h
    exact h
  obtain ⟨y₀, hy₀⟩ := hp
  let e := W.tube.frame 0 (s, 1)
  let T' : Submodule ℝ (TangentSpace I p) :=
    (B.tangent y₀).map (tangentSpaceCast I (B.embedding y₀) p).toLinearEquiv.toLinearMap
  have hPl : W.planes true s = T'.map e.toLinearEquiv.toLinearMap := by
    ext a
    constructor
    · intro ha
      have hes : e (e.symm a) ∈ W.planes true s := by rw [e.apply_symm_apply]; exact ha
      have h := (W.upper_tangent 0 W.tube.zero_mem_core s (e.symm a)).1 hes
      rw [hhigh] at h
      obtain ⟨y, hy, hv⟩ := h
      obtain rfl : y = y₀ := hinj (hy.trans hy₀.symm)
      exact ⟨e.symm a, hv, e.apply_symm_apply a⟩
    · rintro ⟨w, hw, rfl⟩
      have h := (W.upper_tangent 0 W.tube.zero_mem_core s w).2
        (by rw [hhigh]; exact ⟨y₀, hy₀, hw⟩)
      exact h
  rw [hPl, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  exact LinearMap.finrank_range_of_inj (hD y₀)

end Section

/-! ## A family with fixed branes -/

/-- **Boundary traces of an admissible family with fixed branes.** For an admissible retained family
`T` whose lower and upper branes are the fixed embedded branes `low`, `high`, and two compact sets of
brane points that eventually contain the lower and upper boundary values of every centre: the
boundary traces `BreakingBoundaryTraces T`, with a radius depending only on the fixed data of `T`
(readout, feature set, tube radius), the branes and the two compact sets. -/
theorem nonempty_boundaryTraces_of_fixedBranes
    {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb} {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (low high : BraneData I M) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hlowE : IsSmoothEmbedding low.model I ∞ low.embedding)
    (hhighE : IsSmoothEmbedding high.model I ∞ high.embedding)
    (hlow : ∀ t, lowerBrane t = low) (hhigh : ∀ t, upperBrane t = high)
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₀L : K₀ ⊆ low.support)
    (hK₁ : IsCompact K₁) (hK₁L : K₁ ⊆ high.support)
    (hpos : ∀ᶠ R : ℝ in atTop, ∀ c : ChordInterval,
      preglue R (c, chordStart) ∈ K₀ ∧ preglue R (c, chordFinish) ∈ K₁) :
    Nonempty (BreakingBoundaryTraces T) := by
  have _ : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  let A := T.coefficients
  obtain ⟨r₀, hr₀, hr₀le, H₀⟩ := exists_uniform_traceRadius incl incl.isSmoothEmbedding.isEmbedding
    low hlowE A.readout A.readout_smooth A.featureSet_compact A.readout_injective hK₀ hK₀L
    A.radius_pos
  obtain ⟨r₁, hr₁, hr₁le, H₁⟩ := exists_uniform_traceRadius incl incl.isSmoothEmbedding.isEmbedding
    high hhighE A.readout A.readout_smooth A.featureSet_compact A.readout_injective hK₁ hK₁L
    A.radius_pos
  obtain ⟨S, hS⟩ := eventually_atTop.1 hpos
  refine ⟨{ radius := min r₀ r₁
            radius_pos := lt_min hr₀ hr₁
            radius_le := (min_le_left _ _).trans hr₀le
            start := max T.start S
            start_le := le_max_left _ _
            lower_iff := fun R hR s v hv ↦ ?_
            upper_iff := fun R hR s v hv ↦ ?_ }⟩
  · let W := T.frames R ((le_max_left _ _).trans hR)
    have hz : ((s, 0) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have hsup : lower (stripParameter s) = low.support := by
      rw [← W.lower_support, hlow]
    change W.tube.tube ((s, 0), v) ∈ lower (stripParameter s) ↔ v ∈ W.planes false s
    rw [hsup]
    have hvA : v ∈ ball (0 : X) A.radius :=
      ball_subset_ball ((min_le_left _ _).trans hr₀le) hv
    constructor
    · intro hmem
      refine H₀ (fun v ↦ W.tube.tube ((s, 0), v)) (stripMap W.features (s, 0)) (W.planes false s)
        (W.features_mem _) ((fibre_contMDiffOn W) hz) ((fibre_injOn W) _)
        (fun q hq ↦ (fibre_mfderiv_injective W) _ hq) (fun q hq ↦ (fibre_readout W) hz hq) ?_
        ((finrank_planes_false W) low hlowE.isEmbedding.injective
          (fun y ↦ hlowE.isImmersion.mfderiv_injective (by simp) y) s (hlow _)) ?_ v
        (ball_subset_ball (min_le_left _ _) hv) hmem
      · rw [(tube_zero_lower W)]
        exact (hS R ((le_max_right _ _).trans hR) (stripParameter s)).1
      · intro q hq
        rw [← hsup]
        exact W.lower_fibre s q hq.1 hq.2
    · intro hvQ
      rw [← hsup]
      exact W.lower_fibre s v hvQ hvA
  · let W := T.frames R ((le_max_left _ _).trans hR)
    have hz : ((s, 1) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have hsup : upper (stripParameter s) = high.support := by
      rw [← W.upper_support, hhigh]
    change W.tube.tube ((s, 1), v) ∈ upper (stripParameter s) ↔ v ∈ W.planes true s
    rw [hsup]
    have hvA : v ∈ ball (0 : X) A.radius :=
      ball_subset_ball ((min_le_right _ _).trans hr₁le) hv
    constructor
    · intro hmem
      refine H₁ (fun v ↦ W.tube.tube ((s, 1), v)) (stripMap W.features (s, 1)) (W.planes true s)
        (W.features_mem _) ((fibre_contMDiffOn W) hz) ((fibre_injOn W) _)
        (fun q hq ↦ (fibre_mfderiv_injective W) _ hq) (fun q hq ↦ (fibre_readout W) hz hq) ?_
        ((finrank_planes_true W) high hhighE.isEmbedding.injective
          (fun y ↦ hhighE.isImmersion.mfderiv_injective (by simp) y) s (hhigh _)) ?_ v
        (ball_subset_ball (min_le_right _ _) hv)
        hmem
      · rw [(tube_zero_upper W)]
        exact (hS R ((le_max_right _ _).trans hR) (stripParameter s)).2
      · intro q hq
        rw [← hsup]
        exact W.upper_fibre s q hq.1 hq.2
    · intro hvQ
      rw [← hsup]
      exact W.upper_fibre s v hvQ hvA

end JainFirst.Unconditional.ContinuationBreakingTraces
