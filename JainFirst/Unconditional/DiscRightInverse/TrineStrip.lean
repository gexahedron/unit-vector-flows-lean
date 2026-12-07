module

public import JainFirst.Unconditional.DiscRightInverse.NodeEvaluationGeneral
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-!
# The strip side of the nodal inverse for the local trine datum `S`

Lane `disc_right_inverse`, part (S6).

For the local trine datum `S = F.data aL` the published regularity of stationary strips is the
stationary clause of the pair acceptance
`hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate (trineArcBrane false)
(trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap` (a field of `OriginalLocalPacket`,
Pairwise/NativeBaseStageOriginalPacket.lean:26; clause NativeInterface/V2/Strips.lean:182-188): for
every stationary strip SOME realized chart with a centre in its core over the strip, vanishing
section, and full derivative Fredholm, onto, of index zero. It is an existential; it is chosen ONCE
here (`trineStationaryChart hAcc x`, a `StationaryRegularChart`) and everything below refers to that
one choice.

No retained concrete stationary chart with surjective derivative exists in the published trine
lanes: the certified realizations `TrineSpatialSectionHasIndex u T δ n`
(Pairwise/TrineSpatialSectionHeightFredholm.lean:68) are spatial-tube charts with a Fredholm
derivative of index `n` (`n = 0` at stationary strips by
`LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero`), but carry no surjectivity; so
they do not give the invertible derivative, and the acceptance chart is used.

* `trineStationaryChart hAcc x`: the chosen chart of `chordStationaryStrip (F.data aL) x`;
  `trineStationary_isInvertible`, `trineStripInverse`, `trineStripInverse_spec`.
* `lowerTrineNodeEvaluation`, `upperTrineNodeEvaluation`: node evaluations at its centre into
  `(trineArcBrane false).modelSpace` / `(trineArcBrane true).modelSpace`, with `_spec`, `_smooth`,
  `_unique`, `_variation`; base points `existsUnique_lowerTrineBasePoint` / `_upper`.
* `nonempty_trineStationaryChart_of_packet`: the same from the original local packet.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
  JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance trineStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre₃" =>
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters} {δ : ℝ}
  {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
  (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
  (x : HamiltonianChord (F.data aL) globalTrine globalEquators)

/-- **(S6) The chosen regular chart of the stationary strip at the chord `x` of `S`**: one choice
of the witnesses of the stationary clause of the pair acceptance. -/
def trineStationaryChart :
    StationaryRegularChart (F.data aL) x x (trineArcBrane false) (trineArcBrane true) δ
      (chordStationaryStrip (F.data aL) x) :=
  Classical.choice (nonempty_stationaryRegularChart_of_acceptance hAcc _
    (chordStationaryStrip_not_nonstationary' x))

local notation "Rx" => trineStationaryChart hAcc x

/-- The original local packet gives a regular chart of every stationary strip of `S`. -/
theorem nonempty_trineStationaryChart_of_packet {hε : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) :
    Nonempty (StationaryRegularChart (F.data aL) x x (trineArcBrane false) (trineArcBrane true) δ
      (chordStationaryStrip (F.data aL) x)) := by
  obtain ⟨gap', hAcc', -⟩ := hPacket
  exact ⟨trineStationaryChart hAcc' x⟩

/-- **(S6)** The full derivative of the chosen chart at its centre is invertible. -/
theorem trineStationary_isInvertible :
    (fderiv ℝ (Rx).chart.sectionMap (Rx).centre).IsInvertible :=
  (Rx).isInvertible

/-- **(S6) The strip inverse for `S`**: the inverse of the full derivative of the chosen chart at
its centre. -/
def trineStripInverse : StripLp (E := Fibre₃) 4 →L[ℝ] StripW1p δ (Rx).chart.planes 4 :=
  (Rx).inverse

/-- **(S6)** The strip inverse for `S` is a two-sided inverse. -/
theorem trineStripInverse_spec :
    (fderiv ℝ (Rx).chart.sectionMap (Rx).centre).comp (trineStripInverse hAcc x) =
        ContinuousLinearMap.id ℝ _ ∧
      (trineStripInverse hAcc x).comp (fderiv ℝ (Rx).chart.sectionMap (Rx).centre) =
        ContinuousLinearMap.id ℝ _ :=
  (Rx).inverse_spec

include hAcc in
/-- The trine brane is valid (from the acceptance). -/
theorem trineArcBrane_valid_of_acceptance (side : Bool) :
    (trineArcBrane side).Valid ambientForm_nondegenerate := by
  cases side
  · exact hAcc.2.2.1
  · exact hAcc.2.2.2.1

include hAcc in
/-- The base point of the trine brane over the start of the chord exists and is unique. -/
theorem existsUnique_lowerTrineBasePoint :
    ∃! y : (trineArcBrane false).carrier, (trineArcBrane false).embedding y = x.val chordStart := by
  refine existsUnique_basePoint (trineArcBrane_valid_of_acceptance hAcc false) ?_
  rw [hAcc.2.2.2.2.1]
  exact x.property.1

include hAcc in
/-- The base point of the equator brane over the end of the chord exists and is unique. -/
theorem existsUnique_upperTrineBasePoint :
    ∃! y : (trineArcBrane true).carrier, (trineArcBrane true).embedding y = x.val chordFinish := by
  refine existsUnique_basePoint (trineArcBrane_valid_of_acceptance hAcc true) ?_
  rw [hAcc.2.2.2.2.2.1]
  exact x.property.2.1

/-- **(S6) The lower node evaluation for `S`**, of the chosen chart at its centre, at `(s₀, 0)`,
into the model space of the lower trine brane read in its chart at `y`. -/
abbrev lowerTrineNodeEvaluation (s₀ : ℝ) (y : (trineArcBrane false).carrier) :
    StripW1p δ (Rx).chart.planes 4 →L[ℝ] (trineArcBrane false).modelSpace :=
  (Rx).lowerNodeEvaluation s₀ y

/-- **(S6) The upper node evaluation for `S`**, into the model space of the equator brane. -/
abbrev upperTrineNodeEvaluation (s₀ : ℝ) (y : (trineArcBrane true).carrier) :
    StripW1p δ (Rx).chart.planes 4 →L[ℝ] (trineArcBrane true).modelSpace :=
  (Rx).upperNodeEvaluation s₀ y

/-- **(S6) Defining property, lower side, every element.** -/
theorem lowerTrineNodeEvaluation_spec (s₀ : ℝ) {y : (trineArcBrane false).carrier}
    (hy : (trineArcBrane false).embedding y = x.val chordStart)
    (v : StripW1p δ (Rx).chart.planes 4) :
    tangentSpaceCast I₃ ((trineArcBrane false).embedding y)
        (stripMap ((Rx).chart.map (Rx).centre) (s₀, 0))
        (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding y
          (lowerTrineNodeEvaluation hAcc x s₀ y v)) =
      ((Rx).chart.frame (Rx).centre (s₀, 0)).symm
        (stripPointValue δ (Rx).chart.planes (s₀, 0) (lowerPoint_mem s₀) v) :=
  lowerChartNodeEvaluation_spec (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc false) s₀
    (hy.trans ((Rx).stationary_endpoint_lower s₀).symm) v

/-- **(S6) Defining property, upper side, every element.** -/
theorem upperTrineNodeEvaluation_spec (s₀ : ℝ) {y : (trineArcBrane true).carrier}
    (hy : (trineArcBrane true).embedding y = x.val chordFinish)
    (v : StripW1p δ (Rx).chart.planes 4) :
    tangentSpaceCast I₃ ((trineArcBrane true).embedding y)
        (stripMap ((Rx).chart.map (Rx).centre) (s₀, 1))
        (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding y
          (upperTrineNodeEvaluation hAcc x s₀ y v)) =
      ((Rx).chart.frame (Rx).centre (s₀, 1)).symm
        (stripPointValue δ (Rx).chart.planes (s₀, 1) (upperPoint_mem s₀) v) :=
  upperChartNodeEvaluation_spec (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc true) s₀
    (hy.trans ((Rx).stationary_endpoint_upper s₀).symm) v

/-- **(S6) Smooth variations, lower side.** -/
theorem lowerTrineNodeEvaluation_smooth (s₀ : ℝ) {y : (trineArcBrane false).carrier}
    (hy : (trineArcBrane false).embedding y = x.val chordStart) (ξ : ℝ × ℝ → Fibre₃)
    (v : StripW1p δ (Rx).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast I₃ ((trineArcBrane false).embedding y)
        (stripMap ((Rx).chart.map (Rx).centre) (s₀, 0))
        (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding y
          (lowerTrineNodeEvaluation hAcc x s₀ y v)) =
      ((Rx).chart.frame (Rx).centre (s₀, 0)).symm (ξ (s₀, 0)) :=
  lowerChartNodeEvaluation_smooth (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc false) s₀
    (hy.trans ((Rx).stationary_endpoint_lower s₀).symm) ξ v hξ hjet

/-- **(S6) Smooth variations, upper side.** -/
theorem upperTrineNodeEvaluation_smooth (s₀ : ℝ) {y : (trineArcBrane true).carrier}
    (hy : (trineArcBrane true).embedding y = x.val chordFinish) (ξ : ℝ × ℝ → Fibre₃)
    (v : StripW1p δ (Rx).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast I₃ ((trineArcBrane true).embedding y)
        (stripMap ((Rx).chart.map (Rx).centre) (s₀, 1))
        (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding y
          (upperTrineNodeEvaluation hAcc x s₀ y v)) =
      ((Rx).chart.frame (Rx).centre (s₀, 1)).symm (ξ (s₀, 1)) :=
  upperChartNodeEvaluation_smooth (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc true) s₀
    (hy.trans ((Rx).stationary_endpoint_upper s₀).symm) ξ v hξ hjet

/-- **(S6) Uniqueness, lower side.** -/
theorem lowerTrineNodeEvaluation_unique (s₀ : ℝ) {y : (trineArcBrane false).carrier}
    (hy : (trineArcBrane false).embedding y = x.val chordStart)
    (L : StripW1p δ (Rx).chart.planes 4 →L[ℝ] (trineArcBrane false).modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → Fibre₃) (v : StripW1p δ (Rx).chart.planes 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → HasCompactSupport ξ →
      (∀ s, ξ (s, 0) ∈ (Rx).chart.planes false s ∧ ξ (s, 1) ∈ (Rx).chart.planes true s) →
      (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
        stripJet δ ξ →
      tangentSpaceCast I₃ ((trineArcBrane false).embedding y)
          (stripMap ((Rx).chart.map (Rx).centre) (s₀, 0))
          (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding y (L v)) =
        ((Rx).chart.frame (Rx).centre (s₀, 0)).symm (ξ (s₀, 0))) :
    L = lowerTrineNodeEvaluation hAcc x s₀ y :=
  lowerChartNodeEvaluation_unique (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc false) s₀
    (hy.trans ((Rx).stationary_endpoint_lower s₀).symm) L hL

/-- **(S6) Uniqueness, upper side.** -/
theorem upperTrineNodeEvaluation_unique (s₀ : ℝ) {y : (trineArcBrane true).carrier}
    (hy : (trineArcBrane true).embedding y = x.val chordFinish)
    (L : StripW1p δ (Rx).chart.planes 4 →L[ℝ] (trineArcBrane true).modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → Fibre₃) (v : StripW1p δ (Rx).chart.planes 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → HasCompactSupport ξ →
      (∀ s, ξ (s, 0) ∈ (Rx).chart.planes false s ∧ ξ (s, 1) ∈ (Rx).chart.planes true s) →
      (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
        stripJet δ ξ →
      tangentSpaceCast I₃ ((trineArcBrane true).embedding y)
          (stripMap ((Rx).chart.map (Rx).centre) (s₀, 1))
          (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding y (L v)) =
        ((Rx).chart.frame (Rx).centre (s₀, 1)).symm (ξ (s₀, 1))) :
    L = upperTrineNodeEvaluation hAcc x s₀ y :=
  upperChartNodeEvaluation_unique (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc true) s₀
    (hy.trans ((Rx).stationary_endpoint_upper s₀).symm) L hL

/-- **(S6) The physical meaning, lower side.** -/
theorem lowerTrineNodeEvaluation_variation (s₀ : ℝ) {y : (trineArcBrane false).carrier}
    (hy : (trineArcBrane false).embedding y = x.val chordStart) (ξ : ℝ × ℝ → Fibre₃)
    (v : StripW1p δ (Rx).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) I₃ (fun t : ℝ ↦ stripMap ((Rx).chart.map ((Rx).centre + t • v)) (s₀, 0)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast I₃ ((trineArcBrane false).embedding y)
          (stripMap ((Rx).chart.map (Rx).centre) (s₀, 0))
          (mfderiv (trineArcBrane false).model I₃ (trineArcBrane false).embedding y
            (lowerTrineNodeEvaluation hAcc x s₀ y v)))) :=
  lowerChartNodeEvaluation_variation (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc false) s₀
    (hy.trans ((Rx).stationary_endpoint_lower s₀).symm) ξ v hξ hjet

/-- **(S6) The physical meaning, upper side.** -/
theorem upperTrineNodeEvaluation_variation (s₀ : ℝ) {y : (trineArcBrane true).carrier}
    (hy : (trineArcBrane true).embedding y = x.val chordFinish) (ξ : ℝ × ℝ → Fibre₃)
    (v : StripW1p δ (Rx).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (v.val : ℝ × ℝ → Fibre₃ × Fibre₃ × Fibre₃) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) I₃ (fun t : ℝ ↦ stripMap ((Rx).chart.map ((Rx).centre + t • v)) (s₀, 1)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast I₃ ((trineArcBrane true).embedding y)
          (stripMap ((Rx).chart.map (Rx).centre) (s₀, 1))
          (mfderiv (trineArcBrane true).model I₃ (trineArcBrane true).embedding y
            (upperTrineNodeEvaluation hAcc x s₀ y v)))) :=
  upperChartNodeEvaluation_variation (Rx).realized (Rx).centre_mem
    (trineArcBrane_valid_of_acceptance hAcc true) s₀
    (hy.trans ((Rx).stationary_endpoint_upper s₀).symm) ξ v hξ hjet

end JainFirst.Unconditional.DiscRightInverse
