module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Interfaces
public import JainFirst.Unconditional.StageGluing.Correction.ErrorTransfer
public import JainFirst.Unconditional.StageGluing.Frames.Main
import JainFirst.Native.StripAnalysis.StripGaugeCompactification
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation

/-!
# The error bound holds for every restored preglue of the base stage (C1)

Base-stage analogue of `Correction.restoredErrorForEvery` (`Correction/ErrorTransfer.lean`), which is
restricted to the stages `s ≠ ∅` because its map uniqueness uses the height certificate
`physicalPreglue_of_originalConstruction`. At the literal base stage `∅` the construction certificate
of a restored preglue is the base one (`OriginalConstruction.base`), whose map is the literal
vertex-product assembly `basePreglueFormula` in the charts fixed by the middle chord
(`BasePregluePacket.map_formula`) on the closed strip and the original exterior chords on the two ends
(`FullPhysicalPreglue`). Hence:

* `exists_basePregluePacket_of_originalConstruction`: the certificate at `∅` is a base packet with the
  same map.
* `basePregluePacket_map_eq`: two base packets of one pair and neck length have the same map.
* `baseRestoredPreglue_map_eq`: two restored preglues of one base pair and neck length (any weights,
  axes, transports, tubes, backgrounds) have the same map.
* `baseRestoredPreglue_centre_norm_eq`: they have the same centre norm
  (`Correction.restoredPreglue_centre_norm_eq_of_map_eq`, generic in the stage).
* `baseErrorForEvery`: the exponential error bound of `exists_allStage_restoredPreglue_error` at
  `s = ∅` holds for **every** restored preglue of the pair and neck length; the statement is
  `RightInverse.RestoredErrorForEvery` with the literal stage `∅` in place of `s ≠ ∅`.
* `errorForEvery_of_eq_empty`: the same with a stage variable `s` and `hs : s = ∅`.
* `baseRetainedFrames_error`: the special case of the retained uniformly framed family
  (copy at `∅` of `Correction.retainedFrames_error`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance bc1ErrorTransferFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At the literal base stage `∅` the construction certificate of a preglue map is the base one: the
map is the assembled map of a base preglue packet of the same pair and neck length. -/
theorem exists_basePregluePacket_of_originalConstruction {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL}
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P ∅ input middle output u v R m) :
    ∃ Q : BasePregluePacket G φ P u v R, Q.map = m := by
  cases h with
  | base Q => exact ⟨Q, rfl⟩
  | height hs _ => exact absurd rfl hs

/-- **The base preglue map is unique.** Two base preglue packets of the same pair and neck length have
the same map: on the interior parameters both are the literal formula `basePreglueFormula` in the
vertex charts fixed by the middle chord, on the two ends both are the exterior chords. -/
theorem basePregluePacket_map_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL}
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    (Q Q' : BasePregluePacket G φ P u v R) : Q.map = Q'.map := by
  refine ContinuousMap.ext fun q ↦ ?_
  obtain ⟨p, t⟩ := q
  revert t
  refine JainFirst.Native.StripAnalysis.chordInterval_forall_of_ends_and_stripParameter
    (fun p ↦ ∀ t, Q.map (p, t) = Q'.map (p, t)) ?_ ?_ ?_ p
  · intro t
    rw [Q.physical.2.1 t, Q'.physical.2.1 t]
  · intro t
    rw [Q.physical.2.2.1 t, Q'.physical.2.2.1 t]
  · intro x t
    have hz : ((x, (t : ℝ)) : ℝ × ℝ) ∈ Floer.closedStrip := t.2
    have hmm : stripMap Q.map (x, (t : ℝ)) = stripMap Q'.map (x, (t : ℝ)) :=
      (BasePregluePacket.map_formula G φ P Q hz).trans
        (BasePregluePacket.map_formula G φ P Q' hz).symm
    have ht : chordParameter (t : ℝ) = t := Set.projIcc_val zero_le_one t
    change Q.map (stripParameter x, chordParameter (t : ℝ)) =
      Q'.map (stripParameter x, chordParameter (t : ℝ)) at hmm
    rwa [ht] at hmm

/-- **Two restored preglues of the same base pair and neck length have the same map**, whatever their
weights, axes, transports, tubes and backgrounds. -/
theorem baseRestoredPreglue_map_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL}
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R δ δ' : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (B' : RestoredPreglue G φ P u v R δ') :
    B.map = B'.map := by
  obtain ⟨Q, hQ⟩ := exists_basePregluePacket_of_originalConstruction B.construction
  obtain ⟨Q', hQ'⟩ := exists_basePregluePacket_of_originalConstruction B'.construction
  rw [← hQ, ← hQ']
  exact basePregluePacket_map_eq Q Q'

/-- **The centre norm is the same for every restored preglue** of a base pair and neck length. -/
theorem baseRestoredPreglue_centre_norm_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL}
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R δ : ℝ}
    (B B' : RestoredPreglue G φ P u v R δ) :
    ‖B.nativeChart.sectionMap 0‖ = ‖B'.nativeChart.sectionMap 0‖ :=
  Correction.restoredPreglue_centre_norm_eq_of_map_eq B B' (baseRestoredPreglue_map_eq B B')

/-- **`BaseErrorForEvery`** (frozen in `BaseCorrection/Interfaces.lean`): the statement
`RightInverse.RestoredErrorForEvery` at the literal base stage `∅` (in place of `s ≠ ∅`). The
exponential error bound of `preglue-error--proper-stage` (`exists_allStage_restoredPreglue_error` at
`s = ∅`) holds for every restored preglue of the base pair and neck length; the rate `κ` is chosen
before the pair, the constant `K` before the neck length. -/
theorem baseErrorForEvery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BaseErrorForEvery G φ := by
  intro a εL F aL P δ hw input middle output
  obtain ⟨κ, hκ, hErr⟩ := exists_allStage_restoredPreglue_error G φ P hw ∅ input middle output
  refine ⟨κ, hκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEv⟩ := hErr u v
  refine ⟨K, hK, ?_⟩
  filter_upwards [hEv] with R hR B
  obtain ⟨B₀, hB₀, -⟩ := hR
  rw [baseRestoredPreglue_centre_norm_eq B B₀]
  exact hB₀

/-- The base statement with a stage variable `s` and `hs : s = ∅`: the exact shape of
`RightInverse.RestoredErrorForEvery` with `s = ∅` in place of `s ≠ ∅`. -/
theorem errorForEvery_of_eq_empty {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ},
      StageWeight G φ P δ → ∀ (s : Finset E), s = ∅ →
      ∀ (input middle output : mixedStageChord G (P.data s) s),
        ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
          ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
            ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) := by
  intro a εL F aL P δ hw s hs
  subst hs
  exact baseErrorForEvery G φ P hw

/-- **The error bound on the retained family at the base stage** (copy at `∅` of
`Correction.retainedFrames_error`): the rate `κ` is chosen before the pair, the constant `K` before the
neck length, and the bound holds for the retained restored preglue at every large neck length. -/
theorem baseRetainedFrames_error {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        ‖((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap 0‖ ≤
          K * Real.exp (-(κ * R)) := by
  obtain ⟨κ, hκ, hErr⟩ := baseErrorForEvery G φ P hw input middle output
  refine ⟨κ, hκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEv⟩ := hErr u v
  exact ⟨K, hK, hEv.mono fun R hR hRs ↦ hR _⟩

end JainFirst.Unconditional.StageGluing.BaseCorrection
