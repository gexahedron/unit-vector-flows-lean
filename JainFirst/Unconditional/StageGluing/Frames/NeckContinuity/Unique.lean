module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
public import JainFirst.Unconditional.StageGluing.Correction.ErrorTransfer
import JainFirst.Native.StripAnalysis.StripGaugeCompactification
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation

/-!
# Package N1: the literal preglue is unique at every neck

`originalConstructionUnique : OriginalConstructionUnique G φ` (frozen in `Packages.lean`): two
certificates of the original construction of the same broken pair at the same neck length have the
same map of the compactified square.

* Height stages `s ≠ ∅`: the certificate is a `PhysicalPreglue` in the chart `selectedChart` fixed by
  the middle chord (`Correction.physicalPreglue_of_originalConstruction`), and such a preglue is unique
  (`Correction.physicalPreglue_map_unique`: first clause `EqOn (stripMap m) chordFlowChartPreglue` on the
  closed strip, exterior chords on the two ends).
* Base stage `∅`: the certificate is a base packet (`exists_basePregluePacket_of_originalConstruction'`)
  and two packets have the same map (`basePregluePacket_map_eq'`: `BasePregluePacket.map_formula` on
  the closed strip, `FullPhysicalPreglue` on the ends). These two lemmas are the base lemmas of
  `BaseCorrection/ErrorTransfer.lean` (`exists_basePregluePacket_of_originalConstruction`,
  `basePregluePacket_map_eq`), re-proved here because that module imports `Frames.Main`, which no
  `NeckContinuity` module may import.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- At the literal base stage `∅` the construction certificate is a base packet with the same map
(the base lemma of `BaseCorrection/ErrorTransfer.lean`). -/
theorem exists_basePregluePacket_of_originalConstruction' {V E : Type} [Fintype V] [Fintype E]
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

/-- Two base preglue packets of one pair and neck length have the same map: on the interior
parameters both are `basePreglueFormula` (`BasePregluePacket.map_formula`), on the two ends both are
the exterior chords (the base lemma of `BaseCorrection/ErrorTransfer.lean`). -/
theorem basePregluePacket_map_eq' {V E : Type} [Fintype V] [Fintype E]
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

/-- **N1 (one pair).** Two certificates of the original construction of the same broken pair at the
same neck length have the same map, at every stage. -/
theorem originalConstruction_map_unique {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m m' : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P s input middle output u v R m)
    (h' : OriginalConstruction G φ P s input middle output u v R m') : m = m' := by
  by_cases hs : s = ∅
  · subst hs
    obtain ⟨Q, rfl⟩ := exists_basePregluePacket_of_originalConstruction' h
    obtain ⟨Q', rfl⟩ := exists_basePregluePacket_of_originalConstruction' h'
    exact basePregluePacket_map_eq' Q Q'
  · exact Correction.physicalPreglue_map_unique (selectedChart G φ P hs middle)
      (Correction.physicalPreglue_of_originalConstruction hs h)
      (Correction.physicalPreglue_of_originalConstruction hs h')

/-- **Package N1** (frozen `OriginalConstructionUnique`, `Packages.lean`). -/
theorem originalConstructionUnique {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : OriginalConstructionUnique G φ :=
  by
  intro axes ε F aL P s input middle output u v R m m' h h'
  exact originalConstruction_map_unique h h'

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
