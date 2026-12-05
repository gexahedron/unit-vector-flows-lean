module

public import JainFirst.Unconditional.StageGluing.RightInverse.Interfaces
import JainFirst.Native.StripAnalysis.StripGaugeCompactification
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# The error bound holds for every restored preglue (`RestoredErrorForEvery`)

The published statement `RightInverse.RestoredErrorForEvery G φ`
(`StageGluing/RightInverse/Interfaces.lean`): at every stage `s ≠ ∅` the exponential error bound of
`preglue-error--proper-stage` holds for **every** restored preglue of a matching broken pair and neck
length, whatever its auxiliary axes, transport, tube and background.

* `physicalPreglue_of_originalConstruction`: at a stage `s ≠ ∅` the construction certificate of a
  restored preglue is the height one, i.e. its map is a `PhysicalPreglue` in `selectedChart`.
* `physicalPreglue_map_unique`: a `PhysicalPreglue` is unique: its first clause fixes `stripMap m` on the
  closed strip (hence `m` on the interior parameters), its exterior clauses fix `m` on the two ends.
* `restoredPreglue_map_eq_of_ne_empty`: two restored preglues of the same pair and neck at `s ≠ ∅`
  have the same map.
* `restoredPreglue_sectionMap_zero`: the centre value is the offset.
* `restoredPreglue_offset_norm_ae`: a.e. on the open strip the offset has the norm
  `e^{δ|s|} ‖stripResidual (P.data s) B.map z‖` (`CoefficientSection.centreResidual_norm`; the
  centre frame is an isometry for every coefficient section, with any axes).
* `restoredPreglue_centre_norm_eq_of_map_eq`: equal maps give equal centre norms.
* `restoredErrorForEvery`: the published statement, from `exists_allStage_restoredPreglue_error`.
* `retainedFrames_error`: the bound for the retained family of `strip-gluing--stage-uniform-frames`
  is a special case (stated in `Correction/Main.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.Correction

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.RightInverse (RestoredErrorForEvery)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At a stage `s ≠ ∅` the construction certificate of the literal preglue is the height one: the map
is the physical preglue of the pair in the chart `selectedChart` chosen from the middle chord. -/
theorem physicalPreglue_of_originalConstruction {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : OriginalConstruction G φ P s input middle output u v R m) :
    PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m := by
  cases h with
  | base B => exact absurd rfl hs
  | height hs' hm => exact hm

/-- **The literal preglue map is unique.** Two physical preglues of the same pair and neck length in
the same chart are equal as maps of the compact square: on the interior parameters both equal the
chart preglue (first clause), on the two ends both are the exterior chords. -/
theorem physicalPreglue_map_unique {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s} (c : ChartAt G φ P s middle)
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m m' : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (h : PhysicalPreglue G φ P c u v R m) (h' : PhysicalPreglue G φ P c u v R m') : m = m' := by
  refine ContinuousMap.ext fun q ↦ ?_
  obtain ⟨p, t⟩ := q
  revert t
  refine JainFirst.Native.StripAnalysis.chordInterval_forall_of_ends_and_stripParameter
    (fun p ↦ ∀ t, m (p, t) = m' (p, t)) ?_ ?_ ?_ p
  · intro t
    rw [h.2.2.1 t, h'.2.2.1 t]
  · intro t
    rw [h.2.2.2.1 t, h'.2.2.2.1 t]
  · intro x t
    have hz : ((x, (t : ℝ)) : ℝ × ℝ) ∈ Floer.closedStrip := t.2
    have hmm : stripMap m (x, (t : ℝ)) = stripMap m' (x, (t : ℝ)) := (h.1 hz).trans (h'.1 hz).symm
    have ht : chordParameter (t : ℝ) = t := Set.projIcc_val zero_le_one t
    change m (stripParameter x, chordParameter (t : ℝ)) =
      m' (stripParameter x, chordParameter (t : ℝ)) at hmm
    rwa [ht] at hmm

/-- **Two restored preglues of the same pair and neck length at a stage `s ≠ ∅` have the same
map**, whatever their axes, transports, tubes and backgrounds. -/
theorem restoredPreglue_map_eq_of_ne_empty {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ δ' : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (B' : RestoredPreglue G φ P u v R δ') :
    B.map = B'.map :=
  physicalPreglue_map_unique (selectedChart G φ P hs middle)
    (physicalPreglue_of_originalConstruction hs B.construction)
    (physicalPreglue_of_originalConstruction hs B'.construction)

/-- The centre value of the restored equation is the offset. -/
theorem restoredPreglue_sectionMap_zero {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    B.nativeChart.sectionMap 0 = B.offset := by
  change B.coefficientSection.equation B.offset 0 = B.offset
  exact B.coefficientSection.equation_zero B.offset

/-- **The pointwise norm of the offset** is the weighted norm of the physical residual of the map, for
almost every point of the strip; nothing of the axes, the transport, the tube or the background
enters (`CoefficientSection.centreResidual_norm`). -/
theorem restoredPreglue_offset_norm_ae {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), ‖B.offset z‖ = Real.exp (δ * |z.1|) *
      ‖(show Dart E → EuclideanSpace ℝ (Fin 2) from stripResidual (P.data s) B.map z)‖ := by
  filter_upwards [B.offset_ae, Floer.openStrip_ae] with z hz hzo
  rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  congr 1
  exact B.coefficientSection.centreResidual_norm hzo

/-- **Equal maps give equal centre norms.** -/
theorem restoredPreglue_centre_norm_eq_of_map_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B B' : RestoredPreglue G φ P u v R δ) (h : B.map = B'.map) :
    ‖B.nativeChart.sectionMap 0‖ = ‖B'.nativeChart.sectionMap 0‖ := by
  have hpt : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ‖B.offset z‖ = ‖B'.offset z‖ := by
    filter_upwards [restoredPreglue_offset_norm_ae B, restoredPreglue_offset_norm_ae B']
      with z h₁ h₂
    rw [h₁, h₂, h]
  rw [restoredPreglue_sectionMap_zero B, restoredPreglue_sectionMap_zero B']
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
  · filter_upwards [hpt] with z hz
    exact hz.le
  · filter_upwards [hpt] with z hz
    exact hz.ge

/-- **The centre norm is the same for every restored preglue** of a pair and neck length at a stage
`s ≠ ∅`. -/
theorem restoredPreglue_centre_norm_eq_of_ne_empty {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B B' : RestoredPreglue G φ P u v R δ) :
    ‖B.nativeChart.sectionMap 0‖ = ‖B'.nativeChart.sectionMap 0‖ :=
  restoredPreglue_centre_norm_eq_of_map_eq B B' (restoredPreglue_map_eq_of_ne_empty hs B B')

/-- **`RestoredErrorForEvery`** (published in `StageGluing/RightInverse/Interfaces.lean`): at every
stage `s ≠ ∅` the exponential error bound of `preglue-error--proper-stage`
(`exists_allStage_restoredPreglue_error`) holds for every restored preglue of the pair and neck
length; the rate `κ` is chosen before the pair, the constant `K` before the neck length. -/
theorem restoredErrorForEvery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : RestoredErrorForEvery G φ := by
  intro a εL F aL P δ hw s hs input middle output
  obtain ⟨κ, hκ, hErr⟩ := exists_allStage_restoredPreglue_error G φ P hw s input middle output
  refine ⟨κ, hκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEv⟩ := hErr u v
  refine ⟨K, hK, ?_⟩
  filter_upwards [hEv] with R hR B
  obtain ⟨B₀, hB₀, -⟩ := hR
  rw [restoredPreglue_centre_norm_eq_of_ne_empty hs B B₀]
  exact hB₀

end JainFirst.Unconditional.StageGluing.Correction
