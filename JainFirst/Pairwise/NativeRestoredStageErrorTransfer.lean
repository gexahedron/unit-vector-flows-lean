module

public import JainFirst.Unconditional.StageGluing.RightInverse.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueError
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglue
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-!
# The physical error bound on every original restored preglue

At a nonempty stage the original construction fixes the middle-chord
chart, and consequently fixes the entire compactified preglue map.
Every restored section of that same map has a centre value whose norm
is the original weighted physical residual norm: its own centre frame
is an isometry. The established exponential error estimate therefore
holds for every such restored section, including the particular one
whose right inverse is used later.

No weight, frame, norm, datum, physical preglue or error constant is
replaced. This is the exact `RestoredErrorForEvery` bridge. It does not
construct the still separate uniform right inverses or Newton zeros.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance restoredErrorTransferExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

/-- At a nonempty stage the certificate uses exactly the originally
selected middle-chord chart, independently of the restored frame. -/
private theorem OriginalConstruction.physicalPreglue_of_nonempty
    {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {R : ℝ} {m : C(Square, Pt)}
    (h : OriginalConstruction G φ P s input middle output u v R m) :
    PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m := by
  cases h with
  | base B => exact (hs rfl).elim
  | height _ hm => exact hm

namespace RestoredPreglue

variable {G φ P} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}

/-- Every restored presentation at the same proper stage, original
broken pair and neck has the identical full compactified preglue map. -/
theorem map_eq_of_nonempty
    (B C : RestoredPreglue G φ P u v R δ) (hs : s ≠ ∅) : B.map = C.map := by
  have hB := OriginalConstruction.physicalPreglue_of_nonempty G φ P hs B.construction
  have hC := OriginalConstruction.physicalPreglue_of_nonempty G φ P hs C.construction
  have hClosed : EqOn (stripMap B.map) (stripMap C.map) Floer.closedStrip :=
    fun z hz ↦ (hB.1 hz).trans (hC.1 hz).symm
  apply ContinuousMap.ext
  rintro ⟨x, t⟩
  have hx := stripEndHomeomorph.apply_symm_apply x
  generalize he : stripEndHomeomorph.symm x = q at hx
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hx
    rw [← hx, hB.2.2.1, hC.2.2.1]
  | top =>
    rw [stripEndHomeomorph_top] at hx
    rw [← hx, hB.2.2.2.1, hC.2.2.2.1]
  | coe r =>
    rw [stripEndHomeomorph_coe] at hx
    rw [← hx]
    simpa only [stripMap, chordParameter, projIcc_val] using
      hClosed (x := (r, (t : ℝ))) t.property

/-- The retained centre residual norms agree whenever the original
physical preglue maps agree, using each section's own isometric frame. -/
theorem centre_norm_eq_of_map_eq
    (B C : RestoredPreglue G φ P u v R δ) (hMap : B.map = C.map) :
    ‖B.nativeChart.sectionMap 0‖ = ‖C.nativeChart.sectionMap 0‖ := by
  change ‖B.coefficientSection.equation B.offset 0‖ =
    ‖C.coefficientSection.equation C.offset 0‖
  rw [B.coefficientSection.equation_zero, C.coefficientSection.equation_zero]
  have hNorm : ∀ᵐ z ∂μ, ‖B.offset z‖ = ‖C.offset z‖ := by
    filter_upwards [B.offset_ae, C.offset_ae, Floer.openStrip_ae] with z hB hC hz
    rw [hB, hC, norm_smul, norm_smul,
      B.coefficientSection.centreResidual_norm hz, C.coefficientSection.centreResidual_norm hz]
    change ‖Real.exp (δ * |z.1|)‖ * ‖(show Fibre from stripResidual (P.data s) B.map z)‖ =
      ‖Real.exp (δ * |z.1|)‖ * ‖(show Fibre from stripResidual (P.data s) C.map z)‖
    rw [hMap]
  apply le_antisymm
  · exact Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hz ↦ hz.le)
  · exact Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hz ↦ hz.ge)

/-- The centre error norm is independent of every restored analytic
presentation of the same original proper-stage preglue. -/
theorem centre_norm_eq_of_nonempty
    (B C : RestoredPreglue G φ P u v R δ) (hs : s ≠ ∅) :
    ‖B.nativeChart.sectionMap 0‖ = ‖C.nativeChart.sectionMap 0‖ :=
  B.centre_norm_eq_of_map_eq C (B.map_eq_of_nonempty C hs)

end RestoredPreglue

/-- The original exponential error bound holds for every restored
presentation of the same selected proper-stage preglue. Its original
positive weight, decay rate and broken-pair constant are unchanged. -/
theorem restoredErrorForEvery :
    JainFirst.Unconditional.StageGluing.RightInverse.RestoredErrorForEvery G φ := by
  intro axes εL F aL P δ hw s hs input middle output
  obtain ⟨κ, hκ, hError⟩ :=
    exists_allStage_restoredPreglue_error G φ P hw s input middle output
  refine ⟨κ, hκ, ?_⟩
  intro u v
  obtain ⟨K, hK, hEventually⟩ := hError u v
  refine ⟨K, hK, ?_⟩
  filter_upwards [hEventually] with R hR B
  obtain ⟨C, hBound, _, _, _⟩ := hR
  rw [B.centre_norm_eq_of_nonempty C hs]
  exact hBound

end JainFirst.Pairwise.OrdinaryStagePreglue
