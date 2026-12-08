module

public import JainFirst.Pairwise.OrdinaryStagePreglueSection
public import JainFirst.Unconditional.StageCollarSobolev.UnaryCoreSides
public import JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Floer.UnaryStripPerturbations

/-! The retained ordinary-stage coefficient tube already carries the
actual tangent-plane equivalence and norm bound at the displaced map.
Reindex those exact data at the two original unary sides. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise
open JainFirst.Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))
  {δ : ℝ} {D : StripData (sphereProductForm (Dart E))}

local notation "Ix" => sphereProductModel (Dart E)
local notation "Plans" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Literal coefficient-frame rotation at the exact displaced point on
a unary side. The output-preceding side is the original upper trace;
the input-preceding side is the original lower trace. -/
theorem ordinary_displaced_original_polygon_boundaryFrame
    (C : CoefficientSection G φ axes m T D δ)
    {b : StripW1p δ Plans 4} (hb : b ∈ C.tube.region) (d : PolygonDomain 1) :
    BoundaryFrameRealization (d := d)
      (fun i ↦ mixedStageBoundaryBrane G φ s (decide (i = 0)))
      (stripMap (C.tube.map b) ∘ unaryStripCoordinate d)
      (fun z ↦ C.tube.frame b (unaryStripCoordinate d z))
      (fun i z ↦ Plans (decide (i = 0)) (unaryStripCoordinate d z).1) := by
  intro i z hz v
  let q := unaryStripCoordinate d z
  have ht : q.2 = (if decide (i = 0) then (1 : ℝ) else 0) := by
    fin_cases i
    · simpa [q, unaryTime, Fin.ext_iff] using unaryTime_onSide_zero d hz
    · simpa [q, unaryTime, Fin.ext_iff] using unaryTime_onSide_one d hz
  let k := v
  let Q (p : ℝ × ℝ) (w : TangentSpace Ix (stripMap (C.tube.map b) p)) :=
    (C.tube.frame b p) w ∈ Plans (decide (i = 0)) p.1 ↔
      (mixedStageBoundaryBrane G φ s (decide (i = 0))).TangentAt (stripMap (C.tube.map b) p) w
  change Q q k
  generalize he : q.2 = t at ht
  revert k
  rw [show q = (q.1, q.2) from Prod.ext rfl rfl]
  rw [he, ht]
  intro w
  exact C.boundary_tangent b hb (decide (i = 0)) q.1 w

/-- Reindex the original two-sided frame bound at the same actual map,
not the frame of the preglue at fibre value zero. -/
theorem ordinary_displaced_original_polygon_frame_norm
    (C : CoefficientSection G φ axes m T D δ)
    {b : StripW1p δ Plans 4} (hb : b ∈ C.tube.region) (d : PolygonDomain 1) :
    ∃ B > (0 : ℝ), ∀ z ∈ d.surface, ∀ w : TangentSpace Ix
      (stripMap (C.tube.map b) (unaryStripCoordinate d z)),
        ‖C.tube.frame b (unaryStripCoordinate d z) w‖ ≤
          B * ‖tangentSpaceCastModel Ix (stripMap (C.tube.map b) (unaryStripCoordinate d z)) w‖ ∧
        ‖tangentSpaceCastModel Ix (stripMap (C.tube.map b) (unaryStripCoordinate d z)) w‖ ≤
          B * ‖C.tube.frame b (unaryStripCoordinate d z) w‖ := by
  obtain ⟨B,hB,h⟩ := C.frame_bound
  exact ⟨B,hB,fun z hz ↦ h b hb _ (unaryStripCoordinate_mem d hz)⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinary_displaced_original_polygon_boundaryFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinary_displaced_original_polygon_boundaryFrame
