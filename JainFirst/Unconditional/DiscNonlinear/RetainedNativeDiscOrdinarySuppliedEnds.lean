module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceOffset

/-! Original centre, full physical chords and stationary exterior support
on the supplied exact underlying ordinary native tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 45000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "D" => Dart E

/-- Read the literal full original chords from the supplied S and the
centre residual's exact stationary exterior without altering its map. -/
theorem ordinaryDiscSuppliedTube_original_centre_ends_and_support
    (a : OrdinaryFaceFibre G φ P s x upper) {δ : ℝ}
    (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {readAxes : D → Vec3}
    (T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened readAxes))
    (R : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ readAxes (ordinaryDiscFaceCore a node hε) T))
    (hMap : R.map 0 = (ordinaryDiscFaceCore a node hε).map)
    (hEnds : ∀ b t,
      R.map b (chordStart,t) = (ordinaryDiscFaceCore a node hε).map (chordStart,t) ∧
      R.map b (chordFinish,t) = (ordinaryDiscFaceCore a node hε).map (chordFinish,t)) :
    R.map 0 = ordinaryPreglue a node hε ∧
    (∀ b t, R.map b (chordStart,t) = x.val t ∧ R.map b (chordFinish,t) = x.val t) ∧
    ∀ z ∈ Floer.openStrip, z ∉ (Icc (node-1/4) (node+1/4) ×ˢ Icc (0:ℝ) 1) →
      stripResidual (P.data s) (R.map 0) z = 0 := by
  have hCentre := hMap.trans (ordinaryDiscFaceCore_map a node hε)
  refine ⟨hCentre, ?_, ?_⟩
  · intro b t
    exact ⟨(hEnds b t).1.trans ((ordinaryPreglue_geometry a node hε).2.1 t),
      (hEnds b t).2.trans ((ordinaryPreglue_geometry a node hε).2.2.1 t)⟩
  · intro z hz h
    have hFar : 1/4 < |z.1-node| := by
      by_contra! hle
      have hh := abs_le.1 hle
      exact h ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, Ioo_subset_Icc_self hz⟩
    rw [hCentre]
    exact ordinary_disc_face_residual_eq_zero_of_far a node hε hz hFar

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryDiscSuppliedTube_original_centre_ends_and_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryDiscSuppliedTube_original_centre_ends_and_support

end JainFirst.Unconditional.DiscNonlinear
