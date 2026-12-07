module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverseCompact
public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap

/-! Physical centre closeness for the retained middle inverse is read at
exactly the same original full chord. The original round Hamiltonian
flow is an isometry, so it neither changes the tolerance nor the weight. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology WithLp
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL}
  {stage : Finset E} {i middle o : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle o} {v : Strip (P.data stage) i middle} {R δ : ℝ}

omit [DecidableEq E] in
/-- The selected datum's literal flow is a distance-preserving product
of round rotations, at arbitrary initial and final times. -/
theorem isometry_original_height_flow {A : StripData (sphereProductForm (Dart E))}
    {axes : Dart E → Vec3} (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (s t : ℝ) : Isometry (chordFlow A s t) := by
  rw [chordFlow_eq_productRotation_of_height A axes (mixedStageCompatibleCore_chordVectorField axes hH)]
  exact TiltedTorus.isometry_productRotation _

/-- Straightening the retained preglue and the full middle chord keeps
the exact physical distance. -/
theorem original_straightened_middle_distance
    (B : RestoredPreglue G φ P u v R δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    let M := FullPhysicalPreglue.core G (B.construction.physical G φ P)
    dist (stripMap (M.straightened B.auxiliaryAxes) z) (middle.val chordStart) =
      dist (stripMap B.map z) (middle.val (chordParameter z.2)) := by
  intro M
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hEnd : chordFlow (P.data stage) z.2 0 (middle.val (chordParameter z.2)) = middle.val chordStart := by
    rw [← chord_eq_flow (P.data stage) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate middle,
      ht,chordFlow_trans (P.data stage) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate,
      chordFlow_self]
  have hRead : stripMap (M.straightened B.auxiliaryAxes) z =
      chordFlow (P.data stage) z.2 0 (stripMap B.map z) := by
    change chordFlow (mixedStageRoundData B.auxiliaryAxes) (chordParameter z.2 : ℝ) 0
      (M.map (stripParameter z.1,chordParameter z.2)) = _
    rw [← mixedStageCompatibleCore_chordFlow_eq B.auxiliaryAxes hH,ht]
    rfl
  rw [hRead,← hEnd]
  exact (isometry_original_height_flow hH z.2 0).dist_eq _ _

/-- In particular, the raw-position condition of the compact inverse
follows from the same physical closeness, with no change of radius. -/
theorem original_straightened_middle_raw_bound
    (B : RestoredPreglue G φ P u v R δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    let M := FullPhysicalPreglue.core G (B.construction.physical G φ P)
    ‖(fun d ↦ ofLp (stripMap (M.straightened B.auxiliaryAxes) z d : Vec3)) -
      rawPoint (middle.val chordStart)‖ ≤ dist (stripMap B.map z) (middle.val (chordParameter z.2)) := by
  intro M
  exact (norm_rawPoint_sub_le _ _).trans_eq (original_straightened_middle_distance B hH hz)

end JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.isometry_original_height_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.isometry_original_height_flow
/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_straightened_middle_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_straightened_middle_distance
/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_straightened_middle_raw_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_straightened_middle_raw_bound
