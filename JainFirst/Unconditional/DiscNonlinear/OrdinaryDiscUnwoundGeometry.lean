module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceCore
import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCompactifiedCoordinate
public import JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Native.NativeDiscFacePreglueMap
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap

/-!
# The ordinary original face in the exact straightened coordinates

Before any gluing node or positive scale is chosen, postcompose the
original marked disc with the literal Hamiltonian flow from its side
time to time zero. This is a fixed product height rotation. The
straightened original preglue then reads this fixed disc at the literal
original marked insertion point. No geometric surface or chart is replaced.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "ω₀" => (sphereProductForm_isSymplectic D).isNondegenerate

variable (b : OrdinaryFaceFibre G φ P s x upper)

/-- The original marked disc in the ordinary pair's time-zero frame. -/
def ordinaryUnwoundDisc (ζ : ℂ) : Pt :=
  chordFlow (P.data s) (sideTime upper) 0 ((fibreDisc b).disc ζ)

/-- On the retained datum this is one fixed rotation of the original
sphere factors, not a scale- or node-dependent comparison map. -/
theorem ordinaryUnwoundDisc_eq_fixed_height_rotation
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (ζ : ℂ) :
    ordinaryUnwoundDisc b ζ =
      TiltedTorus.productRotation
        (fun d ↦ sphereHeightRotation (readAxes d) (0 - sideTime upper))
        ((fibreDisc b).disc ζ) := by
  unfold ordinaryUnwoundDisc
  rw [chordFlow_eq_productRotation_of_height (P.data s) readAxes
    (mixedStageCompatibleCore_chordVectorField readAxes hH)]

theorem ordinaryUnwoundDisc_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (ordinaryUnwoundDisc b) closedDisc :=
  (chordFlow_contMDiff (P.data s) ω₀).comp_contMDiffOn
    ((contMDiffOn_const.prodMk contMDiffOn_const).prodMk (fibreDisc b).disc.smooth)

theorem ordinaryUnwoundDisc_mark :
    ordinaryUnwoundDisc b (fibreDisc b).mark = x.val chordStart := by
  rw [ordinaryUnwoundDisc, (fibreDisc b).at_node]
  exact chordFlow_from_side (P.data s) ω₀ x upper chordStart

/-- The original mark times the literal disc insertion coordinate. -/
def ordinaryMarkedInsertion (node ε : ℝ) (z : Point) : ℂ :=
  ((fibreDisc b).mark : ℂ) * discCoordinate upper node ε z

theorem ordinaryMarkedInsertion_mapsTo (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MapsTo (ordinaryMarkedInsertion b node ε) Floer.closedStrip closedDisc := by
  intro z hz
  rw [closedDisc, mem_closedBall_zero_iff, ordinaryMarkedInsertion, norm_mul]
  have hMark : ‖((fibreDisc b).mark : ℂ)‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  rw [hMark, one_mul]
  exact discCoordinate_norm_le_one upper node hε hz

theorem ordinaryMarkedInsertion_smooth (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (ordinaryMarkedInsertion b node ε) Floer.closedStrip :=
  contDiffOn_const.mul (discCoordinate_contDiffOn upper node hε)

theorem ordinaryMarkedInsertion_of_far (node ε : ℝ) {z : Point}
    (hz : 1 / 4 ≤ |z.1 - node|) :
    ordinaryMarkedInsertion b node ε z = (fibreDisc b).mark := by
  rw [ordinaryMarkedInsertion, discCoordinate_eq_one_of_far upper node ε hz, mul_one]

/-- Exact identification on the original closed strip, including both
edges. The same original Hamiltonian defines both maps. -/
theorem ordinaryDiscFace_straightened_eq_fixed_disc
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap ((ordinaryDiscFaceCore b node hε).straightened readAxes))
      (ordinaryUnwoundDisc b ∘ ordinaryMarkedInsertion b node ε) Floer.closedStrip := by
  intro z hz
  change chordFlow (mixedStageRoundData readAxes) (chordParameter z.2 : ℝ) 0
      (stripMap (ordinaryPreglue b node hε) z) = _
  rw [← mixedStageCompatibleCore_chordFlow_eq readAxes hH,
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz),
    ordinaryPreglue_stripMap b node hε hz]
  simp only [Function.comp_apply, physicalMap, ordinaryUnwoundDisc, markedDiscMap,
    ordinaryMarkedInsertion, chordFlow_trans (P.data s) ω₀]

/-- The literal matrix transport base lies on the transverse midpoint,
which is outside the inserted disc on either physical side. -/
theorem ordinaryMarkedInsertion_transverse_midpoint (node ε r : ℝ) :
    ordinaryMarkedInsertion b node ε (r, 1 / 2) = (fibreDisc b).mark := by
  rw [ordinaryMarkedInsertion, TrineFace.discCoordinate_eq_one_at_middle_time upper node ε r, mul_one]

/-- The exact product transport base is the original initial point of
the chord, because the transverse midpoint is outside the actual cutoff. -/
theorem ordinaryDiscFace_straightened_transport_midpoint
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (ordinaryDiscFaceCore b node hε).straightened readAxes
      (stripTransportMidpoint, stripTransportMidpoint) = x.val chordStart := by
  have h := ordinaryDiscFace_straightened_eq_fixed_disc b hH node hε
    (show ((0 : ℝ), (1 / 2 : ℝ)) ∈ Floer.closedStrip by norm_num [Floer.closedStrip])
  have hs : stripParameter 0 = stripTransportMidpoint := by
    apply Subtype.ext
    simp [stripParameter]
  have ht : chordParameter (1 / 2) = stripTransportMidpoint :=
    Set.projIcc_val zero_le_one stripTransportMidpoint
  change (ordinaryDiscFaceCore b node hε).straightened readAxes
    (stripParameter 0, chordParameter (1 / 2)) =
        ordinaryUnwoundDisc b (ordinaryMarkedInsertion b node ε (0, 1 / 2)) at h
  rw [hs, ht, ordinaryMarkedInsertion_transverse_midpoint, ordinaryUnwoundDisc_mark] at h
  exact h

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryDiscFace_straightened_eq_fixed_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryDiscFace_straightened_eq_fixed_disc

end JainFirst.Unconditional.DiscNonlinear
