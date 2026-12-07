module

public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Pairwise.TrineHeightCriticalDiscSelection
public import JainFirst.TrineLagrangian
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Pairwise.TrineHeightCriticalDiscSelection
import all JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Floer.Disc
import all JainFirst.Floer.SplitProductStripsCore

/-!
# Pregluing every original endpoint fibre of the selected trine family

The input is an arbitrary element of the complete original Maslov-two
evaluation fibre at either endpoint of a chord of the SAME selected
`F.data a`. Its original native determinant Maslov is used on the entire
relative class. The prescribed round boundary structures identify these
fibres with the actual frozen structures of that same datum.

One marked representative is fixed before the node and scale. The explicit
insertion and its native-square compactification use that representative
and the original Hamiltonian flow. No critical sequence or conserved
critical configuration is required. The separate direct retained-disc
adapter remains available when a representative has already been selected.

The class statements concern the inserted original disc. Weighted-section
membership, residual estimates, the smoothing class and nonlinear correction
remain separate; no Floer equation or full-building convergence is asserted.
-/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4 Floer.SplitProduct Pairwise.TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL) (a : HilbertParameters)

/-- The complete original native Maslov-two fibre on the selected physical side. -/
abbrev TrineFaceFibre (x : HamiltonianChord (F.data a) globalTrine globalEquators)
    (upper : Bool) :=
  MaslovTwoEvaluationFiber triangleProductStructure
    (trineNativeBoundaryMaslov upper) (sideChordPoint x upper)

/-- The lower case is literally the full original round trine endpoint fibre. -/
theorem trineFaceFibre_lower (x : HamiltonianChord (F.data a) globalTrine globalEquators) :
    TrineFaceFibre F a x false =
      MaslovTwoEvaluationFiber triangleProductStructure
        (trineNativeBoundaryMaslov false) ⟨x.val chordStart, x.property.1⟩ := rfl

/-- The upper case is literally the full original round equator endpoint fibre. -/
theorem trineFaceFibre_upper (x : HamiltonianChord (F.data a) globalTrine globalEquators) :
    TrineFaceFibre F a x true =
      MaslovTwoEvaluationFiber triangleProductStructure
        (trineNativeBoundaryMaslov true) ⟨x.val chordFinish, x.property.2.1⟩ := rfl

/-- These are also the entire actual frozen fibres of this SAME selected datum. -/
theorem trineFaceFibre_eq_frozen
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool) :
    TrineFaceFibre F a x upper =
      MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth (sideTime upper))
        (trineNativeBoundaryMaslov upper) (sideChordPoint x upper) := by
  have hJ : (F.data a).complexStructure.freezeSmooth (sideTime upper) =
      triangleProductStructure :=
    trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) upper
  rw [hJ]

variable {F a} {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}

/-- The fixed original representative is holomorphic for the actual boundary
structure of the same selected `F.data a`. -/
theorem trineFibreDisc_physicalHolomorphic (b : TrineFaceFibre F a x upper) :
    (fibreDisc b).disc.IsHolomorphic
      ((F.data a).complexStructure.freezeSmooth (sideTime upper)) := by
  have hJ : (F.data a).complexStructure.freezeSmooth (sideTime upper) =
      triangleProductStructure :=
    trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) upper
  rw [hJ]
  exact fibreDisc_holomorphic b

/-- The actual native-square preglue at every original selected trine fibre. -/
def trineFibrePreglue (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, TrineProduct) :=
  fibrePreglue hσ b node hε

/-- Every finite strip point reads the same representative in the original flow. -/
theorem trineFibrePreglue_stripMap (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (trineFibrePreglue b node hε))
      (physicalMap (fibreDisc b) node ε) closedStrip :=
  fibrePreglue_stripMap hσ b node hε

/-- The same native-square map is smooth on the closed physical strip, has
both full original chord ends and retains both original branes, including corners. -/
theorem trineFibrePreglue_geometry (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞
        (stripMap (trineFibrePreglue b node hε)) closedStrip ∧
      (∀ t : ChordInterval, trineFibrePreglue b node hε (chordStart, t) = x.val t) ∧
      (∀ t : ChordInterval, trineFibrePreglue b node hε (chordFinish, t) = x.val t) ∧
      (∀ r : ChordInterval, trineFibrePreglue b node hε (r, chordStart) ∈ globalTrine) ∧
      (∀ r : ChordInterval, trineFibrePreglue b node hε (r, chordFinish) ∈ globalEquators) :=
  ⟨fibrePreglue_smooth hσ b node hε, fibrePreglue_atOutput hσ b node hε,
    fibrePreglue_atInput hσ b node hε, fibrePreglue_atLower hσ b node hε,
    fibrePreglue_atUpper hσ b node hε⟩

/-- The inserted representative retains its entire original class and native Maslov two. -/
theorem trineFibrePreglue_discClass (b : TrineFaceFibre F a x upper) :
    (fibreDisc b).disc.relClass = b.1.val ∧
      trineNativeBoundaryMaslov upper (fibreDisc b).disc.relClass = 2 :=
  ⟨fibreDisc_class b, fibreDisc_maslov b⟩

/-- Outside the fixed insertion region, the map is exactly the original full chord strip. -/
theorem trineFibrePreglue_eq_chord_of_far (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hfar : 1 / 4 ≤ |p.1 - node|) :
    stripMap (trineFibrePreglue b node hε) p = x.val (chordParameter p.2) :=
  fibrePreglue_eq_chord_of_far hσ b node hε hp hfar

/-- The same datum's inverse flow reads the fixed original marked representative. -/
theorem trineFibrePreglue_reverseFlow (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    chordFlow (F.data a) p.2 (sideTime upper)
      (stripMap (trineFibrePreglue b node hε) p) =
        (fibreRepresentative b).map.val
          (((fibreRepresentative b).mark 0 : ℂ) * discCoordinate upper node ε p) :=
  fibrePreglue_reverseFlow hσ b node hε hp

/-- Every valid core window recovers that same original disc exactly after the
prescribed rescaling and the original inverse flow. -/
theorem trineFibrePreglue_rescaled_core (b : TrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow (F.data a) (rescaledPoint upper node ε z).2 (sideTime upper)
      (stripMap (trineFibrePreglue b node hε) (rescaledPoint upper node ε z)) =
        (fibreRepresentative b).map.val
          (((fibreRepresentative b).mark 0 : ℂ) * standardCayley z) :=
  fibrePreglue_rescaled_core hσ b node hε hz hcore

end JainFirst.NativeDiscFacePreglue
