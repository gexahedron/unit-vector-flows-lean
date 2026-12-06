module

public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Pairwise.TrineHeightCriticalDiscConfiguration
public import JainFirst.TrineLagrangian
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.SplitProductStripsCore

/-!
# Pregluing the retained original trine critical-disc configuration

The input is the actual conserved critical configuration of the original
source sequence. Its retained disc, mark `1`, boundary side and profile node
are used directly. No marked quotient representative or new disc is chosen.
The actual product symplectic form supplies the nondegeneracy needed for the
original Hamiltonian flow and the native-square compactification.

The stationary retained principal strip identifies the two original chord
ends. Outside the fixed insertion region, the preglue equals this very
principal strip. Its inverse-flow core reads back the same retained disc;
the disc's original integral class and Maslov label are unchanged. The class
statements concern the inserted disc, before the separate smoothing surgery
calculation. This file asserts no Floer equation, residual estimate, collar
or full-building convergence for the trial maps.
-/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4 Floer.SplitProduct Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output}

/-- The retained original disc, attached at its actual mark `1` to its
original input chord. All fields are taken directly from the configuration. -/
def trineAttachedDisc (C : TrineHeightCriticalDiscConfiguration u) :
    AttachedDisc input C.upper where
  disc := C.disc.val
  mark := ⟨1, by simp only [discBoundary, mem_sphere_zero_iff_norm, norm_one]⟩
  at_node := by
    change C.disc.val 1 = input.val (if C.upper then chordFinish else chordStart)
    exact C.marked_node.symm

/-- Literal identity with the retained original disc. -/
@[simp] theorem trineAttachedDisc_disc (C : TrineHeightCriticalDiscConfiguration u) :
    (trineAttachedDisc C).disc = C.disc.val := rfl

/-- The retained mark is exactly `1`; there is no quotient reselection. -/
@[simp] theorem trineAttachedDisc_mark (C : TrineHeightCriticalDiscConfiguration u) :
    ((trineAttachedDisc C).mark : ℂ) = 1 := rfl

/-- Holomorphicity uses the original datum's structure on this actual side. -/
theorem trineAttachedDisc_holomorphic (C : TrineHeightCriticalDiscConfiguration u) :
    (trineAttachedDisc C).disc.IsHolomorphic
      (D.complexStructure.freezeSmooth (sideTime C.upper)) :=
  C.disc.property

/-- The original minimal integral disc class is retained before surgery. -/
theorem trineAttachedDisc_class (C : TrineHeightCriticalDiscConfiguration u) :
    (trineAttachedDisc C).disc.relClass =
      trineNativeMinimalDiscClass C.upper C.class_index :=
  C.original_class

/-- The same original native Maslov pairing evaluates the disc to two. -/
theorem trineAttachedDisc_maslov (C : TrineHeightCriticalDiscConfiguration u) :
    trineNativeBoundaryMaslov C.upper (trineAttachedDisc C).disc.relClass = 2 :=
  C.maslov

/-- The retained compact-square node attaches to this same disc and mark. -/
theorem trineAttachedDisc_attachment (C : TrineHeightCriticalDiscConfiguration u) :
    C.profile.principalStrip.map
        (stripParameter C.profile.point.re, chordParameter C.profile.point.im) =
      (trineAttachedDisc C).disc (trineAttachedDisc C).mark :=
  C.attachment

/-- The side coordinate is centred on the actual retained profile point. -/
theorem trineNode_sideCoordinate (C : TrineHeightCriticalDiscConfiguration u) :
    sideCoordinate C.upper C.profile.point.re
      (C.profile.point.re, C.profile.point.im) = 0 := by
  rw [C.boundary_point]
  cases h : C.upper <;> simp [sideCoordinate, h]

/-- Stationarity of the retained original principal strip identifies its
original output chord with its original input chord. -/
theorem trinePrincipal_endpoints (C : TrineHeightCriticalDiscConfiguration u) :
    output = input :=
  stationaryStrip_endpoints D C.profile.principalStrip C.profile.principalStrip_stationary

/-- The native-square preglue of this actual configuration, using its same
disc and node at every positive insertion scale. -/
def trinePreglue (C : TrineHeightCriticalDiscConfiguration u) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, TrineProduct) :=
  compactifiedMap hσ (trineAttachedDisc C) C.profile.point.re hε

/-- Every finite strip point reads the same retained disc in the original flow. -/
theorem trinePreglue_stripMap (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (trinePreglue C hε))
      (physicalMap (trineAttachedDisc C) C.profile.point.re ε) closedStrip :=
  compactifiedMap_stripMap hσ (trineAttachedDisc C) C.profile.point.re hε

/-- Smoothness up to both original physical boundary traces. -/
theorem trinePreglue_smooth (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (trinePreglue C hε)) closedStrip :=
  compactifiedMap_smooth hσ (trineAttachedDisc C) C.profile.point.re hε

/-- The full original output chord is retained on the negative end. -/
theorem trinePreglue_atOutput (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    trinePreglue C hε (chordStart, t) = output.val t :=
  (compactifiedMap_atOutput hσ (trineAttachedDisc C) C.profile.point.re hε t).trans
    (congrArg (fun y : HamiltonianChord D globalTrine globalEquators ↦ y.val t)
      (trinePrincipal_endpoints C)).symm

/-- The same original input chord is retained on the positive end. -/
theorem trinePreglue_atInput (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    trinePreglue C hε (chordFinish, t) = input.val t :=
  compactifiedMap_atInput hσ (trineAttachedDisc C) C.profile.point.re hε t

/-- The original lower trine boundary label, including its corners. -/
theorem trinePreglue_atLower (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    trinePreglue C hε (s, chordStart) ∈ globalTrine :=
  compactifiedMap_atLower hσ (trineAttachedDisc C) C.profile.point.re hε s

/-- The original upper equator boundary label, including its corners. -/
theorem trinePreglue_atUpper (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    trinePreglue C hε (s, chordFinish) ∈ globalEquators :=
  compactifiedMap_atUpper hσ (trineAttachedDisc C) C.profile.point.re hε s

/-- Outside the insertion region, the preglue is exactly the retained
original principal strip, without selecting another stationary map. -/
theorem trinePreglue_eq_principal_of_far (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hfar : 1 / 4 ≤ |p.1 - C.profile.point.re|) :
    stripMap (trinePreglue C hε) p = stripMap C.profile.principalStrip.map p := by
  calc
    stripMap (trinePreglue C hε) p = input.val (chordParameter p.2) := by
      rw [trinePreglue_stripMap C hε hp]
      exact physicalMap_eq_chord_of_far hσ (trineAttachedDisc C)
        C.profile.point.re ε hp hfar
    _ = stripMap C.profile.principalStrip.map p :=
      (C.profile.principalStrip_stationary (stripParameter p.1, chordParameter p.2)).symm

/-- The original inverse flow reads back the retained disc at every
physical point, with its original mark `1`. -/
theorem trinePreglue_reverseFlow (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    chordFlow D p.2 (sideTime C.upper) (stripMap (trinePreglue C hε) p) =
      C.disc.val (discCoordinate C.upper C.profile.point.re ε p) := by
  rw [trinePreglue_stripMap C hε hp, physicalMap_reverseFlow hσ]
  change C.disc.val ((1 : ℂ) * discCoordinate C.upper C.profile.point.re ε p) = _
  rw [one_mul]

/-- On every valid rescaled core window, the same native preglue recovers
the retained original disc exactly, in the original inverse-flow frame. -/
theorem trinePreglue_rescaled_core (C : TrineHeightCriticalDiscConfiguration u)
    {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow D (rescaledPoint C.upper C.profile.point.re ε z).2 (sideTime C.upper)
      (stripMap (trinePreglue C hε) (rescaledPoint C.upper C.profile.point.re ε z)) =
        C.disc.val (standardCayley z) := by
  rw [trinePreglue_reverseFlow C hε
    (rescaledPoint_mem_closedStrip C.upper C.profile.point.re hε hz hcore)]
  rw [discCoordinate_rescaled_core C.upper C.profile.point.re hε z hcore]

end JainFirst.NativeDiscFacePreglue
