module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceCore
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
public import JainFirst.Unconditional.SelectedWeight.Interfaces
import all JainFirst.Pairwise.OrdinaryStagePreglueRawBackground
import all JainFirst.Unconditional.SelectedWeight.Interfaces
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate

/-!
# A true bounded first-jet background at the actual disc face

The two literal constant straightened exteriors give arbitrarily fast tails
of the native raw sphere coordinates. Certified product transport fixes the
same underlying centre, so the existing spatial tube constructor returns
true moving trace planes at the selected weight on this particular preglue.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeDiscFacePreglue
open OrdinaryStage SelectedWeight
open Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip

private theorem abs_one_quarter_le_of_left {u node : ℝ} (hu : u < node - 1) :
    1 / 4 ≤ |u - node| := by
  have h : u - node < 0 := by linarith
  rw [abs_of_neg h]
  linarith

private theorem abs_one_quarter_le_of_right {u node : ℝ} (hu : node + 1 < u) :
    1 / 4 ≤ |u - node| := by
  have h : 0 < u - node := by linarith
  rw [abs_of_pos h]
  linarith

/-- Both straightened physical coordinate profiles of the exact preglue
are eventually constant with zero within-jet, including the two edges. -/
theorem ordinary_disc_face_constant_raw_tails
    {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (d : Dart E) (positive : Bool) :
    ∀ᶠ u in (if positive = true then atTop else atBot), ∀ t ∈ Width,
      let q := (ordinaryDiscFaceCore a node hε).straightened readAxes
      let Fd := fun z : Point ↦ ofLp (stripMap q z d : Vec3)
      Fd (u, t) = ofLp (x.val chordStart d : Vec3) ∧
        DifferentiableWithinAt ℝ Fd S (u, t) ∧ fderivWithin ℝ Fd S (u, t) = 0 := by
  let q := (ordinaryDiscFaceCore a node hε).straightened readAxes
  let Fd := fun z : Point ↦ ofLp (stripMap q z d : Vec3)
  let c := ofLp (x.val chordStart d : Vec3)
  have tail (u t : ℝ) (ht : t ∈ Width)
      (h : ∀ᶠ z : Point in 𝓝 (u, t), 1 / 4 ≤ |z.1 - node|) :
      Fd (u, t) = c ∧
        DifferentiableWithinAt ℝ Fd S (u, t) ∧ fderivWithin ℝ Fd S (u, t) = 0 := by
    have H : Fd =ᶠ[𝓝[S] (u, t)] fun _ ↦ c := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz hfar
      exact congrArg (fun p : Dart E → UnitSphere ↦ ofLp (p d : Vec3))
        (ordinaryDiscFaceCore_straightened_far hH a node hε hz hfar)
    exact ⟨H.self_of_nhdsWithin ht,
      (H.differentiableWithinAt_iff_of_mem ht).2 (differentiableWithinAt_const c),
      (H.fderivWithin_eq_of_mem (𝕜 := ℝ) ht).trans (fderivWithin_const_apply c)⟩
  cases positive
  · filter_upwards [eventually_lt_atBot (node - 1)] with u hu t ht
    apply tail u t ht
    filter_upwards [
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (u, t) ∈ {z : Point | z.1 < node - 1} from hu)] with z hz
    exact abs_one_quarter_le_of_left hz
  · filter_upwards [eventually_gt_atTop (node + 1)] with u hu t ht
    apply tail u t ht
    filter_upwards [
      (isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (u, t) ∈ {z : Point | node + 1 < z.1} from hu)] with z hz
    exact abs_one_quarter_le_of_right hz

/-- Use a given actual transport. The necessary tail certificate follows
from the constant compactified ends of this exact preglue. -/
theorem ordinary_disc_face_coefficient_section_of_transport
    {δ : ℝ} (hδ : 0 ≤ δ) {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened readAxes)) :
    Nonempty (CoefficientSection G φ readAxes (ordinaryDiscFaceCore a node hε) T (P.data s) δ) := by
  let m := ordinaryDiscFaceCore a node hε
  let q := m.straightened readAxes
  have hCert := T.certifiedTails_of_constantEnds (fun _ : Bool ↦ x.val chordStart)
    (ordinaryDiscFaceCore_straightened_end hH a node hε)
  have hEnd (positive : Bool) : ∃ v : Dart E → UnitSphere,
      (∀ t, q (if positive = true then chordFinish else chordStart, t) = v) ∧
      ∀ d : Dart E, ∃ B > (0 : ℝ),
        ∀ᶠ u in (if positive = true then atTop else atBot), ∀ t ∈ Width,
          DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t) ∧
          ‖ofLp (stripMap q (u, t) d : Vec3) - ofLp (v d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t)‖ ≤
                B * Real.exp (-(1 : ℝ) * |u|) := by
    refine ⟨x.val chordStart, ordinaryDiscFaceCore_straightened_end hH a node hε positive,
      fun d ↦ ⟨1, one_pos, ?_⟩⟩
    filter_upwards [ordinary_disc_face_constant_raw_tails hH a node hε d positive] with u hu t ht
    obtain ⟨hv, hD, hZ⟩ := hu t ht
    change ofLp (stripMap q (u, t) d : Vec3) = ofLp (x.val chordStart d : Vec3) at hv
    change fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t) = 0 at hZ
    refine ⟨hD, ?_⟩
    simp only [hv, hZ, sub_self, norm_zero, zero_add]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  obtain ⟨background, hCompact, hJet⟩ :=
    exists_jetBackground_of_raw_tails G readAxes m T hCert one_pos hEnd
  exact exists_coefficientSection_of_jetBackground G φ readAxes m T (P.data s) δ
    hH hδ background hJet hCompact

/-- The selected datum's literal Hamiltonian supplies the physical
relation for either its height axes or its original empty-stage axes. -/
theorem exists_ordinary_disc_face_coefficient_section_of_hamiltonian
    {δ : ℝ} (hδ : 0 ≤ δ) {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened readAxes),
      Nonempty (CoefficientSection G φ readAxes (ordinaryDiscFaceCore a node hε) T (P.data s) δ) := by
  let m := ordinaryDiscFaceCore a node hε
  obtain ⟨T, _⟩ := exists_stripProductTransport_certified _ (m.straightened_smooth readAxes)
  exact ⟨T, ordinary_disc_face_coefficient_section_of_transport hδ hH a node hε T⟩

/-- At every actual fibre face, attachment coordinate, and positive scale,
the same original geometric centre has the completed coefficient section
at the unchanged ordinary-stage weight. -/
theorem exists_ordinary_disc_face_coefficient_section
    {δ : ℝ} (hw : StageWeight G φ P δ) (hs : HeightStage G s)
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened axes),
      Nonempty (CoefficientSection G φ axes (ordinaryDiscFaceCore a node hε) T (P.data s) δ) :=
  exists_ordinary_disc_face_coefficient_section_of_hamiltonian hw.1.le (P.height s hs) a node hε

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_disc_face_coefficient_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_disc_face_coefficient_section

end JainFirst.Unconditional.DiscNonlinear
