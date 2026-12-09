module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundGeometry
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentityTailTransport
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCompactifiedCoordinate
public import JainFirst.Native.StripAnalysis.StripGaugeCompactification
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! Compose a fixed lift of the side-to-zero ordinary disc with the
literal compactified original insertion, giving its actual strip frame. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage TrineFace
open JainFirst.Native.StripAnalysis (chordInterval_forall_of_ends_and_stripParameter)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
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


local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "m₀" => ((fibreDisc b).mark : ℂ)

/-- Compose supplied fixed disc lifts with the exact insertion coordinate
at the chosen node and scale, keeping the original strip transport
midpoint and producing genuine identity tails. -/
theorem ordinaryDiscFace_transport_of_fixed_disc_lift
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (R : D → ℂ → M₃)
    (hSmooth : ∀ d, ContDiffOn ℝ ∞ (R d) closedDisc)
    (hMark : ∀ d, R d m₀ = 1)
    (hSO : ∀ d z, z ∈ closedDisc → R d z ∈ SO₃)
    (hAct : ∀ d z, z ∈ closedDisc →
      R d z *ᵥ ofLp (ordinaryUnwoundDisc b m₀ d : Vec3) =
        ofLp (ordinaryUnwoundDisc b z d : Vec3))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : StripProductTransport
        (MixedStageCompatibleCoreMap.straightened (ordinaryDiscFaceCore b node hε) readAxes),
      EqOn (stripMap T.matrixMap)
        (fun z d ↦ R d (ordinaryMarkedInsertion b node ε z)) Floer.closedStrip := by
  let U := (ordinaryDiscFaceCore b node hε).straightened readAxes
  obtain ⟨ξ, hξK, hξF, hξE, hξT⟩ := exists_compactified_actual_discCoordinate upper node hε
  let η (q : Sq) := m₀ * ξ q
  have hηK (q : Sq) : η q ∈ closedDisc := by
    have hm : ‖m₀‖ = 1 := by
      simpa only [discBoundary, mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
    change η q ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, show η q = m₀ * ξ q from rfl, norm_mul, hm, one_mul]
    exact mem_closedBall_zero_iff.1 (hξK q)
  have hηF (z : Point) (hz : z ∈ Floer.closedStrip) :
      η (stripParameter z.1, chordParameter z.2) = ordinaryMarkedInsertion b node ε z := by
    unfold η ordinaryMarkedInsertion
    rw [hξF, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  have hU (q : Sq) : U q = ordinaryUnwoundDisc b (η q) := by
    rcases q with ⟨s, t⟩
    refine chordInterval_forall_of_ends_and_stripParameter
      (fun r ↦ U (r,t) = ordinaryUnwoundDisc b (η (r,t))) ?_ ?_ ?_ s
    · rw [show η (chordStart,t) = m₀ by simp only [η, (hξE t).1, mul_one]]
      rw [ordinaryUnwoundDisc_mark]
      exact ordinaryDiscFaceCore_straightened_end hH b node hε false t
    · rw [show η (chordFinish,t) = m₀ by simp only [η, (hξE t).2, mul_one]]
      rw [ordinaryUnwoundDisc_mark]
      exact ordinaryDiscFaceCore_straightened_end hH b node hε true t
    · intro r
      have hz : (r, (t : ℝ)) ∈ Floer.closedStrip := t.property
      have h := ordinaryDiscFace_straightened_eq_fixed_disc b hH node hε hz
      change U (stripParameter r, chordParameter (t : ℝ)) =
        ordinaryUnwoundDisc b (ordinaryMarkedInsertion b node ε (r,(t : ℝ))) at h
      have ht : chordParameter (t : ℝ) = t := Set.projIcc_val zero_le_one t
      have hη : η (stripParameter r, t) =
          ordinaryMarkedInsertion b node ε (r, (t : ℝ)) := by
        change m₀ * ξ (stripParameter r,t) = m₀ * discCoordinate upper node ε (r,t)
        rw [hξF]
      rw [ht] at h
      exact h.trans (congrArg (ordinaryUnwoundDisc b) hη.symm)
  have hMid : U (stripTransportMidpoint, stripTransportMidpoint) = x.val chordStart :=
    ordinaryDiscFace_straightened_transport_midpoint b hH node hε
  let M (d : D) : C(Sq, M₃) :=
    ⟨fun q ↦ R d (η q),
      (hSmooth d).continuousOn.comp_continuous (continuous_const.mul ξ.continuous) hηK⟩
  have hMAct (d : D) (q : Sq) :
      M d q *ᵥ ofLp (stripSphereCoordinate U d
        (stripTransportMidpoint, stripTransportMidpoint) : Vec3) =
        ofLp (stripSphereCoordinate U d q : Vec3) := by
    change R d (η q) *ᵥ ofLp (U (stripTransportMidpoint, stripTransportMidpoint) d : Vec3) =
      ofLp (U q d : Vec3)
    rw [hMid, hU q, ← ordinaryUnwoundDisc_mark b]
    exact hAct d (η q) (hηK q)
  have hMSmooth (d : D) :
      ContDiffOn ℝ ∞ (stripMap (M d)) Floer.closedStrip :=
    ((hSmooth d).comp (ordinaryMarkedInsertion_smooth b node hε)
      (ordinaryMarkedInsertion_mapsTo b node hε)).congr
      (fun z hz ↦ congrArg (R d) (hηF z hz))
  have hMTail (d : D) (positive : Bool) :
      ∃ (p : UnitSphere) (r : ℝ), (if positive then r < 1 else 0 < r) ∧
        ∀ q : Sq, (if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) →
          M d q = 1 ∧ stripSphereCoordinate U d q = p := by
    refine ⟨x.val chordStart d,
      (if positive then (stripParameter (node + 1 / 4) : ℝ)
        else (stripParameter (node - 1 / 4) : ℝ)), ?_, ?_⟩
    · cases positive
      · exact (stripParameter_val_mem_Ioo _).1
      · exact (stripParameter_val_mem_Ioo _).2
    · intro q hq
      have hξ1 : ξ q = 1 := hξT positive q (by cases positive <;> exact hq)
      have hη1 : η q = m₀ := by simp only [η, hξ1, mul_one]
      constructor
      · change R d (η q) = 1
        rw [hη1, hMark]
      · change U q d = x.val chordStart d
        rw [hU, hη1, ordinaryUnwoundDisc_mark]
  let T : StripProductTransport U :=
    ⟨fun d ↦ sphereStripTransport_of_identity_tails (stripSphereCoordinate U d) (M d)
      (fun q ↦ hSO d (η q) (hηK q)) (hMAct d) (hMSmooth d) (hMTail d)⟩
  refine ⟨T, ?_⟩
  intro z hz
  funext d
  change R d (η (stripParameter z.1, chordParameter z.2)) = _
  rw [hηF z hz]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryDiscFace_transport_of_fixed_disc_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryDiscFace_transport_of_fixed_disc_lift

end JainFirst.Unconditional.DiscNonlinear
