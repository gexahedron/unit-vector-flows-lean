module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceFixedMarkedFrame
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCompactifiedCoordinate
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralFlowMatrix
import Mathlib.Tactic.Ring

/-! Construct the actual certified local-S strip transport by one fixed
marked-disc lift and the exact two-time Hamiltonian. Unlike a fresh
compact-square subdivision at each ε, the frame was constructed before
any gluing parameter. Both native tails are literally the identity. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev conjugatedDiscRawVector (v : UnitSphere) : Fin 3 → ℝ := ofLp (v : Vec3)
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

local notation "A" => F.data a

/-- Flow of the actual normalized representative, on the same compact
square and with exact full-chord values on its ends. -/
theorem preglue_eq_flow_of_compact_native_marked_disc
    (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ξ : C(Square, ℂ))
    (hξ : ∀ s : ℝ, ∀ t : ChordInterval, ξ (stripParameter s,t) = discCoordinate upper node ε (s,t))
    (hEnds : ∀ t : ChordInterval, ξ (chordStart,t) = 1 ∧ ξ (chordFinish,t) = 1)
    (q : Square) :
    preglue b node hε q = chordFlow A (sideTime upper) q.2 (fixedNativeMarkedDisc b (ξ q)) := by
  obtain ⟨s,t⟩ := q
  rw [← stripEndHomeomorph.apply_symm_apply s]
  generalize stripEndHomeomorph.symm s = a₀
  induction a₀ using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot, (hEnds t).1, fixedNativeMarkedDisc_one]
    exact (preglue_end b node hε false t).trans (chordFlow_from_side A hσ x upper t).symm
  | top =>
    rw [stripEndHomeomorph_top, (hEnds t).2, fixedNativeMarkedDisc_one]
    exact (preglue_end b node hε true t).trans (chordFlow_from_side A hσ x upper t).symm
  | coe s =>
    rw [stripEndHomeomorph_coe, hξ]
    have hp : (s,(t : ℝ)) ∈ Floer.closedStrip := t.property
    have hRead : stripMap (preglue b node hε) (s, (t : ℝ)) = preglue b node hε (stripParameter s,t) := by
      simp only [stripMap, projIcc_of_mem zero_le_one t.property, Subtype.coe_eta]
    have hRev := fibrePreglue_reverseFlow hσ b node hε hp
    change chordFlow A (t : ℝ) (sideTime upper)
      (stripMap (preglue b node hε) (s,(t : ℝ))) = fixedNativeMarkedDisc b (discCoordinate upper node ε (s,t))
      at hRev
    have hForward := congrArg (chordFlow A (sideTime upper) (t : ℝ)) hRev
    rw [chordFlow_trans A hσ, chordFlow_self, hRead] at hForward
    exact hForward

/-- The family of exact controlled transport matrices before reading the
single actual gluing source. The logarithmic versus sum metric issue is
not decided by this smooth algebraic comparison. -/
theorem exists_fixed_trine_face_collar_rotation
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov) (i : Fin 3) :
    ∃ P : ℝ × ℂ → M₃, ContDiffOn ℝ ∞ P (Icc (0:ℝ) 1 ×ˢ (closedDisc : Set ℂ)) ∧
      (∀ t (z : ℂ), z ∈ closedDisc → P (t,z) ∈ SO₃) ∧
      (∀ t : ChordInterval, P (t,1) = 1) ∧
      (∀ (t : ChordInterval) z, z ∈ closedDisc →
        P (t,z) *ᵥ conjugatedDiscRawVector (TrineReindex.toPi (x.val (sideEndpoint upper)) i) =
          conjugatedDiscRawVector (TrineReindex.toPi (chordFlow A (sideTime upper) t (fixedNativeMarkedDisc b z)) i)) := by
  obtain ⟨R, hR, hRSO, hRx, hRone⟩ := exists_actual_fixed_native_disc_frame b i
  let Q (t : ℝ) := localFaceFlowMatrix εL t i
  let t₀ := sideTime upper
  let P (p : ℝ × ℂ) := Q (p.1 - t₀) * R p.2 * Q (t₀ - p.1)
  have hQ : ContDiff ℝ ∞ Q := contDiff_localFaceFlowMatrix εL i
  have hProj : MapsTo (Prod.snd : ℝ × ℂ → ℂ) (Icc (0:ℝ) 1 ×ˢ (closedDisc : Set ℂ)) closedDisc :=
    fun _ hp ↦ hp.2
  have hR' : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ R p.2) (Icc (0:ℝ) 1 ×ˢ (closedDisc : Set ℂ)) :=
    hR.comp contDiff_snd.contDiffOn hProj
  have hP : ContDiffOn ℝ ∞ P (Icc (0:ℝ) 1 ×ˢ (closedDisc : Set ℂ)) :=
    ((hQ.comp (contDiff_fst.sub contDiff_const)).contDiffOn.mul hR').mul
      ((hQ.comp (contDiff_const.sub contDiff_fst)).contDiffOn)
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro t z hz
    exact (SO₃).mul_mem
      ((SO₃).mul_mem (localFaceFlowMatrix_SO ..) (hRSO z hz))
      (localFaceFlowMatrix_SO ..)
  · intro t
    change Q ((t:ℝ) - t₀) * R 1 * Q (t₀ - (t:ℝ)) = 1
    rw [hRone, mul_one, show t₀ - (t:ℝ) = -((t:ℝ) - t₀) by ring]
    exact localFaceFlowMatrix_mul_neg εL ((t:ℝ) - t₀) i
  · intro t z hz
    have hxt : x.val t = x.val (sideEndpoint upper) :=
      (chord_constant hεL hπ t).trans (chord_constant hεL hπ (sideEndpoint upper)).symm
    have hBack : chordFlow A t (sideTime upper) (x.val (sideEndpoint upper)) =
        x.val (sideEndpoint upper) := by
      calc
        _ = chordFlow A t (sideTime upper) (x.val t) :=
          congrArg (chordFlow A t (sideTime upper)) hxt.symm
        _ = _ := by rw [← chordFlow_from_side A hσ x upper t, chordFlow_trans A hσ, chordFlow_self]
    have hQx := (localFaceFlowMatrix_act F a t (sideTime upper) (x.val (sideEndpoint upper)) i).symm
    rw [hBack] at hQx
    change (Q ((t:ℝ) - t₀) * R z * Q (t₀ - (t:ℝ))) *ᵥ conjugatedDiscRawVector (TrineReindex.toPi (x.val (sideEndpoint upper)) i) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQx, hRx z hz]
    exact (localFaceFlowMatrix_act F a (sideTime upper) t (fixedNativeMarkedDisc b z) i).symm

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_fixed_trine_face_collar_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_fixed_trine_face_collar_rotation

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_eq_flow_of_compact_native_marked_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_eq_flow_of_compact_native_marked_disc
