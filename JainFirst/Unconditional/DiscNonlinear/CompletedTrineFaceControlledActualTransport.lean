module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledActualTransportCore
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentityTailTransport
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledInsertionMatrix
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! Shape and bounds of the actual local-S certified transport, before
its original insert parameters are selected. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis
open JainFirst.Analysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev controlledDiscRawVector (v : UnitSphere) : Fin 3 → ℝ := ofLp (v : Vec3)
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

local notation "A" => F.data a

/-- A single fixed family of compact rotation fields reads all the
actual selected local-S transport matrices. It does not depend on
a choice of analytic source norm. -/
theorem exists_native_trine_face_transport_field
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov) :
    ∃ P : Fin 3 → ℝ × ℂ → M₃,
      (∀ i, ContDiffOn ℝ ∞ (P i) (Icc (0:ℝ) 1 ×ˢ (closedDisc : Set ℂ))) ∧
      (∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε),
        ∃ T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε)),
          (∀ (i : Fin 3) (p : Point), p ∈ Floer.closedStrip → 1/4 ≤ |p.1 - node| →
            (T.coords i).matrix (stripParameter p.1, chordParameter p.2) = 1) ∧
          ∀ (i : Fin 3),
            EqOn (fun p : Point ↦ (T.coords i).matrix (stripParameter p.1, chordParameter p.2))
              (fun p : Point ↦ P i (p.2,discCoordinate upper node ε p)) Floer.closedStrip) := by
  classical
  choose P hPs hPO hPone hPx using fun i : Fin 3 ↦
    exists_fixed_trine_face_collar_rotation hεL hπ b i
  refine ⟨P, hPs, ?_⟩
  intro node ε hε
  obtain ⟨ξ, hξK, hξF, hξE, hξT⟩ := exists_compactified_actual_discCoordinate upper node hε
  let u := trineSpatialIndexedMap (preglue b node hε)
  let W (i : Fin 3) : C(Square, M₃) :=
    ⟨fun q ↦ P i (q.2,ξ q), (hPs i).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk ξ.continuous)
      (fun q ↦ ⟨q.2.property,hξK q⟩)⟩
  have hRead (i : Fin 3) : EqOn
      (fun p : Point ↦ W i (stripParameter p.1,chordParameter p.2))
      (fun p : Point ↦ P i (p.2,discCoordinate upper node ε p)) Floer.closedStrip := by
    intro p hp
    have ht : (chordParameter p.2 : ℝ) = p.2 := by
      have he : chordParameter p.2 = (⟨p.2,hp⟩ : ChordInterval) := projIcc_of_mem zero_le_one hp
      exact congrArg Subtype.val he
    change P i ((chordParameter p.2 : ℝ), ξ (stripParameter p.1,chordParameter p.2)) =
      P i (p.2,discCoordinate upper node ε p)
    rw [hξF, ht]
  have hSm (i : Fin 3) : ContDiffOn ℝ ∞
      (fun p : Point ↦ W i (stripParameter p.1,chordParameter p.2)) Floer.closedStrip := by
    apply ((hPs i).comp (contDiffOn_snd.prodMk (discCoordinate_contDiffOn upper node hε)) ?_).congr (hRead i)
    intro p hp
    refine ⟨hp, ?_⟩
    rw [closedDisc, mem_closedBall_zero_iff]
    exact discCoordinate_norm_le_one upper node hε hp
  have hXiChord (q : Square) (hq : ξ q = 1) :
      preglue b node hε q = x.val (sideEndpoint upper) := by
    rw [preglue_eq_flow_of_compact_native_marked_disc b node hε ξ hξF hξE, hq,
      fixedNativeMarkedDisc_one, chordFlow_from_side A hσ x upper q.2]
    exact (chord_constant hεL hπ q.2).trans (chord_constant hεL hπ (sideEndpoint upper)).symm
  let m := stripTransportMidpoint
  have hx0 : preglue b node hε (m,m) = x.val (sideEndpoint upper) := by
    apply hXiChord
    have hm : (m : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num [m, stripTransportMidpoint]
    have hS := stripParameter_finiteStripParameter m hm
    rw [congrArg (fun r ↦ ξ (r,m)) hS.symm, hξF]
    exact discCoordinate_eq_one_at_middle_time upper node ε (finiteStripParameter m)
  have hxT (i : Fin 3) (q : Square) :
      W i q *ᵥ controlledDiscRawVector (u (m,m) i) = controlledDiscRawVector (u q i) := by
    change P i (q.2,ξ q) *ᵥ controlledDiscRawVector (TrineReindex.toPi (preglue b node hε (m,m)) i) =
      controlledDiscRawVector (TrineReindex.toPi (preglue b node hε q) i)
    rw [hx0, preglue_eq_flow_of_compact_native_marked_disc b node hε ξ hξF hξE]
    exact hPx i q.2 (ξ q) (hξK q)
  have hTrueTail (i : Fin 3) (side : Bool) :
      ∃ (y : UnitSphere) (r : ℝ), (if side then r < 1 else 0 < r) ∧ ∀ q : Square,
        (if side then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) → W i q = 1 ∧ u q i = y := by
    let r := stripParameter (if side then node + 1/4 else node - 1/4)
    let y := TrineReindex.toPi (x.val (sideEndpoint upper)) i
    refine ⟨y, (r : ℝ), ?_, ?_⟩
    · cases side
      · exact (stripParameter_val_mem_Ioo _).1
      · exact (stripParameter_val_mem_Ioo _).2
    · intro q hq
      have hq' : if side then stripParameter (node + 1/4) ≤ q.1 else
          q.1 ≤ stripParameter (node - 1/4) := by cases side <;> exact hq
      have hSk : ξ q = 1 := hξT side q hq'
      constructor
      · change P i (q.2,ξ q) = 1
        rw [hSk, hPone]
      · change TrineReindex.toPi (preglue b node hε q) i = y
        rw [hXiChord _ hSk]
  let T : StripProductTransport u :=
    ⟨fun i ↦ sphereStripTransport_of_identity_tails (stripSphereCoordinate u i) (W i)
      (fun q ↦ hPO i q.2 (ξ q) (hξK q)) (hxT i) (hSm i) (hTrueTail i)⟩
  refine ⟨T, ?_, ?_⟩
  · intro i p hp hfar
    change W i (stripParameter p.1,chordParameter p.2) = 1
    calc
      _ = P i (p.2,discCoordinate upper node ε p) := hRead i hp
      _ = P i (p.2,1) := by rw [discCoordinate_eq_one_of_far upper node ε hfar]
      _ = 1 := hPone i (⟨p.2,hp⟩ : ChordInterval)
  · exact hRead

/-- The exact chart can use this same chosen transport for every gluing
parameter. Its literal weighted source first jets are uniformly bounded
if the norm controls the marked coordinate's derivative. The statement
does not claim a right inverse or choose either analytic norm. -/
theorem exists_controlled_native_trine_face_transport
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov)
    (w : Bool → ℝ → ℝ → Point → ℝ)
    (hwn : ∀ side node ε p, 0 ≤ w side node ε p)
    (hwu : ∀ side node ε p, w side node ε p ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ (side : Bool) (node ε : ℝ), 0 < ε → ε ≤ 1 → ∀ p ∈ Floer.closedStrip,
      w side node ε p * ‖fderiv ℝ (discCoordinate side node ε) p‖ ≤ B) :
    ∃ C : Fin 3 → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∃ T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε)),
        (∀ (i : Fin 3) (p : Point), p ∈ Floer.closedStrip → 1/4 ≤ |p.1 - node| →
          (T.coords i).matrix (stripParameter p.1, chordParameter p.2) = 1) ∧
        (∀ (i : Fin 3) (p : Point), p ∈ Floer.closedStrip →
          w upper node ε p * ‖fderivWithin ℝ
            (fun z : Point ↦ (T.coords i).matrix (stripParameter z.1, chordParameter z.2)) Floer.closedStrip p‖
            ≤ C i) := by
  classical
  obtain ⟨P, hPs, hTP⟩ := exists_native_trine_face_transport_field hεL hπ b
  choose C hC hCbd using fun i : Fin 3 ↦
    exists_uniform_actual_insert_matrix_derivative (P i) (hPs i) w hwn hwu hB hβ
  refine ⟨C, hC, ?_⟩
  intro node ε hε hε1
  obtain ⟨T, hFar, hRead⟩ := hTP node hε
  refine ⟨T, hFar, ?_⟩
  intro i p hp
  rw [fderivWithin_congr (hRead i) (hRead i hp)]
  exact hCbd i upper node ε hε hε1 p hp

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_controlled_native_trine_face_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_controlled_native_trine_face_transport

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_native_trine_face_transport_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_native_trine_face_transport_field
