module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMidpointPhysicalInverse

/-! Genuine inverse fibre coordinates on the ordinary part of the
already retained W. We only restrict inside its chosen radius. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "ι" => sphereProductInclusion D

/-- Before every original ordinary face, node and positive scale, there
are common constants comparing genuine fibre-coordinate differences
with the exact W tube's ambient physical differences. The forward map
and its inverse on the image are both controlled. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_fixed_tube_biLipschitz_below
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > (0 : ℝ), r < W.radius ∧ r < r₀ ∧ ∃ C > (0 : ℝ),
      ∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
        (node ε : ℝ) (hε : 0 < ε) (z : Point), z ∈ Floer.closedStrip →
        ∀ v ∈ ball (0 : Fibre) r, ∀ w ∈ ball (0 : Fibre) r,
          let S := ((W.ordinary stage).rows c node ε hε).val.tube
          ‖ι (S.tube (z,w)) - ι (S.tube (z,v))‖ ≤ C * ‖w-v‖ ∧
          ‖w-v‖ ≤ C * ‖ι (S.tube (z,w)) - ι (S.tube (z,v))‖ := by
  classical
  let Q := Σ ss : Finset E, RetainedOrdinaryDiscCarrier P ss
  have hFin (ss : Finset E) : Finite (RetainedOrdinaryDiscCarrier P ss) :=
    finite_retainedOrdinaryDiscCarrier P ss
  have : Finite Q := by dsimp [Q]; infer_instance
  let := Fintype.ofFinite Q
  let a (c : Q) := retainedNativeDiscAxes G φ axes εL c.1
  let base (c : Q) := ordinaryDiscFaceCore c.2.2.2 0 (one_pos : (0 : ℝ) < 1)
  have hData (c : Q) := exists_nativeDiscMidpoint_physical_tube_biLipschitz G φ (a c) (base c)
  choose r hr C hC hLip using hData
  obtain ⟨R,hR,hLe⟩ := exists_finite_retainedDisc_common_radius one_pos r hr
  let ρ := min R (min (W.radius / 2) (r₀ / 2))
  let B := 1 + ∑ c : Q, C c
  have hB : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ c : Q, C c := Finset.sum_nonneg fun c _ ↦ (hC c).le
    linarith
  have hρ₀ : ρ ≤ min (W.radius / 2) (r₀ / 2) := min_le_right _ _
  refine ⟨ρ,lt_min hR (lt_min (half_pos W.radius_pos) (half_pos hr₀)),
    (hρ₀.trans (min_le_left _ _)).trans_lt (half_lt_self W.radius_pos),
    (hρ₀.trans (min_le_right _ _)).trans_lt (half_lt_self hr₀),B,hB,?_⟩
  intro stage c node ε hε z _ v hv w hw'
  let j : Q := ⟨stage,c⟩
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let T := ((W.ordinary stage).frames c).transport node ε hε
  let S := ((W.ordinary stage).rows c node ε hε).val.tube
  have hH := retainedNativeDiscAxes_hamiltonian hw c.1
  have hm : (base j).straightened (a j) o = m.straightened (a j) o :=
    (ordinaryDiscFace_straightened_transport_midpoint c.2.2 hH 0
      (one_pos : (0 : ℝ) < 1)).trans
      (ordinaryDiscFace_straightened_transport_midpoint c.2.2 hH node hε).symm
  have hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ (a j) m T :=
    ((W.ordinary stage).rows c node ε hε).property.2.2.1
  have hρ : ρ ≤ r j := (min_le_left _ _).trans (hLe j)
  obtain ⟨hFw,hIv⟩ := hLip j m hm T δ _ S hTube z v
    (ball_subset_ball hρ hv) w (ball_subset_ball hρ hw')
  have hCj : C j ≤ B := by
    have hs : C j ≤ ∑ c : Q, C c :=
      Finset.single_le_sum (fun c _ ↦ (hC c).le) (Finset.mem_univ j)
    dsimp [B]
    linarith
  exact ⟨hFw.trans (mul_le_mul_of_nonneg_right hCj (norm_nonneg _)),
    hIv.trans (mul_le_mul_of_nonneg_right hCj (norm_nonneg _))⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_fixed_tube_biLipschitz_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_fixed_tube_biLipschitz_below

end JainFirst.Unconditional.DiscNonlinear
