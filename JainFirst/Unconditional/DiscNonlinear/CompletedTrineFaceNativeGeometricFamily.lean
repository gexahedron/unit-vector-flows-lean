module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePrescribedTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreTuple
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceFixedMidpoint

/-! An actual common physical radius cap for native local-S tubes before
the side, original face, node, selected scale or certified frame. Every
smaller prescribed positive radius can be used by a shared family. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "FibreModel" => TrineArcFibre

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators}

/-- Choose one common native tube cap before side, original face, node,
positive scale, end weight and actual transport. Every smaller prescribed
positive radius realizes the actual tube, including when chosen jointly
with the ordinary-family cap. -/
theorem exists_original_trine_geometric_tube_family_below_cap
    (hεL : 0 < εL) (hπ : εL < Real.pi) :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
        ∀ (r : ℝ), 0 < r → r ≤ cap → ∀ (upper : Bool)
          (maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ)
          (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
          (δ : ℝ) (_hδ : 0 ≤ δ)
          (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε))),
          let f := preglue b node hε
          let planes := trineSpatialPlanes f T (preglue_edges b node hε)
          ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ planes,
              S.radius = r ∧ S.compactTube = trineSpatialCompactTube f T ∧ S.map 0 = f ∧
              (∀ b' t, S.map b' (chordStart,t) = x.val t ∧ S.map b' (chordFinish,t) = x.val t) ∧
              (∀ d ∈ S.region, ∀ (side : Bool) (s : ℝ)
                (v : TangentSpace I₃ (stripMap (S.map d) (s,if side then 1 else 0))),
                S.frame d (s,if side then 1 else 0) v ∈ planes side s ↔
                  (trineArcBrane side).TangentAt (stripMap (S.map d) (s,if side then 1 else 0)) v) ∧
              (∀ d ∈ S.region, ∀ w ∈ Floer.closedStrip,
                ∀ v : TangentSpace I₃ (stripMap (S.map d) w),
                  ‖S.frame d w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map d) w) v‖ ∧
                  ‖tangentSpaceCastModel I₃ (stripMap (S.map d) w) v‖ ≤ C * ‖S.frame d w v‖) := by
  obtain ⟨rG,C,hrG,hC,hGeometry⟩ :=
    exists_trineSpatialCompactTube_uniform_radius_of_midpoint (x.val chordStart)
  refine ⟨rG,C,hrG,hC,?_⟩
  intro r hr hrc upper maslov b node ε hε δ hδ T
  have hG : ball (0:FibreModel) r ⊆ ball 0 rG := ball_subset_ball hrc
  let f := preglue b node hε
  have hm := preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε
  obtain ⟨hInj,e,he,hFrame⟩ := hGeometry f hm T
  let e' (q : ChordInterval × ChordInterval) (v : FibreModel) (hv : v ∈ ball (0:FibreModel) r) :
      FibreModel ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q,v)) :=
    e q v (hG hv)
  obtain ⟨S,hSR,hS,hCentre,hEnds,hTrace,hNorm⟩ :=
    exists_completedTrineFaceTube_at_prescribed_radius f (preglue_smooth b node hε)
      (preglue_edges b node hε) T δ hδ r C hr (fun q ↦ (hInj q).mono hG) e'
      (fun q v hv ↦ he q v (hG hv)) (fun q v hv w ↦ hFrame q v (hG hv) w)
  refine ⟨S,hSR,hS,hCentre,?_,hTrace,hNorm⟩
  intro b' t
  exact ⟨(hEnds b' t).1.trans (preglue_end b node hε false t),
    (hEnds b' t).2.trans (preglue_end b node hε true t)⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_original_trine_geometric_tube_family_below_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_original_trine_geometric_tube_family_below_cap
