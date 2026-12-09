module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalAlgebra
public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# The literal reversed tube frame is the actual spatial rotation

The selected pair has the original height Hamiltonian. Consequently the
actual inverse flow cancels the same height derivative in the construction
of the geometric central frame.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "w" => heightGraphStripStraightenedMap G X Y φ u
local notation "pair₀" => roundGraphHeightPairData G φ X Y
local notation "hSymp" => (sphereProductForm_isSymplectic D)

/-- The actual centre and its inverse tube frame after untwisting are,
respectively, the true spatial strip point and the checked rotation frame. -/
theorem roundGraph_undoHamiltonian_centre_frame
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hH : A.hamiltonian = (pair₀).hamiltonian)
    (hK : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    {z : Point} (hz : z ∈ closedStrip) :
    let q : Square := (stripParameter z.1, chordParameter z.2)
    let U := S.undoHamiltonian A (hSymp).isNondegenerate
    U.tube (z, 0) = w q ∧
      ∀ a : Fibre, (U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a = T.tangentFromModel q a := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  let U := S.undoHamiltonian A (hSymp).isNondegenerate
  have ht : (q.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hFlow (s t : ℝ) (p : P) : chordFlow A s t p = chordFlow pair₀ s t p := by
    unfold chordFlow chordVectorField
    rw [hH]
  have hP : S.tube (z, 0) = u.map q := by
    have h := (S.compactTube_pullback z (0 : Fibre)).symm
    change S.tube (z, 0) = S.compactTube (q, 0) at h
    rw [h, hK, roundGraphSpatialCompactTube_zero G φ u T]
  have hU : U.tube (z, 0) = w q := by
    rw [S.undoHamiltonian_tube A (hSymp).isNondegenerate hz, hP, hFlow, ← ht, heightGraphStripStraightenedMap_apply]
  refine ⟨hU, fun a ↦ ?_⟩
  let e : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport A (hSymp).isNondegenerate
    (U.tube (z, 0)) (q.2 : ℝ)
  have hF : (S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm a =
      roundGraphSpatialCentreFrame G φ u T q a := by
    have h := DFunLike.congr_fun (roundGraphSpatialTube_frame_symm_zero G φ u T S hK z) a
    rw [ContinuousLinearEquiv.trans_apply] at h
    exact h.trans (eq_of_heq (heq_tangentSpaceCast hP.symm (roundGraphSpatialCentreFrame G φ u T q a)))
  have hFe : e ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a) =
      roundGraphSpatialCentreFrame G φ u T q a := by
    change e (e.symm ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm a)) = _
    exact (e.apply_symm_apply _).trans hF
  have hFlow' : chordFlow A 0 (q.2 : ℝ) = TiltedTorus.productRotation
      (fun d : D ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) (q.2 : ℝ)) := by
    funext p
    rw [hFlow,
      chordFlow_eq_productRotation_of_height pair₀ _ (roundGraphHeightPairData_vectorField G φ X Y),
      sub_zero]
  have hF' : e (T.tangentFromModel q a) = roundGraphSpatialCentreFrame G φ u T q a := by
    have h := chordFlowTangentTransport_apply A (hSymp).isNondegenerate (U.tube (z, 0)) (q.2 : ℝ)
      (T.tangentFromModel q a)
    change e (T.tangentFromModel q a) =
      (mfderiv Iₛ Iₛ (chordFlow A 0 (q.2 : ℝ)) (U.tube (z, 0)) (T.tangentFromModel q a) : Fibre) at h
    erw [hU, hFlow'] at h
    exact h.trans (roundGraphSpatialCentreFrame_apply G φ u T q a).symm
  exact e.injective (hFe.trans hF'.symm)

end JainFirst.Floer.V4

