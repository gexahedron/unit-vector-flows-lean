module

public import JainFirst.Unconditional.Polygon.Caps.CapPath
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions

/-! Transport the originally chosen full smooth cap path and its inverse
frames, without reselecting a representative. Reversal is on the
existing parameter of that very path, not a newly constructed cap. -/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff

namespace JainFirst.Unconditional.Polygon.Caps

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {σ : SymplecticForm V} {J : AlmostComplexStructure V} {L R : Submodule ℝ V}

section Transport

variable (γ : CapPath σ J L R) (e : V ≃L[ℝ] W)

private theorem chosenCap_conjugate_image (f : V →L[ℝ] V) :
    (L.map e.toLinearMap).map
      (e.toContinuousLinearMap.comp (f.comp e.symm.toContinuousLinearMap)).toLinearMap =
        (L.map f.toLinearMap).map e.toLinearMap := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨z,⟨x,hx,rfl⟩,hy⟩
    refine ⟨f x,⟨x,hx,rfl⟩,?_⟩
    change e (f (e.symm (e x))) = y at hy
    rw [e.symm_apply_apply] at hy
    exact hy
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨e x,⟨x,hx,rfl⟩,?_⟩
    change e (f (e.symm (e x))) = e (f x)
    rw [e.symm_apply_apply]

/-- Conjugate the exact chosen cap's displayed frame and its inverse,
so every original parameter value is preserved under the same symplectic
and complex coordinate assignment. -/
def chosenCapTransport : CapPath (σ.transport e.toLinearEquiv) (J.transport e.toLinearEquiv)
    (L.map e.toLinearMap) (R.map e.toLinearMap) where
  frame s := e.toContinuousLinearMap.comp ((γ.frame s).comp e.symm.toContinuousLinearMap)
  frameInv s := e.toContinuousLinearMap.comp ((γ.frameInv s).comp e.symm.toContinuousLinearMap)
  smooth := contDiff_const.clm_comp (γ.smooth.clm_comp contDiff_const)
  smoothInv := contDiff_const.clm_comp (γ.smoothInv.clm_comp contDiff_const)
  inv_frame s y := by
    change e (γ.frameInv s (e.symm (e (γ.frame s (e.symm y))))) = y
    rw [e.symm_apply_apply,γ.inv_frame,e.apply_symm_apply]
  frame_inv s y := by
    change e (γ.frame s (e.symm (e (γ.frameInv s (e.symm y))))) = y
    rw [e.symm_apply_apply,γ.frame_inv,e.apply_symm_apply]
  complexLinear s y := by
    let J' := J.transport e.toLinearEquiv
    have hJ (w : W) : J' w = e (J (e.symm w)) :=
      AlmostComplexStructure.transport_apply J e.toLinearEquiv w
    change e (γ.frame s (e.symm (J' y))) = J' (e (γ.frame s (e.symm y)))
    simp only [hJ,e.symm_apply_apply,γ.complexLinear]
  left s hs := by
    rw [γ.left s hs]
    apply ContinuousLinearMap.ext
    intro y
    exact e.apply_symm_apply y
  right s hs := by rw [γ.right s hs]
  lagrangian s := by
    rw [chosenCap_conjugate_image]
    exact (γ.lagrangian s).map_transport (e := e.toLinearEquiv)
  map_one := by
    rw [chosenCap_conjugate_image,γ.map_one]

theorem chosenCapTransport_plane (s : ℝ) :
    (chosenCapTransport γ e).plane s = (γ.plane s).map e.toLinearMap :=
  chosenCap_conjugate_image e (γ.frame s)

end Transport

section Reverse

variable (γ : CapPath σ J L R)

private theorem chosenCapReverse_mapInv :
    R.map (γ.frameInv 1).toLinearMap = L := by
  have hId : (γ.frameInv 1).toLinearMap.comp (γ.frame 1).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact γ.inv_frame 1 y
  calc
    _ = (L.map (γ.frame 1).toLinearMap).map (γ.frameInv 1).toLinearMap :=
      congrArg (fun Q : Submodule ℝ V ↦ Q.map (γ.frameInv 1).toLinearMap) γ.map_one.symm
    _ = _ := by rw [← Submodule.map_comp,hId,Submodule.map_id]

private theorem chosenCapReverse_mapFrame (s : ℝ) :
    R.map ((γ.frame (-s)).comp (γ.frameInv 1)).toLinearMap = γ.plane (-s) := by
  change R.map ((γ.frame (-s)).toLinearMap.comp (γ.frameInv 1).toLinearMap) = _
  calc
    _ = (R.map (γ.frameInv 1).toLinearMap).map (γ.frame (-s)).toLinearMap :=
      Submodule.map_comp _ _ _
    _ = L.map (γ.frame (-s)).toLinearMap :=
      congrArg (fun Q : Submodule ℝ V ↦ Q.map (γ.frame (-s)).toLinearMap) (chosenCapReverse_mapInv γ)
    _ = γ.plane (-s) := rfl

/-- Reverse exactly the chosen path, including its complete frame values,
as required at the actual outgoing end. This is the same sampled plane
as at the original parameter `-s`, not merely the same endpoints. -/
def chosenCapReverse : CapPath σ J R L where
  frame s := (γ.frame (-s)).comp (γ.frameInv 1)
  frameInv s := (γ.frame 1).comp (γ.frameInv (-s))
  smooth := (γ.smooth.comp contDiff_neg).clm_comp contDiff_const
  smoothInv := contDiff_const.clm_comp (γ.smoothInv.comp contDiff_neg)
  inv_frame s y := by
    simp only [ContinuousLinearMap.comp_apply,γ.inv_frame,γ.frame_inv]
  frame_inv s y := by
    simp only [ContinuousLinearMap.comp_apply,γ.inv_frame,γ.frame_inv]
  complexLinear s y := by
    have hInv (x : V) : γ.frameInv 1 (J x) = J (γ.frameInv 1 x) := by
      apply γ.frame_injective 1
      rw [γ.frame_inv,γ.complexLinear,γ.frame_inv]
    simp only [ContinuousLinearMap.comp_apply,hInv,γ.complexLinear]
  left s hs := by
    rw [γ.right (-s) (by linarith)]
    apply ContinuousLinearMap.ext
    intro y
    exact γ.frame_inv 1 y
  right s hs := by
    rw [γ.left (-s) (by linarith),γ.left (-(1 : ℝ)) le_rfl]
  lagrangian s := by
    rw [chosenCapReverse_mapFrame γ]
    exact γ.plane_isLagrangian (-s)
  map_one := by
    rw [chosenCapReverse_mapFrame γ,γ.plane_of_le (-1) le_rfl]

theorem chosenCapReverse_plane (s : ℝ) :
    (chosenCapReverse γ).plane s = γ.plane (-s) :=
  chosenCapReverse_mapFrame γ s

end Reverse

end JainFirst.Unconditional.Polygon.Caps

/-- info: 'JainFirst.Unconditional.Polygon.Caps.chosenCapTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chosenCapTransport

/-- info: 'JainFirst.Unconditional.Polygon.Caps.chosenCapTransport_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chosenCapTransport_plane

/-- info: 'JainFirst.Unconditional.Polygon.Caps.chosenCapReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chosenCapReverse

/-- info: 'JainFirst.Unconditional.Polygon.Caps.chosenCapReverse_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.chosenCapReverse_plane
