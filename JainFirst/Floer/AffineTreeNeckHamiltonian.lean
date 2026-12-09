module

public import JainFirst.Floer.AffineNeckHamiltonian
public import JainFirst.NativeInterface.V2.AffineTreeDilation
public import JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! The same transverse Hamiltonian agrees under the actual relative gauges along every sewn tree edge. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.UnaryStrip MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The first finite mark in the common-output affine frame. -/
def affineFirstInput (v : Fin (T.edges + 1)) : Fin (T.arity v) :=
  ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (hT.1 v)⟩

/-- The actual relative gauge aligns the two marked neck domains for an
original sewn edge, including a partially sewn fibre. -/
theorem affineContract_neck_marks (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) (i : Fin 2) :
    let g := (T.affineContract hT p hp).gauge
    let f := (g e.succ).trans (g (T.parent e)).symm
    f.toFun ((affineNeckDomain (T.domain e.succ) (T.affineFirstInput hT e.succ)).puncture i) =
      (affineNeckDomain (T.domain (T.parent e)) (T.slot e)).puncture i := by
  let g := (T.affineContract hT p hp).gauge
  let f := (g e.succ).trans (g (T.parent e)).symm
  let C := T.domain e.succ
  let D := T.domain (T.parent e)
  let a := T.affineFirstInput hT e.succ
  let j := T.slot e
  let s := T.edgeDilation hT p.1 e
  let hs := edgeDilation_pos T hT p.1 hp e he
  let B := BoundaryAffine.between s (finiteCoordinate C a) (finiteCoordinate D j) hs
  have hf : EqOn f.toFun ((outputFrame D).invFun ∘ B.gauge.toFun ∘ (outputFrame C).toFun) closedDisc :=
    T.affineContract_relative_dilation hT p hp e he
  change f.toFun ((affineNeckDomain C a).puncture i) = (affineNeckDomain D j).puncture i
  fin_cases i
  · change f.toFun ((affineNeckDomain C a).puncture 0) = (affineNeckDomain D j).puncture 0
    simp only [affineNeckDomain_output]
    rw [hf (sphere_subset_closedBall (C.puncture_mem_discBoundary 0))]
    rw [Function.comp_apply, Function.comp_apply, outputFrame_output, BoundaryAffine.gauge_one,
      ← outputFrame_output D]
    exact (outputFrame D).inverse.1 (sphere_subset_closedBall (D.puncture_mem_discBoundary 0))
  · change f.toFun ((affineNeckDomain C a).puncture 1) = (affineNeckDomain D j).puncture 1
    simp only [affineNeckDomain_input]
    rw [hf (sphere_subset_closedBall (C.puncture_mem_discBoundary a.succ))]
    rw [Function.comp_apply, Function.comp_apply, outputFrame_input, BoundaryAffine.gauge_real,
      show B.apply (finiteCoordinate C a) = finiteCoordinate D j by
        unfold B
        rw [BoundaryAffine.between_apply, sub_self, mul_zero, add_zero], ← outputFrame_input D j]
    exact (outputFrame D).inverse.1 (sphere_subset_closedBall (D.puncture_mem_discBoundary j.succ))

/-- Under the actual relative gauge of a sewn original edge, the root nodal
form pulls back to the child outgoing form for the same strip Hamiltonian. -/
theorem affineContract_neckCovector {M : Type} (H : ℝ × M → ℝ)
    (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i) (e : Fin T.edges) (he : 0 < p.1 e)
    {z : ℂ} (hz : z ∈ (affineNeckDomain (T.domain e.succ) (T.affineFirstInput hT e.succ)).surface)
    (x : M) (v : ℂ) :
    let g := (T.affineContract hT p hp).gauge
    let f := (g e.succ).trans (g (T.parent e)).symm
    affineNeckCovector H (T.domain (T.parent e)) (T.slot e) (f.toFun z) x
      (fderivWithin ℝ f.toFun closedDisc z v) =
      affineNeckCovector H (T.domain e.succ) (T.affineFirstInput hT e.succ) z x v := by
  dsimp only
  let g := (T.affineContract hT p hp).gauge
  let f := (g e.succ).trans (g (T.parent e)).symm
  have hT' := unaryTime_automorphism _ _ f (T.affineContract_neck_marks hT p hp e he) hz
  have hD := unaryTime_differential_automorphism _ _ f (T.affineContract_neck_marks hT p hp e he) hz v
  change affineNeckCovector H (T.domain (T.parent e)) (T.slot e) (f.toFun z) x
    (fderivWithin ℝ f.toFun closedDisc z v) = _
  simp only [affineNeckCovector, affineNeckTime, smul_apply]
  rw [hT', hD]

/-- Expressing both neck covectors in the actual common fibre coordinates
gives equality on its whole punctured surface. -/
theorem affineContract_neckCovector_on_fibre {M : Type} (H : ℝ × M → ℝ)
    (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i) (e : Fin T.edges) (he : 0 < p.1 e) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let G := A.gauge (T.parent e)
    let F := A.gauge e.succ
    ∀ y ∈ (U.domain (A.contraction.vertex e.succ)).surface, ∀ (x : M) (v : ℂ),
    affineNeckCovector H (T.domain (T.parent e)) (T.slot e) (G.invFun y) x
      (fderivWithin ℝ G.invFun closedDisc y v) =
      affineNeckCovector H (T.domain e.succ) (T.affineFirstInput hT e.succ) (F.invFun y) x
        (fderivWithin ℝ F.invFun closedDisc y v) := by
  intro A U G F y hy x v
  have hChild : F.invFun y ∈ (T.domain e.succ).surface := T.affineContract_inverse_maps_surface hT p hp e.succ hy
  have hNeck := surface_subset_affineNeck (T.domain e.succ) (T.affineFirstInput hT e.succ) hChild
  have h := T.affineContract_neckCovector hT H p hp e he hNeck x (fderivWithin ℝ F.invFun closedDisc y v)
  change affineNeckCovector H (T.domain (T.parent e)) (T.slot e) ((F.trans G.symm).toFun (F.invFun y)) x
    (fderivWithin ℝ (F.trans G.symm).toFun closedDisc (F.invFun y)
      (fderivWithin ℝ F.invFun closedDisc y v)) = _ at h
  rwa [on_image_transition hy.1, on_image_transition_derivative F G hy.1 v] at h

end JainFirst.NativeInterface.V2.DomainTree
