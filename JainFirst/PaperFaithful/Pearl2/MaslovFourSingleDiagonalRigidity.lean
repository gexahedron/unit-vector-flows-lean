module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourSingleDiagonalComp
public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.J0TriangleProjectiveIsolation
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.TrineRotatedDiscs

/-! A one-diagonal boundary factors through the literal rotated round disc. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped MatrixGroups Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem projective_rotation_of_comparison (u : TrineHolomorphicDisc)
    (source target : Circle) (g : PGL(2, ℂ))
    (hg : ∀ i, g • explicit.sphereFactor i source = u.sphereFactor i target) :
    ∃ R : TriangleRotationGroup, g = ProjectiveSpecialLinearGroup.toPGL R.val := by
  let p : triangle := ⟨explicit.round source, explicit.boundary source source.property⟩
  let q : triangle := ⟨u.round target, u.boundary target target.property⟩
  obtain ⟨R, hR⟩ := exists_triangleProjectiveRotationPoint_eq p q
  have hrot : ∀ i, R.val • explicit.sphereFactor i source = u.sphereFactor i target := by
    have he := congrArg (fun r : triangle ↦ triangleCoordinates r.val) hR
    change triangleCoordinates (triangleProjectiveRotation R p.val) = triangleCoordinates q.val at he
    rw [triangleProjectiveRotation_coordinates, triangleCoordinates_apply, triangleCoordinates_apply] at he
    change R.val • riemannTrineToRound.symm (riemannTrineToRound (explicit source)) =
      riemannTrineToRound.symm (riemannTrineToRound (u target)) at he
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at he
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.1) he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.2) he
  refine ⟨R, pgl_eq_of_smul_triple (explicit_sphereFactors_injective source.coe_ne_zero) (fun i ↦ ?_)⟩
  rw [hg, ProjectiveSpecialLinearGroup.toPGL_smul, hrot]

private theorem unitary_of_rotation (R : TriangleRotationGroup) (g : PGL(2, ℂ))
    (hg : g = ProjectiveSpecialLinearGroup.toPGL R.val) :
    ∃ G : GL (Fin 2) ℂ, g = ProjGenLinGroup.mk G ∧ (G⁻¹ : GL (Fin 2) ℂ).val = star G.val := by
  obtain ⟨U, hU⟩ := R.property
  let G := SpecialLinearGroup.toGL (specialUnitaryGroup.toSL U)
  refine ⟨G, ?_, ?_⟩
  · rw [hg, ← hU]
    rfl
  · change (↑(SpecialLinearGroup.toGL (specialUnitaryGroup.toSL U))⁻¹ :
      Matrix (Fin 2) (Fin 2) ℂ) = star (U : Matrix (Fin 2) (Fin 2) ℂ)
    rw [← map_inv, ← map_inv, ← Matrix.star_eq_inv]
    rfl

/-- If only the zero diagonal can collide, the actual boundary has the
same physical image as a round Maslov-two model after its Blaschke parameter. -/
theorem single_diagonal_boundary_factors (u : TrineHolomorphicDisc)
    (havoid : ∀ i : Fin 3, i ≠ 0 → u.diagonalPoints i = ∅) :
    ∃ R : TriangleRotationGroup, ∀ w : Circle,
      u.round w = (triangleRotatedReference 0 R).map.val (u.diagonalBlaschke 0 w) := by
  obtain ⟨g, hmap, hg⟩ := u.exists_holomorphic_comparison_of_single_diagonal havoid
  let source (w : Circle) : Circle := ⟨u.diagonalBlaschke 0 w,
    mem_sphere_zero_iff_norm.2 (u.diagonalBlaschke_norm_eq_one 0 w.norm_coe)⟩
  have hmaps (w : Circle) : ∀ i, g w • explicit.sphereFactor i (source w) = u.sphereFactor i w := by
    refine hmap w (sphere_subset_closedBall w.property) ?_
    intro h
    exact (mem_ball_zero_iff.1 h.1).ne w.norm_coe
  have hConstant : EqOn g (fun _ ↦ g 1) (closedBall 0 1) := by
    apply eqOn_const_projective_of_unitary_boundary g hg
    intro w hw
    let v : Circle := ⟨w, hw⟩
    obtain ⟨R, hR⟩ := projective_rotation_of_comparison u (source v) v (g w) (hmaps v)
    exact unitary_of_rotation R (g w) hR
  obtain ⟨R, hR⟩ := projective_rotation_of_comparison u (source 1) 1 (g 1) (hmaps 1)
  refine ⟨R, fun w ↦ ?_⟩
  have h := hmaps w
  rw [hConstant (sphere_subset_closedBall w.property), hR] at h
  simp only [ProjectiveSpecialLinearGroup.toPGL_smul] at h
  have he : R.val • explicit (source w) = u w := Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  rw [triangleRotatedReference_apply, Incidence.triangleProjectiveRotation_riemann]
  exact congrArg riemannTrineToRound he.symm

end JainFirst.TrineHolomorphicDisc
