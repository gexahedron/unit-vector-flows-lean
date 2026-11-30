module

public import JainFirst.J0ProjectiveMatrixRigidity
public import JainFirst.J0ActionFields
public import JainFirst.J0TriangleRotations
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import all JainFirst.J0TriangleRotations
import all JainFirst.Floer.Triangle
import all JainFirst.J0ActionFields
import all TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Projective comparison and marked triangle rigidity

A projective comparison with holomorphic conjugation coefficients is constant:
its boundary values are physical rotations. If its boundary evaluation agrees
with that of the explicit disc, three-point rigidity forces the comparison to
be the identity. The holomorphic comparison is an explicit premise here.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Matrix Metric Set TauCeti
open scoped BigOperators Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem pgl_eq_of_smul_triple {b : Fin 3 → OnePoint ℂ}
    (hb : Injective b) {g h : PGL(2, ℂ)} (he : ∀ i, g • b i = h • b i) : g = h := by
  apply ProjGenLinGroup.eq_of_forall_smul_eq (S := range b)
  · rintro _ ⟨i, rfl⟩
    exact he i
  · simpa using hb.encard_range.ge

private theorem explicit_sphereFactors_injective {z : ℂ} (hz : z ≠ 0) :
    Injective (fun i ↦ TrineHolomorphicDisc.explicit.sphereFactor i z) := by
  have h12 : (trineDisc z).2.1 ≠ (trineDisc z).2.2 :=
    fun he ↦ hz ((trineDisc_finite_eq_iff z).1 he)
  obtain ⟨h01, h02⟩ := trineDisc_avoids_other_diagonals z
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp_all [TrineHolomorphicDisc.sphereFactor, TrineHolomorphicDisc.explicit]

/-- A Möbius transformation carrying one ordered trine to another has a unitary
representative. The proof uses the free physical rotation action and three-point rigidity. -/
theorem unitary_lift_of_triangle_comparison (u : TrineHolomorphicDisc) (w : Circle)
    (g : PGL(2, ℂ))
    (hg : ∀ i, g • TrineHolomorphicDisc.explicit.sphereFactor i w = u.sphereFactor i w) :
    ∃ G : GL (Fin 2) ℂ, g = ProjGenLinGroup.mk G ∧
      (G⁻¹ : GL (Fin 2) ℂ).val = star G.val := by
  let p : Floer.triangle := ⟨TrineHolomorphicDisc.explicit.round w,
    TrineHolomorphicDisc.explicit.boundary w w.property⟩
  let q : Floer.triangle := ⟨u.round w, u.boundary w w.property⟩
  obtain ⟨R, hR⟩ := Floer.exists_triangleProjectiveRotationPoint_eq p q
  obtain ⟨U, hU⟩ := R.property
  let G := SpecialLinearGroup.toGL (specialUnitaryGroup.toSL U)
  have hrot : ∀ i, R.val • TrineHolomorphicDisc.explicit.sphereFactor i w =
      u.sphereFactor i w := by
    have he := congrArg (fun r : Floer.triangle ↦ Floer.triangleCoordinates r.val) hR
    change Floer.triangleCoordinates (Floer.triangleProjectiveRotation R p.val) =
      Floer.triangleCoordinates q.val at he
    rw [Floer.triangleProjectiveRotation_coordinates, Floer.triangleCoordinates_apply,
      Floer.triangleCoordinates_apply] at he
    change R.val • riemannTrineToRound.symm
        (riemannTrineToRound (TrineHolomorphicDisc.explicit w)) =
      riemannTrineToRound.symm (riemannTrineToRound (u w)) at he
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at he
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.1) he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.2) he
  have hG : ProjGenLinGroup.mk G = ProjectiveSpecialLinearGroup.toPGL R.val := by
    rw [← hU]
    rfl
  refine ⟨G, pgl_eq_of_smul_triple (explicit_sphereFactors_injective w.coe_ne_zero)
    (fun i ↦ ?_), ?_⟩
  · rw [hg, hG, ProjectiveSpecialLinearGroup.toPGL_smul, hrot]
  · change (↑(SpecialLinearGroup.toGL (specialUnitaryGroup.toSL U))⁻¹ :
      Matrix (Fin 2) (Fin 2) ℂ) = star (U : Matrix (Fin 2) (Fin 2) ℂ)
    rw [← map_inv, ← map_inv, ← Matrix.star_eq_inv]
    rfl

/-- A projective comparison from the explicit disc is constant if its conjugation
coefficients are holomorphic on the disc and continuous up to the boundary. -/
theorem TrineHolomorphicDisc.comparison_constant (u : TrineHolomorphicDisc)
    (g : ℂ → PGL(2, ℂ))
    (hmap : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ i,
      g z • TrineHolomorphicDisc.explicit.sphereFactor i z = u.sphereFactor i z)
    (hg : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
      (fun z ↦ ProjGenLinGroup.innerAut (g z) A i j) (ball 0 1)) :
    EqOn g (fun _ ↦ g 1) (closedBall 0 1) := by
  apply eqOn_const_projective_of_unitary_boundary g hg
  intro w hw
  exact unitary_lift_of_triangle_comparison u ⟨w, hw⟩
    (g w) (hmap w (sphere_subset_closedBall hw) (by
      have hn := mem_sphere_zero_iff_norm.1 hw
      exact fun he ↦ by simp [he] at hn))

/-- One boundary evaluation determines a triangle disc admitting a holomorphic
projective comparison with the explicit disc. Agreement includes the collision point. -/
theorem TrineHolomorphicDisc.eqOn_explicit_of_holomorphic_comparison
    (u : TrineHolomorphicDisc) (g : ℂ → PGL(2, ℂ))
    (hmap : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ i,
      g z • TrineHolomorphicDisc.explicit.sphereFactor i z = u.sphereFactor i z)
    (hg : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
      (fun z ↦ ProjGenLinGroup.innerAut (g z) A i j) (ball 0 1))
    (heval : u 1 = TrineHolomorphicDisc.explicit 1) :
    EqOn u TrineHolomorphicDisc.explicit (closedBall 0 1) := by
  have hconst := u.comparison_constant g hmap hg
  have hg1 : g 1 = 1 := by
    apply pgl_eq_of_smul_triple (explicit_sphereFactors_injective
      (z := (1 : ℂ)) (by norm_num))
    intro i
    rw [one_smul, hmap 1 (by simp) (by norm_num)]
    exact congrArg (fun t : RiemannTrineProduct ↦ ![t.1, t.2.1, t.2.2] i) heval
  have he : EqOn u TrineHolomorphicDisc.explicit (ball (0 : ℂ) 1 \ {0}) := by
    intro z hz
    have hm := hmap z (ball_subset_closedBall hz.1) hz.2
    rw [hconst (ball_subset_closedBall hz.1), hg1] at hm
    simp only [one_smul] at hm
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)
  apply he.of_subset_closure u.continuousOn
    TrineHolomorphicDisc.explicit.continuousOn (sdiff_subset.trans ball_subset_closedBall)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  apply closure_minimal _ isClosed_closure
  intro z hz
  have hz' : z ∈ closure ({(0 : ℂ)}ᶜ : Set ℂ) := by
    rw [closure_compl_singleton]
    trivial
  exact isOpen_ball.inter_closure ⟨hz, hz'⟩

end JainFirst
