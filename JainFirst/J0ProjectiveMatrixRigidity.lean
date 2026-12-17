module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLineBoundary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Rigidity of holomorphic projective matrix families with unitary boundary

The conjugation representation removes the scalar ambiguity in a projective matrix.
If its coefficients are holomorphic on the disc and continuous on the closed disc,
and its boundary values preserve adjoints, the family is constant. This is an analytic
rigidity result; constructing a holomorphic comparison between triangle discs is a
separate geometric step.
-/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti
open scoped ComplexConjugate MatrixGroups

namespace JainFirst

private theorem eqOn_const_of_real_boundary {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 1))
    (hr : ∀ w ∈ sphere (0 : ℂ) 1, f w = conj (f w)) :
    EqOn f (fun _ ↦ f 1) (closedBall 0 1) := by
  have hm : (fun z : closedBall (0 : ℂ) 1 ↦ f z) ∈
      unitDiscCauchyRiemannKernel 0 :=
    mem_unitDiscCauchyRiemannKernel_iff.2
      ⟨f, hf, fun w hw ↦ by simpa using hr w hw, rfl⟩
  obtain ⟨r, he⟩ := mem_unitDiscCauchyRiemannKernel_zero_iff.1 hm
  intro z hz
  exact (congrFun he ⟨z, hz⟩).trans (congrFun he ⟨1, by simp⟩).symm

/-- Two holomorphic functions which are complex conjugates on the boundary circle
are constant on the closed disc. Their boundary values need not themselves be real. -/
theorem eqOn_const_of_conjugate_boundary {f g : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 1)) (hg : DiffContOnCl ℂ g (ball 0 1))
    (hfg : ∀ w ∈ sphere (0 : ℂ) 1, f w = conj (g w)) :
    EqOn f (fun _ ↦ f 1) (closedBall 0 1) := by
  have hgf (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : g w = conj (f w) := by
    rw [hfg w hw, conj_conj]
  have hs : EqOn (fun z ↦ f z + g z) (fun _ ↦ f 1 + g 1) (closedBall 0 1) := by
    apply eqOn_const_of_real_boundary (hf.add hg)
    intro w hw
    change f w + g w = conj (f w + g w)
    rw [map_add, ← hgf w hw, ← hfg w hw, add_comm]
  have hd : EqOn (fun z ↦ I * (f z - g z))
      (fun _ ↦ I * (f 1 - g 1)) (closedBall 0 1) := by
    apply eqOn_const_of_real_boundary ((hf.sub hg).const_smul I)
    intro w hw
    change I * (f w - g w) = conj (I * (f w - g w))
    rw [map_mul, map_sub, conj_I, ← hgf w hw, ← hfg w hw]
    ring
  intro z hz
  have hsum := hs hz
  have hdiff := mul_left_cancel₀ I_ne_zero (hd hz)
  linear_combination (hsum + hdiff) / 2

/-- A holomorphic matrix family with Hermitian boundary values is constant, entry by
entry. This does not require invertibility or a choice of a projective lift. -/
theorem eqOn_const_of_hermitian_boundary {n : Type*}
    {F : ℂ → Matrix n n ℂ}
    (hF : ∀ i j, DiffContOnCl ℂ (fun z ↦ F z i j) (ball 0 1))
    (hstar : ∀ w ∈ sphere (0 : ℂ) 1, (F w).IsHermitian) :
    EqOn F (fun _ ↦ F 1) (closedBall 0 1) := by
  intro z hz
  ext i j
  apply eqOn_const_of_conjugate_boundary (hF i j) (hF j i) _ hz
  intro w hw
  exact (congrFun (congrFun (hstar w hw).eq i) j).symm

/-- A family of projective matrices is constant when its conjugation coefficients
are holomorphic and its boundary conjugations preserve adjoints. The injective
conjugation representation makes the conclusion independent of matrix scalars. -/
theorem eqOn_const_projective_of_holomorphic_innerAut {n : Type*}
    [Fintype n] [DecidableEq n] (g : ℂ → PGL(n, ℂ))
    (hg : ∀ (A : Matrix n n ℂ) i j, DiffContOnCl ℂ
      (fun z ↦ ProjGenLinGroup.innerAut (g z) A i j) (ball 0 1))
    (hstar : ∀ w ∈ sphere (0 : ℂ) 1, ∀ A : Matrix n n ℂ,
      ProjGenLinGroup.innerAut (g w) (star A) =
        star (ProjGenLinGroup.innerAut (g w) A)) :
    EqOn g (fun _ ↦ g 1) (closedBall 0 1) := by
  intro z hz
  apply ProjGenLinGroup.innerAut_injective
  ext A i j
  apply eqOn_const_of_conjugate_boundary (hg A i j) (hg (star A) j i) _ hz
  intro w hw
  have he := congrFun (congrFun (hstar w hw A) j) i
  change ProjGenLinGroup.innerAut (g w) (star A) j i =
    conj (ProjGenLinGroup.innerAut (g w) A i j) at he
  rw [he, conj_conj]

/-- Projectively unitary boundary values preserve adjoints under conjugation.
Only the representative at the given point is used, so no continuous lift is assumed. -/
theorem projective_innerAut_map_star_of_unitary_lift {n : Type*}
    [Fintype n] [DecidableEq n] (g : GL n ℂ)
    (hg : (g⁻¹ : GL n ℂ).val = star g.val) (A : Matrix n n ℂ) :
    ProjGenLinGroup.innerAut (ProjGenLinGroup.mk g) (star A) =
      star (ProjGenLinGroup.innerAut (ProjGenLinGroup.mk g) A) := by
  simp only [ProjGenLinGroup.innerAut_mk, GeneralLinearGroup.innerAut_apply, hg,
    star_mul, star_star, mul_assoc]

/-- A holomorphic family in `PGL` whose boundary has unitary representatives is
constant. The representatives can be chosen independently at each boundary point. -/
theorem eqOn_const_projective_of_unitary_boundary {n : Type*}
    [Fintype n] [DecidableEq n] (g : ℂ → PGL(n, ℂ))
    (hg : ∀ (A : Matrix n n ℂ) i j, DiffContOnCl ℂ
      (fun z ↦ ProjGenLinGroup.innerAut (g z) A i j) (ball 0 1))
    (hunitary : ∀ w ∈ sphere (0 : ℂ) 1, ∃ G : GL n ℂ,
      g w = ProjGenLinGroup.mk G ∧ (G⁻¹ : GL n ℂ).val = star G.val) :
    EqOn g (fun _ ↦ g 1) (closedBall 0 1) := by
  apply eqOn_const_projective_of_holomorphic_innerAut g hg
  intro w hw A
  obtain ⟨G, hgw, hG⟩ := hunitary w hw
  rw [hgw]
  exact projective_innerAut_map_star_of_unitary_lift G hG A

end JainFirst
