module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrineCanonicalFirstPoint
public import JainFirst.Unconditional.DiscNonlinear.LowerTrineTraceTwoUnitary
import all JainFirst.J0TriangleRotations
import all JainFirst.Floer.Triangle
import all JainFirst.TrineHolomorphicDisc
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import Mathlib.Tactic.FinCases

/-! Intrinsic real locus of the canonical lower trine chart. The target is an
actual ordered triple of physical round points, not any comparison disc.
The first chart is the true infinity chart and both other points are finite. -/

@[expose] public noncomputable section

open Complex Function Matrix Set TauCeti
open scoped MatrixGroups Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def lowerRiemannPoint (w : C3) : RiemannTrineProduct :=
  (OnePoint.invChart.symm w.1, (w.2.1 : OnePoint ℂ), (w.2.2 : OnePoint ℂ))

/-- The projective matrix of the three genuine ordered target points. -/
def lowerRealizingGL {w : C3} (hw : goodImage w) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (interpolant trineDiscScale w)
    (det_interpolant_ne trineDiscScale_ne_zero hw)

private theorem lowerRealizingPGL_action {w : C3} (hw : goodImage w) :
    (ProjGenLinGroup.mk (lowerRealizingGL hw)) • trineDisc 1 = lowerRiemannPoint w := by
  obtain ⟨_,h₂,h₃⟩ := canonical_actions hw
  have h₁ := (canonical_first_actual hw).2
  change ((ProjGenLinGroup.mk (lowerRealizingGL hw)) • (OnePoint.infty : OnePoint ℂ),
    (ProjGenLinGroup.mk (lowerRealizingGL hw)) • ((trineDiscScale*1 : ℂ) : OnePoint ℂ),
    (ProjGenLinGroup.mk (lowerRealizingGL hw)) • ((-(trineDiscScale*1) : ℂ) : OnePoint ℂ)) = _
  simp only [OnePoint.pglMk_smul, mul_one]
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

private def lowerUnitaryGL (U : SU2) : GL (Fin 2) ℂ := SpecialLinearGroup.toGL (specialUnitaryGroup.toSL U)

/-- Right multiplication by an invertible scalar in GL is exactly the
matrix scalar multiplication in the real-slice theorem. -/
private theorem lowerProjective_eq_unitary_iff (A : GL (Fin 2) ℂ) (U : SU2) :
    ProjGenLinGroup.mk (lowerUnitaryGL U) = ProjGenLinGroup.mk A ↔
      ∃ l : ℂ, l ≠ 0 ∧ A.val = l • (U : M2) := by
  have hm (a : ℂˣ) : (lowerUnitaryGL U * GeneralLinearGroup.scalar (Fin 2) a).val =
      a.val • (U : M2) := by
    rw [Units.val_mul, lowerUnitaryGL, SpecialLinearGroup.coe_GL_coe_matrix,
      specialUnitaryGroup.coe_toSL, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_mul_diagonal]
  rw [ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l.val,l.ne_zero,?_⟩
    have e := (congrArg (fun g : GL (Fin 2) ℂ ↦ g.val) hl).symm
    exact e.trans (hm l)
  · rintro ⟨l,hl,he⟩
    let a : ℂˣ := Units.mk0 l hl
    refine ⟨a, Units.ext ?_⟩
    exact (hm a).trans he.symm

private theorem fixed_rotation_readback (R : Floer.TriangleRotationGroup) (q : TrineProduct) :
    riemannTrineToRound.symm (Floer.triangleProjectiveRotation R q) =
      R.val • riemannTrineToRound.symm q := by
  simpa only [← Floer.triangleCoordinates_apply] using Floer.triangleProjectiveRotation_coordinates R q

private theorem fixed_rotation_on_canonical (R : Floer.TriangleRotationGroup) :
    riemannTrineToRound.symm (Floer.triangleProjectiveRotation R canonicalRoundTriangle.val) =
      R.val • trineDisc 1 := by
  rw [fixed_rotation_readback]
  change R.val • riemannTrineToRound.symm (riemannTrineToRound (trineDisc 1)) = _
  rw [Homeomorph.symm_apply_apply]

private theorem lower_triple_pgl_rigid {g h : PGL(2, ℂ)} (he : g • trineDisc 1 = h • trineDisc 1) :
    g = h := by
  let t : Fin 3 → OnePoint ℂ := ![(trineDisc 1).1, (trineDisc 1).2.1, (trineDisc 1).2.2]
  have hi : Injective t := by
    have h12 : (trineDisc 1).2.1 ≠ (trineDisc 1).2.2 := fun H ↦ (one_ne_zero : (1:ℂ) ≠ 0) ((trineDisc_finite_eq_iff 1).1 H)
    obtain ⟨h01,h02⟩ := trineDisc_avoids_other_diagonals 1
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [t]
  apply ProjGenLinGroup.eq_of_forall_smul_eq (S := range t)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun a : RiemannTrineProduct ↦ a.2.1) he
    · exact congrArg (fun a : RiemannTrineProduct ↦ a.2.2) he
  · simpa using hi.encard_range.ge

private theorem lower_glPSL_action (U : SU2) (q : RiemannTrineProduct) :
    (ProjGenLinGroup.mk (lowerUnitaryGL U)) • q =
      (specialUnitaryGroup.toPSL U) • q := by
  let g := specialUnitaryGroup.toPSL U
  have h : ProjGenLinGroup.mk (lowerUnitaryGL U) = ProjectiveSpecialLinearGroup.toPGL g := by
    simp only [g, specialUnitaryGroup.toPSL_apply, ProjectiveSpecialLinearGroup.toPGL_mk,
      lowerUnitaryGL]
  rw [h]
  apply Prod.ext
  · exact ProjectiveSpecialLinearGroup.toPGL_smul g q.1
  · exact Prod.ext (ProjectiveSpecialLinearGroup.toPGL_smul g q.2.1)
      (ProjectiveSpecialLinearGroup.toPGL_smul g q.2.2)

/-- The literal ordered triple is on the physical lower trine iff its
trace-normalized coordinate is on the real slice, including near infinity. -/
theorem lowerTrine_realLocus_iff {w : C3} (hw : goodImage w)
    (hd : den trineDiscScale w ≠ 0) :
    riemannTrineToRound (lowerRiemannPoint w) ∈ Floer.triangle ↔
      isRealSlice (read trineDiscScale w) := by
  rw [isRealSlice_read_iff_projectively_SU2 hd]
  let A := lowerRealizingGL hw
  have ha := lowerRealizingPGL_action hw
  constructor
  · intro hm
    let q : Floer.triangle := ⟨riemannTrineToRound (lowerRiemannPoint w),hm⟩
    obtain ⟨R,hR⟩ := Floer.exists_triangleProjectiveRotationPoint_eq canonicalRoundTriangle q
    obtain ⟨U,hU⟩ := R.property
    have hrot := congrArg (fun a : Floer.triangle ↦ riemannTrineToRound.symm a.val) hR
    change riemannTrineToRound.symm (Floer.triangleProjectiveRotation R canonicalRoundTriangle.val) =
      riemannTrineToRound.symm (riemannTrineToRound (lowerRiemannPoint w)) at hrot
    rw [fixed_rotation_on_canonical, Homeomorph.symm_apply_apply] at hrot
    have he : ProjGenLinGroup.mk (lowerUnitaryGL U) = ProjGenLinGroup.mk A := by
      apply lower_triple_pgl_rigid
      rw [lower_glPSL_action,hU]
      exact hrot.trans ha.symm
    obtain ⟨l,hl,heq⟩ := (lowerProjective_eq_unitary_iff A U).1 he
    exact ⟨U,l,hl,heq⟩
  · rintro ⟨U,l,hl,hmat⟩
    let R : Floer.TriangleRotationGroup := specialUnitaryGroup.toPSL.rangeRestrict U
    have hgl := (lowerProjective_eq_unitary_iff A U).2 ⟨l,hl,hmat⟩
    have hr : R.val • trineDisc 1 = lowerRiemannPoint w := by
      change specialUnitaryGroup.toPSL U • trineDisc 1 = _
      rw [← lower_glPSL_action,hgl]
      exact ha
    have he := (fixed_rotation_on_canonical R).trans hr
    have hp : Floer.triangleProjectiveRotation R canonicalRoundTriangle.val =
        riemannTrineToRound (lowerRiemannPoint w) := riemannTrineToRound.symm.injective
          (by simpa only [Homeomorph.symm_apply_apply] using he)
    exact hp ▸ Floer.mapsTo_triangleProjectiveRotation R canonicalRoundTriangle.property

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerTrine_realLocus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerTrine_realLocus_iff
