module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourLiftDeterminants
public import JainFirst.TrineHolomorphicDisc
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
import all JainFirst.J0ActionFields
import all JainFirst.TrineHolomorphicDisc

/-! The literal mixed contact disc with actual trine boundary. -/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold MatrixGroups Topology

namespace JainFirst.MixedContactData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

def base (a : MixedContactData) : RiemannTrineProduct :=
  (sphereOfHomogeneous (a.vectors 0), sphereOfHomogeneous (a.vectors 1), sphereOfHomogeneous (a.vectors 2))

def sphereTriple (a : MixedContactData) (z : ℂ) : RiemannTrineProduct :=
  (sphereOfHomogeneous (a.lift 0 z), sphereOfHomogeneous (a.lift 1 z), sphereOfHomogeneous (a.lift 2 z))

theorem sphereOfHomogeneous_lift_eq_matrix (a : MixedContactData)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h0 : z ≠ 0) (hroot : z ≠ (a.root : ℂ)) (i : Fin 3) :
    sphereOfHomogeneous (a.lift i z) = sphereOfHomogeneous (a.matrix z *ᵥ a.vectors i) := by
  by_cases hfirst : i = a.first
  · subst i
    rw [← a.first_lift_mul]
    exact (sphereOfHomogeneous_smul (a.lift_ne_zero _ hz) h0).symm
  by_cases hsecond : i = a.second
  · subst i
    rw [← a.second_lift_mul hz]
    have hβ : a.phase z ≠ 0 := fun he ↦ hroot ((a.phase_zero_iff hz).1 he)
    exact (sphereOfHomogeneous_smul (a.lift_ne_zero _ hz) hβ).symm
  rw [a.third_lift_eq hfirst hsecond]

theorem sphereTriple_off_roots (a : MixedContactData) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h0 : z ≠ 0) (hroot : z ≠ (a.root : ℂ))
    (G : GL (Fin 2) ℂ) (hG : G.val = a.matrix z) :
    a.sphereTriple z = G • a.base := by
  have h (i : Fin 3) : sphereOfHomogeneous (a.lift i z) = G • sphereOfHomogeneous (a.vectors i) := by
    rw [a.sphereOfHomogeneous_lift_eq_matrix hz h0 hroot, ← hG,
      sphereOfHomogeneous_mulVec G (a.vector_ne_zero i)]
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem sphereTriple_trine (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) (w : Circle) :
    trineMomentCoordinates (riemannTrineToRound (a.sphereTriple w)) = 0 := by
  let U : unitaryGroup (Fin 2) ℂ := ⟨a.matrix w, a.matrix_mem_unitaryGroup w⟩
  let G : GL (Fin 2) ℂ := Unitary.toUnits U
  have hroot : (w : ℂ) ≠ (a.root : ℂ) := by
    intro he
    exact a.root.norm_lt_one.ne (he ▸ w.norm_coe)
  have he := a.sphereTriple_off_roots (sphere_subset_closedBall w.property) w.coe_ne_zero hroot G rfl
  rw [he]
  have hb := congrArg (ofLp (p := 2))
    ((trineMoment_eq_zero_iff _).1 ((trineMomentCoordinates_eq_zero_iff _).1 h))
  apply (trineMomentCoordinates_eq_zero_iff _).2
  apply (trineMoment_eq_zero_iff _).2
  apply ofLp_injective (p := 2)
  simp only [ofLp_add, ofLp_zero] at hb ⊢
  change ofLp (OnePoint.homeomorphSphere (sphereOfHomogeneous (a.vectors 0)) : Vec3) +
    (ofLp (OnePoint.homeomorphSphere (sphereOfHomogeneous (a.vectors 1)) : Vec3) +
      ofLp (OnePoint.homeomorphSphere (sphereOfHomogeneous (a.vectors 2)) : Vec3)) = 0 at hb
  change ofLp (OnePoint.homeomorphSphere (G • sphereOfHomogeneous (a.vectors 0)) : Vec3) +
    (ofLp (OnePoint.homeomorphSphere (G • sphereOfHomogeneous (a.vectors 1)) : Vec3) +
      ofLp (OnePoint.homeomorphSphere (G • sphereOfHomogeneous (a.vectors 2)) : Vec3)) = 0
  simp only [OnePoint.coe_homeomorphSphere, ofLp_toLp] at hb ⊢
  rw [UnitaryGroup.sphereCoords_toUnits_smul U, UnitaryGroup.sphereCoords_toUnits_smul U,
    UnitaryGroup.sphereCoords_toUnits_smul U, ← Matrix.mulVec_add, ← Matrix.mulVec_add, hb, Matrix.mulVec_zero]

/-- The prescribed roots give a genuine holomorphic disc in the product with
trine boundary, with each factor continuous on the full closed disc. -/
def trineDisc (a : MixedContactData) (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    TrineHolomorphicDisc where
  toFun := a.sphereTriple
  continuousOn := by
    intro z hz
    have hc (i : Fin 3) := (contMDiffAt_sphereOfHomogeneous (a.analyticAt_lift i hz)
      (a.lift_ne_zero i hz)).continuousAt
    exact ((hc 0).prodMk ((hc 1).prodMk (hc 2))).continuousWithinAt
  holomorphic := by
    intro z hz
    have hd (i : Fin 3) := (contMDiffAt_sphereOfHomogeneous (a.analyticAt_lift i (ball_subset_closedBall hz))
      (a.lift_ne_zero i (ball_subset_closedBall hz))).mdifferentiableAt (by simp)
    exact ((hd 0).prodMk ((hd 1).prodMk (hd 2))).mdifferentiableWithinAt
  boundary z hz := a.sphereTriple_trine h ⟨z, hz⟩

theorem trineDisc_factor (a : MixedContactData) (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0)
    (i : Fin 3) (z : ℂ) : (a.trineDisc h).sphereFactor i z = sphereOfHomogeneous (a.lift i z) := by
  fin_cases i <;> rfl

theorem trineDisc_one (a : MixedContactData) (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    a.trineDisc h 1 = a.base := by
  have hroot : (1 : ℂ) ≠ (a.root : ℂ) := by
    intro he
    have hp := a.root.norm_lt_one
    rw [← he, norm_one] at hp
    exact (lt_irrefl _ hp)
  have he := a.sphereTriple_off_roots (z := 1) (by simp) one_ne_zero hroot 1 a.matrix_one.symm
  change a.sphereTriple 1 = a.base
  simpa only [one_smul] using he

end JainFirst.MixedContactData
