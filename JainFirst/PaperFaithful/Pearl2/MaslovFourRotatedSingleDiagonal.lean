module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourSingleDiagonalRigidity
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.TrineHolomorphicDisc
import all JainFirst.TrineRotatedDiscs

/-! The same literal boundary factorization at any of the three diagonal labels. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped Manifold MatrixGroups Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private def rotateDisc (u : TrineHolomorphicDisc) (i : Fin 3) : TrineHolomorphicDisc where
  toFun z := (rotateTriple^[i.val]) (u z)
  continuousOn := by
    fin_cases i
    · exact u.continuousOn
    · exact u.continuousOn.snd.snd.prodMk (u.continuousOn.fst.prodMk u.continuousOn.snd.fst)
    · exact u.continuousOn.snd.fst.prodMk (u.continuousOn.snd.snd.prodMk u.continuousOn.fst)
  holomorphic := by
    intro z hz
    have h := u.holomorphic z hz
    fin_cases i
    · exact h
    · exact h.snd.snd.prodMk (h.fst.prodMk h.snd.fst)
    · exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)
  boundary := by
    intro z hz
    have h := u.boundary z hz
    simp only [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff] at h ⊢
    fin_cases i
    · exact h
    · dsimp [rotateTriple, Function.iterate_succ_apply', riemannTrineToRound] at h ⊢
      convert h using 1
      abel
    · dsimp [rotateTriple, Function.iterate_succ_apply', riemannTrineToRound] at h ⊢
      convert h using 1
      abel

private theorem rotateDisc_diagonalPoints (u : TrineHolomorphicDisc) (i j : Fin 3) :
    (rotateDisc u i).diagonalPoints (j + i) = u.diagonalPoints j := by
  ext z
  fin_cases i <;> fin_cases j <;>
    simp [rotateDisc, diagonalPoints, diagonalFactors, rotateTriple, Function.iterate_succ_apply']

private theorem rotateDisc_inverse (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) :
    (rotateTriple^[i.val]) (rotateDisc u (-i) z) = u z := by
  fin_cases i <;> rfl

private theorem rotateTriple_pow_smul (i : Fin 3) (g : TriangleRotationGroup) (p : RiemannTrineProduct) :
    (rotateTriple^[i.val]) (g.val • p) = g.val • ((rotateTriple^[i.val]) p) := by
  fin_cases i <;> rfl

/-- The only possible single-collision-pair boundary is physically carried
by a rotated round Maslov-two disc of the same label. -/
theorem single_diagonal_boundary_subset_round (u : TrineHolomorphicDisc) (i : Fin 3)
    (havoid : ∀ j : Fin 3, j ≠ i → u.diagonalPoints j = ∅) :
    ∃ v : HolomorphicDisc triangleModel triangle triangleProductStructure,
      v.val.relClass = trineDiagonalBasis i ∧
      ∀ w : Circle, ∃ s : Circle, u.round w = v.val s := by
  let v := rotateDisc u (-i)
  have hv (j : Fin 3) (h : j ≠ 0) : v.diagonalPoints j = ∅ := by
    have he : v.diagonalPoints j = u.diagonalPoints (j + i) := by
      simpa only [v, add_assoc, add_neg_cancel, add_zero] using rotateDisc_diagonalPoints u (-i) (j + i)
    exact he.trans (havoid (j + i) fun he ↦ h (add_right_cancel (he.trans (zero_add i).symm)))
  obtain ⟨R, hR⟩ := v.single_diagonal_boundary_factors hv
  let d := triangleRotatedReference i R
  refine ⟨d.map, d.class_eq, fun w ↦ ?_⟩
  let s : Circle := ⟨v.diagonalBlaschke 0 w, mem_sphere_zero_iff_norm.2
    (v.diagonalBlaschke_norm_eq_one 0 w.norm_coe)⟩
  refine ⟨s, ?_⟩
  have hV : v w = R.val • explicit s := by
    apply riemannTrineToRound.injective
    have h := hR w
    rw [triangleRotatedReference_apply, Incidence.triangleProjectiveRotation_riemann] at h
    exact h
  change u.round w = (triangleRotatedReference i R).map.val s
  rw [triangleRotatedReference_apply, Incidence.triangleProjectiveRotation_riemann]
  apply congrArg riemannTrineToRound
  calc
    u w = (rotateTriple^[i.val]) (v w) := (rotateDisc_inverse u i w).symm
    _ = (rotateTriple^[i.val]) (R.val • explicit s) := congrArg _ hV
    _ = R.val • rotatedTrineDisc i s := rotateTriple_pow_smul i R (explicit s)

end JainFirst.TrineHolomorphicDisc
