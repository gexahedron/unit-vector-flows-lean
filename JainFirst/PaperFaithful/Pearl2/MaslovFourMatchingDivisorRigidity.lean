module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourMatchingDivisor
public import JainFirst.PaperFaithful.Pearl2.MaslovFourSingleDiagonalRigidity
public import JainFirst.PaperFaithful.Pearl2.MaslovFourMixedContacts
import all JainFirst.PaperFaithful.Pearl2.MaslovFourMatchingDivisor
import all JainFirst.PaperFaithful.Pearl2.MaslovFourSingleDiagonalRigidity
import all JainFirst.J0TriangleProjectiveIsolation
import all JainFirst.TrineHolomorphicDisc

/-! A normalized actual trine disc is determined by its labelled contact divisor. -/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti
open JainFirst.Floer
open scoped MatrixGroups Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem offContacts_on_circle (u : TrineHolomorphicDisc) (w : Circle) (i : Fin 3) :
    (w : ℂ) ∉ u.diagonalPoints i :=
  fun h ↦ (mem_ball_zero_iff.1 h.1).ne w.norm_coe

private theorem rotation_of_boundary_comparison (u v : TrineHolomorphicDisc) (w : Circle) (g : PGL(2, ℂ))
    (hg : ∀ i, g • u.sphereFactor i w = v.sphereFactor i w) :
    ∃ R : TriangleRotationGroup, g = ProjectiveSpecialLinearGroup.toPGL R.val := by
  let p : triangle := ⟨u.round w, u.boundary w w.property⟩
  let q : triangle := ⟨v.round w, v.boundary w w.property⟩
  obtain ⟨R, hR⟩ := exists_triangleProjectiveRotationPoint_eq p q
  have hrot : ∀ i, R.val • u.sphereFactor i w = v.sphereFactor i w := by
    have he := congrArg (fun r : triangle ↦ triangleCoordinates r.val) hR
    change triangleCoordinates (triangleProjectiveRotation R p.val) = triangleCoordinates q.val at he
    rw [triangleProjectiveRotation_coordinates, triangleCoordinates_apply, triangleCoordinates_apply] at he
    change R.val • riemannTrineToRound.symm (riemannTrineToRound (u w)) =
      riemannTrineToRound.symm (riemannTrineToRound (v w)) at he
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at he
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.1) he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.2) he
  refine ⟨R, pgl_eq_of_smul_triple
    (u.triple_injective_off_contacts (sphere_subset_closedBall w.property) (u.offContacts_on_circle w))
    (fun i ↦ ?_)⟩
  rw [hg, ProjectiveSpecialLinearGroup.toPGL_smul, hrot]

/-- Equal labelled contact divisors with disjoint collision pairs determine
the actual physical disc up to a single physical rotation. -/
theorem rotation_of_matching_divisor (u v : TrineHolomorphicDisc)
    (hpoints : ∀ i, v.diagonalPoints i = u.diagonalPoints i)
    (horder : ∀ i z, z ∈ u.diagonalPoints i → v.diagonalMultiplicity i z = u.diagonalMultiplicity i z)
    (hdisj : ∀ i j z, i ≠ j → z ∈ u.diagonalPoints i → z ∉ u.diagonalPoints j) :
    ∃ R : TriangleRotationGroup, EqOn (fun z ↦ R.val • u z) v (closedBall (0 : ℂ) 1) := by
  obtain ⟨g, hm, hg⟩ := u.exists_holomorphic_comparison_of_matching_divisor v hpoints horder hdisj
  have hrot (w : Circle) : ∃ R : TriangleRotationGroup, g w = ProjectiveSpecialLinearGroup.toPGL R.val :=
    rotation_of_boundary_comparison u v w (g w)
      (hm w (sphere_subset_closedBall w.property) (u.offContacts_on_circle w))
  have hconst : EqOn g (fun _ ↦ g 1) (closedBall 0 1) := by
    apply eqOn_const_projective_of_unitary_boundary g hg
    intro w hw
    obtain ⟨R, hR⟩ := hrot ⟨w, hw⟩
    exact unitary_of_rotation R (g w) hR
  obtain ⟨R, hR⟩ := hrot 1
  change g (1 : ℂ) = ProjectiveSpecialLinearGroup.toPGL R.val at hR
  refine ⟨R, ?_⟩
  let C := ⋃ i, u.diagonalPoints i
  have hC : C.Finite := Set.finite_iUnion u.finite_diagonalPoints
  have he : EqOn (fun z ↦ R.val • u z) v (ball (0 : ℂ) 1 \ C) := by
    intro z hz
    have hoff : ∀ i, z ∉ u.diagonalPoints i := fun i hi ↦ hz.2 (Set.mem_iUnion.2 ⟨i, hi⟩)
    have h := hm z (ball_subset_closedBall hz.1) hoff
    rw [hconst (ball_subset_closedBall hz.1)] at h
    change ∀ j, g (1 : ℂ) • u.sphereFactor j z = v.sphereFactor j z at h
    rw [hR] at h
    simp only [ProjectiveSpecialLinearGroup.toPGL_smul] at h
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  apply he.of_subset_closure ((continuous_const_smul R.val).comp_continuousOn u.continuousOn)
    v.continuousOn (sdiff_subset.trans ball_subset_closedBall)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  apply closure_minimal _ isClosed_closure
  intro z hz
  have hdr : Dense (Cᶜ : Set ℂ) := by
    rw [show (Cᶜ : Set ℂ) = univ \ C from by ext w; simp]
    exact dense_univ.sdiff_finite hC
  exact isOpen_ball.inter_closure ⟨hz, hdr z⟩

/-- A shared actual boundary value fixes the rotational freedom. Equality is
on the entire physical closed disc, including both collision points. -/
theorem eqOn_of_matching_divisor_and_boundary_value (u v : TrineHolomorphicDisc)
    (hpoints : ∀ i, v.diagonalPoints i = u.diagonalPoints i)
    (horder : ∀ i z, z ∈ u.diagonalPoints i → v.diagonalMultiplicity i z = u.diagonalMultiplicity i z)
    (hdisj : ∀ i j z, i ≠ j → z ∈ u.diagonalPoints i → z ∉ u.diagonalPoints j)
    (w : Circle) (hw : u w = v w) :
    EqOn u v (closedBall (0 : ℂ) 1) := by
  obtain ⟨R, hR⟩ := rotation_of_matching_divisor u v hpoints horder hdisj
  have h1 : ProjectiveSpecialLinearGroup.toPGL R.val = 1 := by
    apply pgl_eq_of_smul_triple
      (u.triple_injective_off_contacts (sphere_subset_closedBall w.property) (u.offContacts_on_circle w))
    intro i
    rw [ProjectiveSpecialLinearGroup.toPGL_smul, one_smul]
    have he := (hR (sphere_subset_closedBall w.property)).trans hw.symm
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.1) he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.2) he
  intro z hz
  have he := hR hz
  have hp (i : Fin 3) : R.val • u.sphereFactor i z = v.sphereFactor i z := by
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.1) he
    · exact congrArg (fun t : RiemannTrineProduct ↦ t.2.2) he
  have hq (i : Fin 3) : u.sphereFactor i z = v.sphereFactor i z := by
    simpa only [← ProjectiveSpecialLinearGroup.toPGL_smul, h1, one_smul] using hp i
  exact Prod.ext (hq 0) (Prod.ext (hq 1) (hq 2))

/-- For mixed Maslov-four trine discs the two labelled source points and a
single actual boundary value determine every value of the map. -/
theorem eqOn_of_mixed_labelled_contacts_and_boundary_value (u v : TrineHolomorphicDisc)
    {i j : Fin 3} (hij : i ≠ j)
    (hu : u.relClass = trineDiagonalBasis i + trineDiagonalBasis j)
    (hv : v.relClass = trineDiagonalBasis i + trineDiagonalBasis j)
    (hi : v.diagonalPoints i = u.diagonalPoints i)
    (hj : v.diagonalPoints j = u.diagonalPoints j)
    (w : Circle) (hw : u w = v w) :
    EqOn u v (closedBall (0 : ℂ) 1) := by
  obtain ⟨a, b, -, ua, ub, uam, ubm, urest⟩ := u.distinct_diagonalContacts hij hu
  obtain ⟨c, d, -, vc, vd, vcm, vdm, vrest⟩ := v.distinct_diagonalContacts hij hv
  have hμ : trineRelativeMaslov u.relClass = 4 := by
    rw [hu, map_add, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis]
    norm_num
  apply eqOn_of_matching_divisor_and_boundary_value u v ?_ ?_
    (fun k l z hkl hz ↦ u.maslovFour_collision_not_triple hμ hkl hz) w hw
  · intro k
    by_cases hki : k = i
    · exact hki ▸ hi
    by_cases hkj : k = j
    · exact hkj ▸ hj
    rw [urest k hki hkj, vrest k hki hkj]
  · intro k z hz
    by_cases hki : k = i
    · subst k
      have hzv : z ∈ v.diagonalPoints i := hi ▸ hz
      rw [ua, mem_singleton_iff] at hz
      rw [vc, mem_singleton_iff] at hzv
      exact (hzv ▸ vcm).trans (hz ▸ uam).symm
    by_cases hkj : k = j
    · subst k
      have hzv : z ∈ v.diagonalPoints j := hj ▸ hz
      rw [ub, mem_singleton_iff] at hz
      rw [vd, mem_singleton_iff] at hzv
      exact (hzv ▸ vdm).trans (hz ▸ ubm).symm
    rw [urest k hki hkj] at hz
    exact hz.elim

end JainFirst.TrineHolomorphicDisc
