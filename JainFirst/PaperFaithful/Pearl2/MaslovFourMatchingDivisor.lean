module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourRelativeMatrix
public import JainFirst.PaperFaithful.Pearl2.MaslovFourDiagonalBlaschke
public import JainFirst.J0TriangleComparisonConstruction
import all JainFirst.TrineHolomorphicDisc
import all JainFirst.J0TriangleComparisonConstruction

/-! Holomorphic projective comparison for actual trine discs with the same contact divisor. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private def triple (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) (j : Fin 3) : OnePoint ℂ :=
  u.sphereFactor (j + i) z

private theorem triple_continuousOn (u : TrineHolomorphicDisc) (i j : Fin 3) :
    ContinuousOn (fun z ↦ u.triple i z j) (closedBall 0 1) := by
  unfold triple
  generalize j + i = k
  fin_cases k
  · exact u.continuousOn.fst
  · exact u.continuousOn.snd.fst
  · exact u.continuousOn.snd.snd

private theorem triple_holomorphic (u : TrineHolomorphicDisc) (i j : Fin 3) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z ↦ u.triple i z j) (ball 0 1) :=
  u.holomorphic_sphereFactor _

private theorem diagonalFactors_eq_triple (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) :
    u.diagonalFactors i z = (u.triple i z 1, u.triple i z 2) := by
  fin_cases i <;> rfl

private theorem triple_injective_off_contacts (u : TrineHolomorphicDisc) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hcontact : ∀ i, z ∉ u.diagonalPoints i) :
    Injective (fun i ↦ u.sphereFactor i z) := by
  have hd : (u.actionMatrix z).det ≠ 0 := by
    intro hd
    by_cases ho : z ∈ ball (0 : ℂ) 1
    · obtain ⟨i, hi⟩ := (u.det_actionMatrix_eq_zero_iff ho).1 hd
      exact hcontact i hi
    · have hb : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hz) (le_of_not_gt fun h ↦ ho (mem_ball_zero_iff.2 h)))
      exact u.det_actionMatrix_boundary_ne_zero ⟨z, hb⟩ hd
  obtain ⟨h01, h02, h12⟩ := (det_projectiveActionMatrix_ne_zero_iff _).1 hd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem third_ne_of_disjoint_contacts (u : TrineHolomorphicDisc) {i : Fin 3} {z : ℂ}
    (hz : z ∈ u.diagonalPoints i)
    (ho : ∀ j, j ≠ i → z ∉ u.diagonalPoints j) :
    u.triple i z 0 ≠ u.triple i z 1 := by
  intro he
  apply ho (i + 2) (by fin_cases i <;> decide)
  refine ⟨hz.1, ?_⟩
  fin_cases i <;> exact he

private abbrev HasInterpolation (u : TrineHolomorphicDisc) (i : Fin 3) (φ : ℂ → ℂ) (z : ℂ) :=
  ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
    (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
    (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
    ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, φ w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ j,
      GeneralLinearGroup.mkOfDetNeZero (A w) hd •
        ![(OnePoint.infty : OnePoint ℂ), ↑(1 * φ w), ↑(-(1 * φ w))] j = u.triple i w j

private theorem hasInterpolation_at_contact (u : TrineHolomorphicDisc)
    {i : Fin 3} {z : ℂ} (hz : z ∈ u.diagonalPoints i)
    (ho : ∀ j, j ≠ i → z ∉ u.diagonalPoints j)
    (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1))
    (horder : analyticOrderAt φ z = u.diagonalMultiplicity i z) :
    u.HasInterpolation i φ z := by
  have he : u.triple i z 1 = u.triple i z 2 := by
    have h := hz.2
    rw [u.diagonalFactors_eq_triple] at h
    exact h
  have hdiff : u.diagonalDifference i z = (fun w ↦
      chartAt ℂ (u.triple i z 1) (u.triple i w 2) -
        chartAt ℂ (u.triple i z 1) (u.triple i w 1)) := by
    funext w
    change chartAt ℂ (u.diagonalFactors i z).1 (u.diagonalFactors i w).2 -
      chartAt ℂ (u.diagonalFactors i z).1 (u.diagonalFactors i w).1 = _
    rw [u.diagonalFactors_eq_triple i z, u.diagonalFactors_eq_triple i w]
  have hd := u.diagonalDifference_order_eq i hz
  rw [hdiff] at hd
  exact exists_local_interpolation_parameter_at_collision _ (u.triple_continuousOn i)
    (u.triple_holomorphic i) φ hφ 1 one_ne_zero hz.1 he (u.third_ne_of_disjoint_contacts hz ho) hd horder

private theorem relativeLift_of_interpolations (u v : TrineHolomorphicDisc) (C : Set ℂ)
    (i : Fin 3) (z : ℂ) (φ : ℂ → ℂ)
    (hφ : ∀ w ∈ closedBall (0 : ℂ) 1, w ∉ C → φ w ≠ 0)
    (hu : u.HasInterpolation i φ z) (hv : v.HasInterpolation i φ z) :
    ∃ R : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (R z).det ≠ 0 ∧
      (∀ k l, ContinuousWithinAt (fun w ↦ R w k l) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ k l, AnalyticAt ℂ (fun w ↦ R w k l) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (R w).det ≠ 0, ∀ j,
        GeneralLinearGroup.mkOfDetNeZero (R w) hd • u.sphereFactor j w = v.sphereFactor j w := by
  obtain ⟨A, hAd, hAc, hAa, hAm⟩ := hv
  obtain ⟨B, hBd, hBc, hBa, hBm⟩ := hu
  let q (w : ℂ) : Fin 3 → OnePoint ℂ := ![OnePoint.infty, ↑(1 * φ w), ↑(-(1 * φ w))]
  have hA : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (A w).det ≠ 0,
      ∀ j, GeneralLinearGroup.mkOfDetNeZero (A w) hd • q w j = v.triple i w j := by
    filter_upwards [hAm, self_mem_nhdsWithin] with w hw hwD hwC
    exact hw (hφ w hwD hwC)
  have hB : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (B w).det ≠ 0,
      ∀ j, GeneralLinearGroup.mkOfDetNeZero (B w) hd • q w j = u.triple i w j := by
    filter_upwards [hBm, self_mem_nhdsWithin] with w hw hwD hwC
    exact hw (hφ w hwD hwC)
  obtain ⟨R, hRd, hRc, hRa, hRm⟩ := exists_relative_lift_of_common_local_triple
    (u.triple i) (v.triple i) q C z A B hAd hBd hAc hBc hAa hBa hA hB
  refine ⟨R, hRd, hRc, hRa, hRm.mono fun w hw hwC hd j ↦ ?_⟩
  simpa only [triple, sub_add_cancel] using hw hwC hd (j - i)

/-- Equal labelled contact sets and finite multiplicities determine a
holomorphic projective comparison, even when the contact labels vary. -/
theorem exists_holomorphic_comparison_of_matching_divisor (u v : TrineHolomorphicDisc)
    (hpoints : ∀ i, v.diagonalPoints i = u.diagonalPoints i)
    (horder : ∀ i z, z ∈ u.diagonalPoints i → v.diagonalMultiplicity i z = u.diagonalMultiplicity i z)
    (hdisj : ∀ i j z, i ≠ j → z ∈ u.diagonalPoints i → z ∉ u.diagonalPoints j) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ i, z ∉ u.diagonalPoints i) → ∀ j,
        g z • u.sphereFactor j z = v.sphereFactor j z) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  let C := ⋃ i, u.diagonalPoints i
  have hC : C.Finite := Set.finite_iUnion u.finite_diagonalPoints
  have hoff {z : ℂ} : z ∉ C ↔ ∀ i, z ∉ u.diagonalPoints i := by simp [C]
  have hv (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (h : z ∉ C) :
      Injective (fun i ↦ v.sphereFactor i z) :=
    v.triple_injective_off_contacts hz (fun i ↦ hpoints i ▸ hoff.1 h i)
  obtain ⟨g, hm, hg⟩ := exists_projective_comparison_of_finite_collisions
    (fun z i ↦ u.sphereFactor i z) (fun z i ↦ v.sphereFactor i z) C hC
    (fun z hz hw ↦ ⟨u.triple_injective_off_contacts hz (hoff.1 hw), hv z hz hw⟩) (by
      intro z hz
      by_cases h : z ∈ C
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        let φ := u.diagonalBlaschke i
        have hφ := u.diagonalBlaschke_analytic i
        have hφo := u.diagonalBlaschke_order_eq i hi
        have hu := u.hasInterpolation_at_contact hi
          (fun j hj ↦ hdisj i j z hj.symm hi) φ hφ hφo
        have hvi : z ∈ v.diagonalPoints i := hpoints i ▸ hi
        have hv' := v.hasInterpolation_at_contact hvi
          (fun j hj ↦ hpoints j ▸ hdisj i j z hj.symm hi) φ hφ (by rw [horder i z hi]; exact hφo)
        exact relativeLift_of_interpolations u v C i z φ
          (fun w hw hc he ↦ hoff.1 hc i
            ((u.diagonalBlaschke_zero_iff i (mem_closedBall_zero_iff.1 hw)).1 he)) hu hv'
      · have hu' : u.HasInterpolation 0 (fun _ ↦ 1) z :=
          exists_local_interpolation_parameter_away_zero _ (u.triple_continuousOn 0) (u.triple_holomorphic 0)
            _ analyticOnNhd_const 1 one_ne_zero hz one_ne_zero (by
              intro a b he
              exact u.triple_injective_off_contacts hz (hoff.1 h) (by simpa only [triple, add_zero] using he))
        have hv' : v.HasInterpolation 0 (fun _ ↦ 1) z :=
          exists_local_interpolation_parameter_away_zero _ (v.triple_continuousOn 0) (v.triple_holomorphic 0)
            _ analyticOnNhd_const 1 one_ne_zero hz one_ne_zero (by
              intro a b he
              exact hv z hz h (by simpa only [triple, add_zero] using he))
        exact relativeLift_of_interpolations u v C 0 z (fun _ ↦ 1) (fun _ _ _ ↦ one_ne_zero) hu' hv')
  exact ⟨g, fun z hz ho ↦ hm z hz (hoff.2 ho), hg⟩

end JainFirst.TrineHolomorphicDisc
