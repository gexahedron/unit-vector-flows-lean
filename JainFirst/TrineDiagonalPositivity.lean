module

public import JainFirst.DiagonalLocalIndex
public import JainFirst.TrineHolomorphicDisc
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Positivity with the trine diagonals

For the product complex structure, each intersection contributes the positive order of a
holomorphic chart difference. Their sum gives the signed intersection coordinate. A class
whose three coordinates sum to one is therefore a diagonal basis class.
-/

public noncomputable section

open CategoryTheory Filter Metric Set TauCeti Topology

namespace JainFirst.TrineHolomorphicDisc

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

private def extendedDiagonalFactors (u : TrineHolomorphicDisc) (i : Fin 3) :
    C(ℂ, OnePoint ℂ × OnePoint ℂ) :=
  ⟨fun z ↦ u.diagonalFactors i (radialRetraction 1 z),
    (u.continuousOn_diagonalFactors i).comp_continuous
      (lipschitzWith_radialRetraction zero_le_one).continuous
      (radialRetraction_mem_closedBall zero_le_one)⟩

private theorem extendedDiagonalFactors_on_disc (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ closedBall 0 1) :
    extendedDiagonalFactors u i z = u.diagonalFactors i z := by
  change u.diagonalFactors i (radialRetraction 1 z) = u.diagonalFactors i z
  rw [radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hz)]

private theorem extendedDiagonalFactors_coincidences (u : TrineHolomorphicDisc) (i : Fin 3) :
    {z | (extendedDiagonalFactors u i z).1 = (extendedDiagonalFactors u i z).2} =
      u.diagonalPoints i := by
  ext z
  change (u.diagonalFactors i (radialRetraction 1 z)).1 =
    (u.diagonalFactors i (radialRetraction 1 z)).2 ↔
      z ∈ ball (0 : ℂ) 1 ∧ (u.diagonalFactors i z).1 = (u.diagonalFactors i z).2
  by_cases hz : ‖z‖ < 1
  · rw [radialRetraction_of_norm_le hz.le, and_iff_right (mem_ball_zero_iff.2 hz)]
  · have hs : radialRetraction 1 z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_radialRetraction zero_le_one,
        min_eq_right (le_of_not_gt hz)]
    exact iff_of_false (u.diagonalFactors_ne_on_boundary i hs)
      (fun h ↦ hz (mem_ball_zero_iff.1 h.1))

private theorem extendedDiagonalDifference_eventuallyEq (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    sphereChartDifference (ContinuousMap.fst.comp (extendedDiagonalFactors u i))
      (ContinuousMap.snd.comp (extendedDiagonalFactors u i)) z =ᶠ[𝓝 z]
      u.diagonalDifference i z := by
  let f := extendedDiagonalFactors u i
  have h₀ := extendedDiagonalFactors_on_disc u i (ball_subset_closedBall hz.1)
  filter_upwards [isOpen_ball.mem_nhds hz.1] with w hw
  have hw' := extendedDiagonalFactors_on_disc u i (ball_subset_closedBall hw)
  change chartAt ℂ (f z).1 (f w).2 - chartAt ℂ (f z).1 (f w).1 =
    chartAt ℂ (u.diagonalFactors i z).1 (u.diagonalFactors i w).2 -
      chartAt ℂ (u.diagonalFactors i z).1 (u.diagonalFactors i w).1
  rw [h₀, hw']

/-- Each diagonal intersection has multiplicity at least one. -/
theorem one_le_diagonalMultiplicity (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    1 ≤ u.diagonalMultiplicity i z := by
  have hA := u.analyticAt_diagonalDifference i hz
  have hzero := u.eventually_diagonalDifference_eq_zero_iff i hz
  have h₀ := hzero.self_of_nhds.mpr hz
  change 0 < analyticOrderNatAt (u.diagonalDifference i z) z
  rw [Nat.pos_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or,
    analyticOrderAt_eq_zero, analyticOrderAt_eq_top]
  refine ⟨fun h ↦ h.elim (fun hn ↦ hn hA) (fun hn ↦ hn h₀), fun h ↦ ?_⟩
  have hmem : ∀ᶠ w in 𝓝[≠] z, w ∈ u.diagonalPoints i :=
    ((h.and hzero).mono fun w hw ↦ hw.2.mp hw.1).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, hw, hn⟩ := (hmem.and (u.eventually_notMem_diagonalPoints i hz)).exists
  exact hn hw

/-- The signed relative intersection is the sum of the analytic orders over the
finitely many interior points mapping to the chosen diagonal. -/
theorem trineIntersection_eq_sum_diagonalMultiplicity (u : TrineHolomorphicDisc) (i : Fin 3) :
    trineIntersection u.relClass i =
      ∑ z ∈ (u.finite_diagonalPoints i).toFinset, (u.diagonalMultiplicity i z : ℤ) := by
  let f := extendedDiagonalFactors u i
  let a := ContinuousMap.fst.comp f
  let b := ContinuousMap.snd.comp f
  let F := u.pairMap ≫ trineDiagonalPairMap i
  have hS : {z | a z = b z} = u.diagonalPoints i := extendedDiagonalFactors_coincidences u i
  have hfin : {z | a z = b z}.Finite := hS ▸ u.finite_diagonalPoints i
  have hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1 := hS ▸ fun _ hz ↦ hz.1
  have hF (z : TopCat.disk.{0} 2) :
      TopPair.Hom.fst F z = roundSpherePair a b (diskComplexParameter z) := by
    have hd := extendedDiagonalFactors_on_disc u i (diskComplexParameter_mem z)
    dsimp only [F]
    rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst]
    change trineDiagonalProjection i (TopPair.Hom.fst u.pairMap z) = _
    rw [u.pairMap_fst_apply, u.diagonalProjection_round]
    change _ = (OnePoint.homeomorphSphere (extendedDiagonalFactors u i (diskComplexParameter z)).1,
      OnePoint.homeomorphSphere (extendedDiagonalFactors u i (diskComplexParameter z)).2)
    rw [hd]
  have hA (z : ℂ) (hz : z ∈ {z | a z = b z}) :
      AnalyticAt ℂ (sphereChartDifference a b z) z := by
    rw [hS] at hz
    exact (u.analyticAt_diagonalDifference i hz).congr
      (extendedDiagonalDifference_eventuallyEq u i hz).symm
  have hsum := diagonalRelativeDegree_eq_neg_sum_orders F a b hF hfin hD hA
  have hfin' : hfin.toFinset = (u.finite_diagonalPoints i).toFinset := by
    ext z
    simp only [Finite.mem_toFinset, hS]
  have hcoord :
      trineIntersection u.relClass i =
        -diagonalRelativeDegree (TopPair.singularHomologyMap F intCoeffs 2 standardDiskClass) := by
    rw [relClass, map_neg]
    change -((TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 ≫
      diagonalRelativeDegree) (((singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
      TopPair.singularHomologyMap u.pairMap intCoeffs 2).hom 1)) = _
    simp only [F, standardDiskClass, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
  rw [hcoord, hsum, neg_neg, hfin']
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  exact congrArg Int.ofNat (analyticOrderNatAt_congr
    (extendedDiagonalDifference_eventuallyEq u i ((u.finite_diagonalPoints i).mem_toFinset.1 hz)))

/-- Every diagonal intersection coordinate of a product-holomorphic trine disc is nonnegative. -/
theorem trineIntersection_nonneg (u : TrineHolomorphicDisc) (i : Fin 3) :
    0 ≤ trineIntersection u.relClass i := by
  rw [u.trineIntersection_eq_sum_diagonalMultiplicity i]
  exact Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _

/-- A diagonal intersection coordinate vanishes exactly when the whole closed disc
avoids that diagonal. -/
theorem trineIntersection_eq_zero_iff_avoids_diagonal (u : TrineHolomorphicDisc) (i : Fin 3) :
    trineIntersection u.relClass i = 0 ↔
      ∀ z ∈ closedBall (0 : ℂ) 1, trineDiagonalProjection i (u.round z) ∈ offDiagonal := by
  rw [u.trineIntersection_eq_sum_diagonalMultiplicity i,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Int.natCast_nonneg _)]
  constructor
  · intro h z hz he
    have he' : (u.diagonalFactors i z).1 = (u.diagonalFactors i z).2 := by
      rw [u.diagonalProjection_round] at he
      exact OnePoint.homeomorphSphere.injective he
    have hz' : ‖z‖ ≠ 1 := fun hn ↦
      u.diagonalFactors_ne_on_boundary i (mem_sphere_zero_iff_norm.2 hn) he'
    have hm : z ∈ u.diagonalPoints i :=
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne hz'), he'⟩
    have hpos := u.one_le_diagonalMultiplicity i hm
    have hzero := h z ((u.finite_diagonalPoints i).mem_toFinset.2 hm)
    exact (Nat.ne_of_gt hpos) (Int.ofNat_eq_zero.1 hzero)
  · intro h z hz
    have hm := (u.finite_diagonalPoints i).mem_toFinset.1 hz
    have he := h z (ball_subset_closedBall hm.1)
    rw [u.diagonalProjection_round] at he
    exact (he (congrArg OnePoint.homeomorphSphere hm.2)).elim

/-- A product-holomorphic trine disc of total diagonal intersection one represents
one of the three diagonal basis classes. -/
theorem exists_relClass_eq_trineDiagonalBasis (u : TrineHolomorphicDisc)
    (hsum : ∑ i, trineIntersection u.relClass i = 1) :
    ∃ i, u.relClass = trineDiagonalBasis i :=
  exists_eq_trineDiagonalBasis_of_nonneg_of_sum_eq_one u.relClass u.trineIntersection_nonneg hsum

end JainFirst.TrineHolomorphicDisc
