module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
public import JainFirst.J0TriangleComparisonConstruction
import all JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
import all JainFirst.J0TriangleComparisonConstruction

/-! The local analytic contact order is the projective wedge order of actual lifts. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem analyticAt_mulVec_fixed (G : Matrix (Fin 2) (Fin 2) ℂ) {x : ℂ → Fin 2 → ℂ}
    {z : ℂ} (hx : ∀ k, AnalyticAt ℂ (fun w ↦ x w k) z) (k : Fin 2) :
    AnalyticAt ℂ (fun w ↦ (G *ᵥ x w) k) z := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  exact (analyticAt_const.mul (hx 0)).add (analyticAt_const.mul (hx 1))

private theorem affine_chart_homogeneous {x : ℂ → Fin 2 → ℂ} {z : ℂ} {p : OnePoint ℂ}
    (hx : ∀ k, AnalyticAt ℂ (fun w ↦ x w k) z) (hx0 : x z ≠ 0) (hp : sphereOfHomogeneous (x z) = p)
    (G : GL (Fin 2) ℂ) (hG : ∀ q ∈ (chartAt ℂ p).source, G • q = ((chartAt ℂ p q : ℂ) : OnePoint ℂ)) :
    (G.val *ᵥ x z) 1 ≠ 0 ∧
    (fun w ↦ chartAt ℂ p (sphereOfHomogeneous (x w))) =ᶠ[𝓝 z]
      (fun w ↦ (G.val *ᵥ x w) 0 / (G.val *ᵥ x w) 1) := by
  have hm : sphereOfHomogeneous (x z) ∈ (chartAt ℂ p).source := by rw [hp]; exact mem_chart_source ℂ p
  have hn : (G.val *ᵥ x z) 1 ≠ 0 := by
    intro he
    have he' := (sphereOfHomogeneous_mulVec G hx0).trans (hG _ hm)
    rw [sphereOfHomogeneous_of_ne (generalLinear_mulVec_ne_zero G hx0),
      OnePoint.equivProjectivization_symm_apply_mk, ite_eq_left he] at he'
    exact OnePoint.coe_ne_infty _ he'.symm
  refine ⟨hn, ?_⟩
  have hsrc := (contMDiffAt_sphereOfHomogeneous hx hx0).continuousAt.eventually
    ((chartAt ℂ p).open_source.mem_nhds hm)
  have hnonzero := (continuousAt_pi.2 fun i ↦ (hx i).continuousAt).eventually_ne hx0
  have hden := (analyticAt_mulVec_fixed G.val hx 1).continuousAt.eventually_ne hn
  filter_upwards [hsrc, hnonzero, hden] with w hw hnon hw1
  have h := (sphereOfHomogeneous_mulVec G hnon).trans (hG _ hw)
  rw [sphereOfHomogeneous_of_ne (generalLinear_mulVec_ne_zero G hnon),
    OnePoint.equivProjectivization_symm_apply_mk, ite_eq_right hw1] at h
  exact OnePoint.coe_injective (by simpa only [div_eq_inv_mul] using h.symm)

/-- In a common chart at a collision, the difference of the actual two
sphere components has exactly the order of the homogeneous determinant. -/
theorem analyticOrderAt_chartDifference_eq_wedge
    {x y : ℂ → Fin 2 → ℂ} {z : ℂ} {p : OnePoint ℂ}
    (hx : ∀ k, AnalyticAt ℂ (fun w ↦ x w k) z) (hy : ∀ k, AnalyticAt ℂ (fun w ↦ y w k) z)
    (hx0 : x z ≠ 0) (hy0 : y z ≠ 0)
    (hxp : sphereOfHomogeneous (x z) = p) (hyp : sphereOfHomogeneous (y z) = p) :
    analyticOrderAt (fun w ↦ chartAt ℂ p (sphereOfHomogeneous (y w)) -
      chartAt ℂ p (sphereOfHomogeneous (x w))) z =
      analyticOrderAt (fun w ↦ trineWedge (x w) (y w)) z := by
  obtain ⟨G, hG⟩ := chart_as_mobius p
  obtain ⟨hdx, hX⟩ := affine_chart_homogeneous hx hx0 hxp G hG
  obtain ⟨hdy, hY⟩ := affine_chart_homogeneous hy hy0 hyp G hG
  let c (w : ℂ) := -G.val.det / ((G.val *ᵥ x w) 1 * (G.val *ᵥ y w) 1)
  have hcz : c z ≠ 0 := div_ne_zero (neg_ne_zero.mpr G.det_ne_zero) (mul_ne_zero hdx hdy)
  have hc : AnalyticAt ℂ c z := analyticAt_const.div
    ((analyticAt_mulVec_fixed G.val hx 1).mul (analyticAt_mulVec_fixed G.val hy 1)) (mul_ne_zero hdx hdy)
  have hW : AnalyticAt ℂ (fun w ↦ trineWedge (x w) (y w)) z :=
    ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))
  have he : (fun w ↦ chartAt ℂ p (sphereOfHomogeneous (y w)) -
      chartAt ℂ p (sphereOfHomogeneous (x w))) =ᶠ[𝓝 z] (fun w ↦ c w * trineWedge (x w) (y w)) := by
    filter_upwards [hX, hY, (analyticAt_mulVec_fixed G.val hx 1).continuousAt.eventually_ne hdx,
      (analyticAt_mulVec_fixed G.val hy 1).continuousAt.eventually_ne hdy] with w hwx hwy hnx hny
    rw [hwy, hwx]
    dsimp only [c]
    rw [show -G.val.det / ((G.val *ᵥ x w) 1 * (G.val *ᵥ y w) 1) * trineWedge (x w) (y w) =
        - (G.val.det * trineWedge (x w) (y w)) / ((G.val *ᵥ x w) 1 * (G.val *ᵥ y w) 1) by ring,
      ← trineWedge_mulVec, trineWedge]
    field_simp [hnx, hny]
    ring
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hc hW, hc.analyticOrderAt_eq_zero.2 hcz, zero_add]

end JainFirst
