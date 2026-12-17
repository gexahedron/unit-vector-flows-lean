module

public import JainFirst.Floer.TwoInputTriangleHamiltonians
public import JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.SecondInputHamiltonianRegions

/-!
# Actual Hamiltonian sewing at the second input

Both component gauges are applied in the common normalized parent. The
parent one-form is the sum of the two pulled-back forms minus the one
common nodal form, expressed in the root gauge.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def pullbackForm {n : ℕ} {d : PolygonDomain n} (D : PolygonData d form)
    (g : DiscAutomorphism) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (D.hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z)

/-- Add the actual two component forms and remove the duplicated cylindrical form. -/
def secondInputSewnHamiltonianForm (R C : PolygonData normalizedTriangle form) (D : StripData form)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let gR := secondInputRootGauge r hr hr'
  let gC := secondInputChildGauge r hr hr'
  pullbackForm R gR z x + pullbackForm C gC z x -
    pullbackForm (oneNodeSecondNeckPolygonData D) gR z x

private theorem secondInputSewnHamiltonianForm_smooth (R C : PolygonData normalizedTriangle form)
    (D : StripData form) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ secondInputSewnHamiltonianForm R C D r hr hr' p.1 p.2 v)
      ((secondInputParent r hr hr').val.surface ×ˢ univ) := by
  let gR := secondInputRootGauge r hr hr'
  let gC := secondInputChildGauge r hr hr'
  have hR := secondInputRootGauge_inv_mapsTo_surface r hr hr'
  have hC := secondInputChildGauge_inv_mapsTo_surface r hr hr'
  have hN : MapsTo gR.symm.toFun (secondInputParent r hr hr').val.surface
      oneNodeSecondNeckDomain.surface := fun _ hz ↦ oneNodeTriangle_surface_subset_secondNeck (hR hz)
  have h₂ := hamiltonianForm_pullback_smooth (oneNodeSecondNeckPolygonData D) gR.symm hN v
  refine (((hamiltonianForm_pullback_smooth R gR.symm hR v).add
    (hamiltonianForm_pullback_smooth C gC.symm hC v)).sub h₂).congr fun p _ ↦ ?_
  simp [secondInputSewnHamiltonianForm, pullbackForm, DiscAutomorphism.symm, gR, gC]

/-- Second-input parent perturbations using the actual inherited charts. -/
def secondInputSewnPolygonData (R C : PolygonData normalizedTriangle form) (D : StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i)
    (hA : Pairwise fun i j ↦ Disjoint ((A i).toFun '' endHalfStrip (decide (i = 0)))
      ((A j).toFun '' endHalfStrip (decide (j = 0)))) : PolygonData (secondInputParent r hr hr').val form where
  hamiltonianReal z x := secondInputSewnHamiltonianForm R C D r hr hr' z x 1
  hamiltonianImag z x := secondInputSewnHamiltonianForm R C D r hr hr' z x Complex.I
  smoothReal := secondInputSewnHamiltonianForm_smooth R C D r hr hr' 1
  smoothImag := secondInputSewnHamiltonianForm_smooth R C D r hr hr' Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := A
  separatedEnds := hA

@[simp] theorem secondInputSewnPolygonData_endChart (R C : PolygonData normalizedTriangle form)
    (D : StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i)
    (hA) (i : Fin 4) :
    (secondInputSewnPolygonData R C D J hJ r hr hr' A hA).endChart i = A i := by
  unfold secondInputSewnPolygonData
  rfl

@[simp] theorem secondInputSewnPolygonData_complexStructure (R C : PolygonData normalizedTriangle form)
    (D : StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i)
    (hA) (z : ℂ) :
    (secondInputSewnPolygonData R C D J hJ r hr hr' A hA).complexStructure z = J := by
  unfold secondInputSewnPolygonData
  rfl

theorem secondInputSewnPolygonData_form (R C : PolygonData normalizedTriangle form)
    (D : StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i)
    (hA) (z : ℂ) (x : M) :
    (secondInputSewnPolygonData R C D J hJ r hr hr' A hA).hamiltonianForm z x =
      secondInputSewnHamiltonianForm R C D r hr hr' z x := by
  ext v
  let F := secondInputSewnHamiltonianForm R C D r hr hr' z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * F 1 + v.im * F Complex.I = F v
  calc
    _ = F (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg F hv

private theorem pullbackForm_tangent {n : ℕ} {d : PolygonDomain n}
    (D : PolygonData d form) (g : DiscAutomorphism)
    (hD : ∀ z ∈ d.surface, z ∈ discBoundary → ∀ x, D.hamiltonianForm z x (Complex.I * z) = 0)
    {z : ℂ} (hz : g.invFun z ∈ d.surface) (hb : z ∈ discBoundary) (x : M) :
    pullbackForm D g z x (Complex.I * z) = 0 := by
  obtain ⟨r, hr⟩ := g.symm.fderivWithin_boundary_tangent hb
  change D.hamiltonianForm (g.invFun z) x (fderivWithin ℝ g.symm.toFun closedDisc z (Complex.I * z)) = 0
  rw [hr, map_smul]
  change r • D.hamiltonianForm (g.invFun z) x (Complex.I * g.invFun z) = 0
  rw [hD _ hz (g.boundary_inv hb) x, smul_zero]

theorem secondInputSewnPolygonData_tangent (R C : PolygonData normalizedTriangle form)
    (D : StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i) (hA)
    (hR : ∀ z ∈ normalizedTriangle.surface, z ∈ discBoundary → ∀ x : M,
      R.hamiltonianForm z x (Complex.I * z) = 0)
    (hC : ∀ z ∈ normalizedTriangle.surface, z ∈ discBoundary → ∀ x : M,
      C.hamiltonianForm z x (Complex.I * z) = 0)
    {z : ℂ} (hz : z ∈ (secondInputParent r hr hr').val.surface) (hb : z ∈ discBoundary) (x : M) :
    (secondInputSewnPolygonData R C D J hJ r hr hr' A hA).hamiltonianForm z x (Complex.I * z) = 0 := by
  rw [secondInputSewnPolygonData_form]
  simp only [secondInputSewnHamiltonianForm, sub_apply, add_apply]
  rw [pullbackForm_tangent R _ hR (secondInputRootGauge_inv_mapsTo_surface r hr hr' hz) hb x,
    pullbackForm_tangent C _ hC (secondInputChildGauge_inv_mapsTo_surface r hr hr' hz) hb x,
    pullbackForm_tangent (oneNodeSecondNeckPolygonData D) _
      (fun _ h hb x ↦ oneNodeSecondNeckPolygonData_tangent D h hb x)
      (oneNodeTriangle_surface_subset_secondNeck (secondInputRootGauge_inv_mapsTo_surface r hr hr' hz)) hb x,
    add_zero, sub_zero]

private theorem sewnForm_eq_root (R C : PolygonData normalizedTriangle form) (D : StripData form)
    (hC : ∀ z ∈ normalizedTriangle.surface, 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ →
      ∀ x, C.hamiltonianForm z x = (oneNodeNeckPolygonData D).hamiltonianForm z x)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) {z : ℂ}
    (hz : z ∈ (secondInputParent r hr hr').val.surface)
    (hcut : 2 * oneNodeCayleyGap * secondInputDilation r hr ≤
      ‖oneNodeSecondRootCoordinate ((secondInputRootGauge r hr hr').invFun z)‖) (x : M) :
    secondInputSewnHamiltonianForm R C D r hr hr' z x =
      pullbackForm R (secondInputRootGauge r hr hr') z x := by
  let gR := secondInputRootGauge r hr hr'
  let gC := secondInputChildGauge r hr hr'
  let w := gC.invFun z
  have hw : w ∈ normalizedTriangle.surface := secondInputChildGauge_inv_mapsTo_surface r hr hr' hz
  have hW : gC.toFun w = z := gC.inverse.2 hz.1
  have hs := secondInputDilation_pos r hr
  have he := secondInputRelativeGauge_norm r hr hr' hw.1 (contour_ne_one hw)
  change ‖oneNodeSecondRootCoordinate (gR.invFun (gC.toFun w))‖ =
    secondInputDilation r hr * ‖oneNodeRootCoordinate w‖ at he
  rw [hW] at he
  change 2 * oneNodeCayleyGap * secondInputDilation r hr ≤ ‖oneNodeSecondRootCoordinate (gR.invFun z)‖ at hcut
  have hwcut : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate w‖ := by
    rw [he, mul_comm (2 * oneNodeCayleyGap)] at hcut
    exact le_of_mul_le_mul_left hcut hs
  have hc : pullbackForm C gC z x = pullbackForm (oneNodeSecondNeckPolygonData D) gR z x := by
    ext v
    change C.hamiltonianForm w x (fderivWithin ℝ gC.invFun closedDisc z v) =
      (oneNodeSecondNeckPolygonData D).hamiltonianForm (gR.invFun z) x
        (fderivWithin ℝ gR.invFun closedDisc z v)
    rw [hC w hw hwcut x]
    have h := secondInputRelativeGauge_neckForm D.hamiltonian r hr hr'
      (oneNodeTriangle_surface_subset_neck hw) (fderivWithin ℝ gC.invFun closedDisc z v) x
    dsimp only at h
    rw [← oneNodeSecondNeckPolygonData_form D, ← oneNodeNeckPolygonData_form D] at h
    change (oneNodeSecondNeckPolygonData D).hamiltonianForm (gR.invFun (gC.toFun w)) x
      (fderivWithin ℝ gR.invFun closedDisc (gC.toFun w)
        (fderivWithin ℝ gC.toFun closedDisc w (fderivWithin ℝ gC.invFun closedDisc z v))) =
      (oneNodeNeckPolygonData D).hamiltonianForm w x (fderivWithin ℝ gC.invFun closedDisc z v) at h
    have hv := inverse_differential gC.symm hz.1 v
    change fderivWithin ℝ gC.toFun closedDisc w (fderivWithin ℝ gC.invFun closedDisc z v) = v at hv
    rw [hW, hv] at h
    exact h.symm
  change pullbackForm R gR z x + pullbackForm C gC z x -
    pullbackForm (oneNodeSecondNeckPolygonData D) gR z x = pullbackForm R gR z x
  rw [hc, add_sub_cancel_right]

private theorem sewnForm_eq_child (R C : PolygonData normalizedTriangle form) (D : StripData form)
    (hR : ∀ z ∈ normalizedTriangle.surface, ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8 →
      ∀ x, R.hamiltonianForm z x = (oneNodeSecondNeckPolygonData D).hamiltonianForm z x)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) {z : ℂ}
    (hz : z ∈ (secondInputParent r hr hr').val.surface)
    (hcut : ‖oneNodeSecondRootCoordinate ((secondInputRootGauge r hr hr').invFun z)‖ ≤
      oneNodeCayleyGap / 8) (x : M) :
    secondInputSewnHamiltonianForm R C D r hr hr' z x =
      pullbackForm C (secondInputChildGauge r hr hr') z x := by
  have he := hR _ (secondInputRootGauge_inv_mapsTo_surface r hr hr' hz) hcut x
  simp [secondInputSewnHamiltonianForm, pullbackForm, he]

/-- The exact component restriction holds on all of the corresponding
second-input region, with the closed-disc derivatives of the actual gauges. -/
theorem secondInputSewnPolygonData_patch_form (R C : PolygonData normalizedTriangle form) (D : StripData form)
    (hR : ∀ z ∈ normalizedTriangle.surface, ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8 →
      ∀ x, R.hamiltonianForm z x = (oneNodeSecondNeckPolygonData D).hamiltonianForm z x)
    (hC : ∀ z ∈ normalizedTriangle.surface, 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ →
      ∀ x, C.hamiltonianForm z x = (oneNodeNeckPolygonData D).hamiltonianForm z x)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (A : ∀ i, StripLikeEnd (secondInputParent r hr hr').val i) (hA)
    (i : Fin 2) {z : ℂ} (hz : z ∈ secondInputComponentRegion r hr i) (x : M) (v : ℂ) :
    let Q := secondInputSewnPolygonData R C D J hJ r hr hr' A hA
    let g := secondInputComponentGauge r hr hr' i
    let T : PolygonData normalizedTriangle form := Fin.cases R (fun _ ↦ C) i
    Q.hamiltonianForm (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z v) = T.hamiltonianForm z x v := by
  dsimp only
  rw [secondInputSewnPolygonData_form]
  have hp := secondInputComponent_mapsTo_parent_surface r hr hr' i hz
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · let g := secondInputRootGauge r hr hr'
    change z ∈ secondInputRootRegion r hr at hz
    have hZ : z ∈ normalizedTriangle.surface := hz.1
    have hcut : 2 * oneNodeCayleyGap * secondInputDilation r hr ≤
        ‖oneNodeSecondRootCoordinate (g.invFun (g.toFun z))‖ := by
      rw [g.inverse.1 hZ.1]
      exact hz.2.le
    change g.toFun z ∈ (secondInputParent r hr hr').val.surface at hp
    change secondInputSewnHamiltonianForm R C D r hr hr' (g.toFun z) x
      (fderivWithin ℝ g.toFun closedDisc z v) = R.hamiltonianForm z x v
    rw [sewnForm_eq_root R C D hC r hr hr' hp hcut, pullbackForm, ContinuousLinearMap.comp_apply,
      g.inverse.1 hZ.1, inverse_differential g hZ.1 v]
  · let g := secondInputChildGauge r hr hr'
    change z ∈ secondInputChildRegion r hr at hz
    have hZ : z ∈ normalizedTriangle.surface := hz.1
    have hcut : ‖oneNodeSecondRootCoordinate ((secondInputRootGauge r hr hr').invFun (g.toFun z))‖ ≤
        oneNodeCayleyGap / 8 := by
      rw [secondInputRelativeGauge_norm r hr hr' hZ.1 (contour_ne_one hZ)]
      exact hz.2.le
    change g.toFun z ∈ (secondInputParent r hr hr').val.surface at hp
    change secondInputSewnHamiltonianForm R C D r hr hr' (g.toFun z) x
      (fderivWithin ℝ g.toFun closedDisc z v) = C.hamiltonianForm z x v
    rw [sewnForm_eq_child R C D hR r hr hr' hp hcut, pullbackForm, ContinuousLinearMap.comp_apply,
      g.inverse.1 hZ.1, inverse_differential g hZ.1 v]

end JainFirst.NativeInterface.V2.CommonOutputSewing
