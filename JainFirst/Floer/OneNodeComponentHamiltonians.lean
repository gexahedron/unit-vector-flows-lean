module

public import JainFirst.Floer.OneNodeHamiltonianCoordinates
public import JainFirst.Floer.StableEndPerturbations
public import JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.StableEndPerturbations
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Fixed triangle Hamiltonians with a common cylindrical region

A smooth cutoff keeps the radial Hamiltonian at each external end and inserts
the common unary form throughout the node-facing collar. The cutoff bounds
use the fixed gap between the two punctures in Cayley coordinates.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

private def rootBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def childBump : ContDiffBump (0 : ℂ) :=
  ⟨5 / 4, 2, by norm_num, by norm_num⟩

private def scaledOffset (z : ℂ) : ℂ := oneNodeCayleyGap⁻¹ • oneNodeRootCoordinate z

private theorem norm_scaledOffset (z : ℂ) : ‖scaledOffset z‖ =
    ‖oneNodeRootCoordinate z‖ / oneNodeCayleyGap := by
  rw [scaledOffset, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr oneNodeCayleyGap_pos), div_eq_inv_mul]

/-- Coefficient of the common nodal form on the root or child triangle. -/
def oneNodeComponentNodalWeight (i : Fin 2) (z : ℂ) : ℝ :=
  Fin.cases (rootBump (scaledOffset z)) (fun _ ↦ 1 - childBump (scaledOffset z)) i

private theorem componentNodalWeight_contDiffAt (i : Fin 2) {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ (oneNodeComponentNodalWeight i) z := by
  have h : ContDiffAt ℝ ∞ scaledOffset z :=
    (oneNodeRootCoordinate_contDiffAt hz).const_smul _
  fin_cases i
  · exact rootBump.contDiffAt.comp z h
  · exact contDiffAt_const.sub (childBump.contDiffAt.comp z h)

theorem oneNodeComponentNodalWeight_root_one {z : ℂ}
    (hz : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) :
    oneNodeComponentNodalWeight 0 z = 1 := by
  change rootBump (scaledOffset z) = 1
  apply rootBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_scaledOffset, div_le_iff₀ oneNodeCayleyGap_pos]
  change ‖oneNodeRootCoordinate z‖ ≤ 1 / 2 * oneNodeCayleyGap
  linarith

theorem oneNodeComponentNodalWeight_root_zero {z : ℂ}
    (hz : 3 * oneNodeCayleyGap / 4 ≤ ‖oneNodeRootCoordinate z‖) :
    oneNodeComponentNodalWeight 0 z = 0 := by
  change rootBump (scaledOffset z) = 0
  apply rootBump.zero_of_le_dist
  rw [dist_zero_right, norm_scaledOffset, le_div_iff₀ oneNodeCayleyGap_pos]
  change 3 / 4 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖
  linarith

theorem oneNodeComponentNodalWeight_child_one {z : ℂ}
    (hz : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) :
    oneNodeComponentNodalWeight 1 z = 1 := by
  have h : childBump (scaledOffset z) = 0 := by
    apply childBump.zero_of_le_dist
    rw [dist_zero_right, norm_scaledOffset, le_div_iff₀ oneNodeCayleyGap_pos]
    exact hz
  change 1 - childBump (scaledOffset z) = 1
  simp [h]

theorem oneNodeComponentNodalWeight_child_zero {z : ℂ}
    (hz : ‖oneNodeRootCoordinate z‖ ≤ 5 * oneNodeCayleyGap / 4) :
    oneNodeComponentNodalWeight 1 z = 0 := by
  have h : childBump (scaledOffset z) = 1 := by
    apply childBump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_scaledOffset, div_le_iff₀ oneNodeCayleyGap_pos]
    change ‖oneNodeRootCoordinate z‖ ≤ 5 / 4 * oneNodeCayleyGap
    linarith
  change 1 - childBump (scaledOffset z) = 0
  simp [h]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual unary neck perturbation for a strip pair. -/
def oneNodeNeckPolygonData (D : StripData form) : PolygonData oneNodeNeckDomain form :=
  UnaryStrip.polygonData D oneNodeNeckDomain

theorem oneNodeNeckPolygonData_form (D : StripData form) (z v : ℂ) (x : M) :
    (oneNodeNeckPolygonData D).hamiltonianForm z x v = oneNodeNeckForm D.hamiltonian z v x := by
  rw [oneNodeNeckPolygonData, PolygonData.hamiltonianForm_apply, UnaryStrip.polygonData_oneForm]
  unfold oneNodeNeckForm oneNodeNeckTime
  rfl

theorem oneNodeNeckPolygonData_tangent (D : StripData form) {z : ℂ}
    (hz : z ∈ oneNodeNeckDomain.surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeNeckPolygonData D).hamiltonianForm z x (Complex.I * z) = 0 := by
  let g := (normalizeUnaryDomain oneNodeNeckDomain).symm
  have hg : ∀ i, g.toFun (oneNodeNeckDomain.puncture i) = canonicalDomain.puncture i :=
    (normalizeUnaryDomain oneNodeNeckDomain).inv_puncture (normalizeUnaryDomain_puncture oneNodeNeckDomain)
  have hm := oneNodeNeckDomain.mapsTo_surface_of_punctures g hg hz
  obtain ⟨r, hr⟩ := g.fderivWithin_boundary_tangent hb
  have hd := unaryTime_differential_automorphism oneNodeNeckDomain canonicalDomain g hg hz (Complex.I * z)
  rw [hr, map_smul, StableEndHamiltonians.canonicalTime_tangent hm (g.boundary hb), smul_zero] at hd
  rw [oneNodeNeckPolygonData_form, oneNodeNeckForm, oneNodeNeckTime, ← hd, zero_mul]

theorem oneNodeRadialTriangle_tangent (P : Fin 3 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hb : z ∈ discBoundary) (x : M) :
    (StableEndHamiltonians.stablePolygonData normalizedTriangle P J hJ).hamiltonianForm z x
      (Complex.I * z) = 0 := by
  let A := StableEndHamiltonians.stableRadialEnds normalizedTriangle
  rw [StableEndHamiltonians.stablePolygonData, PolygonData.hamiltonianForm_apply,
    StableEndHamiltonians.polygonData_eval]
  simp only [StableEndHamiltonians.oneForm, sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hnear : dist z (normalizedTriangle.puncture i) ≤ 3 * A.radius
  · simp [StableEndHamiltonians.endCovector, StableEndHamiltonians.endTime_tangent normalizedTriangle i hz hb
        (hnear.trans_lt A.radius_lt)]
  · have hzero : StableEndHamiltonians.endBump (normalizedTriangle.puncture i)
        (StableEndHamiltonians.stableRadialEnds normalizedTriangle).radius z = 0 :=
      StableEndHamiltonians.endBump_zero A.radius_pos (le_of_not_ge hnear)
    simp [StableEndHamiltonians.endCovector, hzero]

private def triangleHamiltonianForm (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let a := oneNodeComponentNodalWeight 0 z
  let b := oneNodeComponentNodalWeight 1 z
  (1 - a - b) • R.hamiltonianForm z x + a • Nin.hamiltonianForm z x + b • Nout.hamiltonianForm z x

private theorem triangleHamiltonianForm_smooth (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ triangleHamiltonianForm R Nin Nout p.1 p.2 v)
      (normalizedTriangle.surface ×ˢ univ) := by
  let S : Set (ℂ × M) := normalizedTriangle.surface ×ˢ univ
  have hw (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ oneNodeComponentNodalWeight i p.1) S := by
    have h : ContDiffOn ℝ ∞ (oneNodeComponentNodalWeight i) normalizedTriangle.surface :=
      fun _ hz ↦ (componentNodalWeight_contDiffAt i (contour_ne_one hz)).contDiffWithinAt
    exact h.contMDiffOn.comp contMDiffOn_fst (fun _ hp ↦ hp.1)
  have hn (N : PolygonData oneNodeNeckDomain form) :
      ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ N.hamiltonianForm p.1 p.2 v) S :=
    (hamiltonianForm_smooth N v).mono (prod_mono oneNodeTriangle_surface_subset_neck subset_rfl)
  have hc := ((contMDiffOn_const (c := (1 : ℝ))).sub (hw 0)).sub (hw 1)
  refine (((hc.mul (hamiltonianForm_smooth R v)).add ((hw 0).mul (hn Nin))).add
    ((hw 1).mul (hn Nout))).congr fun p _ ↦ ?_
  simp [triangleHamiltonianForm, smul_eq_mul]

/-- Attach the two cylindrical forms to the same fixed triangle data. -/
def oneNodeComponentPolygonData (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j)
    (hA : Pairwise fun j k ↦ Disjoint ((A j).toFun '' endHalfStrip (decide (j = 0)))
      ((A k).toFun '' endHalfStrip (decide (k = 0)))) : PolygonData normalizedTriangle form where
  hamiltonianReal z x := triangleHamiltonianForm R Nin Nout z x 1
  hamiltonianImag z x := triangleHamiltonianForm R Nin Nout z x Complex.I
  smoothReal := triangleHamiltonianForm_smooth R Nin Nout 1
  smoothImag := triangleHamiltonianForm_smooth R Nin Nout Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := A
  separatedEnds := hA

@[simp] theorem oneNodeComponentPolygonData_endChart (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) (j : Fin 3) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).endChart j = A j := by
  unfold oneNodeComponentPolygonData
  rfl

@[simp] theorem oneNodeComponentPolygonData_complexStructure (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) (z : ℂ) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).complexStructure z = J := by
  unfold oneNodeComponentPolygonData
  rfl

private theorem oneNodeComponentPolygonData_form (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) (z : ℂ) (x : M) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).hamiltonianForm z x =
      triangleHamiltonianForm R Nin Nout z x := by
  ext v
  let F := triangleHamiltonianForm R Nin Nout z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * F 1 + v.im * F Complex.I = F v
  calc
    _ = F (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg F hv

theorem oneNodeComponentPolygonData_input (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) {z : ℂ}
    (hz : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).hamiltonianForm z x = Nin.hamiltonianForm z x := by
  have ha := oneNodeComponentNodalWeight_root_one hz
  have hb := oneNodeComponentNodalWeight_child_zero (hz.trans (by linarith [oneNodeCayleyGap_pos]))
  simp [oneNodeComponentPolygonData_form, triangleHamiltonianForm, ha, hb]

theorem oneNodeComponentPolygonData_output (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) {z : ℂ}
    (hz : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).hamiltonianForm z x = Nout.hamiltonianForm z x := by
  have ha := oneNodeComponentNodalWeight_root_zero ((by linarith [oneNodeCayleyGap_pos] :
    3 * oneNodeCayleyGap / 4 ≤ 2 * oneNodeCayleyGap).trans hz)
  have hb := oneNodeComponentNodalWeight_child_one hz
  simp [oneNodeComponentPolygonData_form, triangleHamiltonianForm, ha, hb]

theorem oneNodeComponentPolygonData_external (R : PolygonData normalizedTriangle form)
    (Nin Nout : PolygonData oneNodeNeckDomain form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA) {z : ℂ}
    (hlo : 3 * oneNodeCayleyGap / 4 ≤ ‖oneNodeRootCoordinate z‖)
    (hhi : ‖oneNodeRootCoordinate z‖ ≤ 5 * oneNodeCayleyGap / 4) (x : M) :
    (oneNodeComponentPolygonData R Nin Nout J hJ A hA).hamiltonianForm z x = R.hamiltonianForm z x := by
  simp [oneNodeComponentPolygonData_form, triangleHamiltonianForm,
    oneNodeComponentNodalWeight_root_zero hlo, oneNodeComponentNodalWeight_child_zero hhi]

theorem oneNodeComponentPolygonData_tangent (R : PolygonData normalizedTriangle form)
    (Din Dout : StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (A : ∀ j, StripLikeEnd normalizedTriangle j) (hA)
    (hR : ∀ z ∈ normalizedTriangle.surface, z ∈ discBoundary → ∀ x,
      R.hamiltonianForm z x (Complex.I * z) = 0)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeComponentPolygonData R (oneNodeNeckPolygonData Din) (oneNodeNeckPolygonData Dout) J hJ A hA).hamiltonianForm
      z x (Complex.I * z) = 0 := by
  simp [oneNodeComponentPolygonData_form, triangleHamiltonianForm, hR z hz hb x,
    oneNodeNeckPolygonData_tangent Din (oneNodeTriangle_surface_subset_neck hz) hb x,
    oneNodeNeckPolygonData_tangent Dout (oneNodeTriangle_surface_subset_neck hz) hb x]

end JainFirst.NativeInterface.V2
