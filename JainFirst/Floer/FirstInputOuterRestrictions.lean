module

public import JainFirst.Floer.FirstInputOuterHamiltonians
import all JainFirst.Floer.FirstInputOuterHamiltonians
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.OneNodeHamiltonianPatches
import all JainFirst.Floer.TwoInputFirstSewing
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Exact end matching and boundary vanishing on the enlarged first sewing interval. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

variable (P : O → O → StripData form) (Z : Fin 4 → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3)

private abbrev firstRoot := twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ
private abbrev firstChild := twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ
private abbrev firstNodalStrip := pathStripData P (oneNodeRootLabels Z) 1
private abbrev firstNeck := oneNodeNeckPolygonData (firstNodalStrip P Z)

private theorem rawFirst_nodal_strip :
    pathStripData P (oneNodeChildLabels Z) 0 = firstNodalStrip P Z := rfl

@[simp] theorem twoInputRawFirstParentPolygonData_endChart (i : Fin 4) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).endChart i =
      oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
        (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i := by
  unfold twoInputRawFirstParentPolygonData rawFirstPolygonData
  rfl

@[simp] theorem twoInputRawFirstParentPolygonData_complexStructure (z : ℂ) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).complexStructure z = J := by
  unfold twoInputRawFirstParentPolygonData rawFirstPolygonData
  rfl

private theorem twoInputRawFirstParentPolygonData_form (z : ℂ) (x : M) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).hamiltonianForm z x =
      rawFirstHamiltonianForm (firstRoot P Z J hJ) (firstChild P Z J hJ) (firstNeck P Z) s hs z x := by
  ext v
  let F := rawFirstHamiltonianForm (firstRoot P Z J hJ) (firstChild P Z J hJ) (firstNeck P Z) s hs z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * F 1 + v.im * F Complex.I = F v
  calc
    _ = F (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg F hv

private theorem twoInputRawFirstParentPolygonData_root {z : ℂ}
    (hz : z ∈ (oneNodeRawParentDomain s hs hlim).surface)
    (hlo : 2 * oneNodeCayleyGap * s ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).hamiltonianForm z x =
      (firstRoot P Z J hJ).hamiltonianForm z x := by
  let g := oneNodeChildGauge s hs
  let w := g.invFun z
  let N := firstNeck P Z
  have hw : w ∈ normalizedTriangle.surface := oneNodeRawChild_inv_mapsTo_surface s hs hlim hz
  have hg : g.toFun w = z := g.inverse.2 hz.1
  have hn : ‖oneNodeRootCoordinate z‖ = s * ‖oneNodeRootCoordinate w‖ := by
    rw [← hg, oneNodeChildGauge_norm_rootCoordinate hs hw.1 (contour_ne_one hw)]
  have hlo' : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate w‖ := by
    rw [hn, mul_comm (2 * oneNodeCayleyGap)] at hlo
    exact le_of_mul_le_mul_left hlo hs
  have hChild : ((firstChild P Z J hJ).hamiltonianForm w x).comp (fderivWithin ℝ g.invFun closedDisc z) =
      N.hamiltonianForm z x := by
    ext v
    have hwide := twoInputTrianglePolygonData_output P (oneNodeChildLabels Z) J hJ hlo' x
    rw [rawFirst_nodal_strip] at hwide
    rw [ContinuousLinearMap.comp_apply, show (firstChild P Z J hJ).hamiltonianForm w x = N.hamiltonianForm w x from hwide]
    have h := oneNodeNeckForm_childGauge (firstNodalStrip P Z).hamiltonian s hs
      (oneNodeTriangle_surface_subset_neck hw) (fderivWithin ℝ g.invFun closedDisc z v) x
    rw [← oneNodeNeckPolygonData_form, ← oneNodeNeckPolygonData_form] at h
    have hder := inverse_differential g.symm hz.1 v
    change fderivWithin ℝ g.toFun closedDisc w (fderivWithin ℝ g.invFun closedDisc z v) = v at hder
    change N.hamiltonianForm (g.toFun w) x
      (fderivWithin ℝ g.toFun closedDisc w (fderivWithin ℝ g.invFun closedDisc z v)) = _ at h
    rw [hg, hder] at h
    exact h.symm
  rw [twoInputRawFirstParentPolygonData_form]
  change _ + ((firstChild P Z J hJ).hamiltonianForm w x).comp (fderivWithin ℝ g.invFun closedDisc z)
    - N.hamiltonianForm z x = _
  rw [hChild, add_sub_cancel_right]

private theorem twoInputRawFirstParentPolygonData_child {z : ℂ}
    (hhi : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).hamiltonianForm z x =
      let g := oneNodeChildGauge s hs
      ((firstChild P Z J hJ).hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z) := by
  rw [twoInputRawFirstParentPolygonData_form]
  have h := twoInputTrianglePolygonData_input_one P (oneNodeRootLabels Z) J hJ hhi x
  simp [rawFirstHamiltonianForm, firstRoot, h]

theorem twoInputRawFirstParentPolygonData_tangent {z : ℂ}
    (hz : z ∈ (oneNodeRawParentDomain s hs hlim).surface) (hb : z ∈ discBoundary) (x : M) :
    (twoInputRawFirstParentPolygonData P Z J hJ s hs hlim).hamiltonianForm z x (Complex.I * z) = 0 := by
  let g := oneNodeChildGauge s hs
  obtain ⟨r, hr⟩ := g.symm.fderivWithin_boundary_tangent hb
  have hC : (firstChild P Z J hJ).hamiltonianForm (g.invFun z) x
      (fderivWithin ℝ g.invFun closedDisc z (Complex.I * z)) = 0 := by
    change (firstChild P Z J hJ).hamiltonianForm _ _
      (fderivWithin ℝ g.symm.toFun _ _ _) = _
    rw [hr, map_smul]
    change r • ((firstChild P Z J hJ).hamiltonianForm (g.invFun z) x) (Complex.I * g.invFun z) = _
    have h := twoInputTrianglePolygonData_tangent P (oneNodeChildLabels Z) J hJ
      (oneNodeRawChild_inv_mapsTo_surface s hs hlim hz) (g.boundary_inv hb) x
    rw [show ((firstChild P Z J hJ).hamiltonianForm (g.invFun z) x) (Complex.I * g.invFun z) = 0 from h, smul_zero]
  have hR := twoInputTrianglePolygonData_tangent P (oneNodeRootLabels Z) J hJ
    (oneNodeRawParent_surface_subset_root s hs hlim hz) hb x
  have hN := oneNodeNeckPolygonData_tangent (firstNodalStrip P Z)
    (oneNodeTriangle_surface_subset_neck (oneNodeRawParent_surface_subset_root s hs hlim hz)) hb x
  rw [twoInputRawFirstParentPolygonData_form]
  simp [rawFirstHamiltonianForm, hR, hC, hN, g]

private theorem rawFirstEndChart_differential
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let A := twoInputTriangleEndChart (oneNodeEndMark i)
    let g := oneNodeGauge (oneNodeEndVertex i) s hs
    let U := endHalfStrip (decide (i = 0))
    let B := oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i
    fderivWithin ℝ B.toFun U q v =
      fderivWithin ℝ g.toFun closedDisc (A.toFun q) (fderivWithin ℝ A.toFun U q v) := by
  intro A g U B
  have hU : U = endHalfStrip (decide (oneNodeEndMark i = 0)) := inherited_halfStrip i
  have ha : ContDiffOn ℝ ∞ A.toFun U := by rw [hU]; exact A.smooth
  have hm : MapsTo A.toFun U closedDisc := by
    rw [hU]
    exact fun _ hp ↦ (A.mapsTo_surface hp).1
  have he : EqOn B.toFun (g.toFun ∘ A.toFun) U :=
    fun p _ ↦ oneNodeRawTransportedEndChart_apply s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i p
  have hc := fderivWithin_comp q (g.differentiableWithinAt_closedDisc (hm hq))
    ((ha q hq).differentiableWithinAt (by simp)) hm (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℂ ↦ D v) ((fderivWithin_congr' he hq).trans hc)

/-- All four prescribed strip Hamiltonians are retained on the whole enlarged interval. -/
theorem twoInputRawFirstParentPolygonData_matchesEnds
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) (v : ℝ × ℝ) :
    let Q := twoInputRawFirstParentPolygonData P Z J hJ s hs hlim
    let B := Q.endChart i
    Q.hamiltonianForm (B.toFun q) x
      (fderivWithin ℝ B.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P Z i).hamiltonian (q.2, x) := by
  let A := twoInputTriangleEndChart (oneNodeEndMark i)
  let D := twoInputRawFirstParentPolygonData P Z J hJ s hs hlim
  let B := oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i
  let U := endHalfStrip (decide (i = 0))
  let w := A.toFun q
  let z := B.toFun q
  have hz := B.mapsTo_surface hq
  have hU : U = endHalfStrip (decide (oneNodeEndMark i = 0)) := inherited_halfStrip i
  have hq' := inherited_halfStrip i ▸ hq
  have hw := A.mapsTo_surface hq'
  have hB := oneNodeRawTransportedEndChart_apply s hs hlim (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) i q
  change z = (oneNodeGauge (oneNodeEndVertex i) s hs).toFun w at hB
  dsimp only
  rw [twoInputRawFirstParentPolygonData_endChart]
  change D.hamiltonianForm z x (fderivWithin ℝ B.toFun U q v) = _
  rw [rawFirstEndChart_differential s hs hlim i hq v]
  by_cases hv : oneNodeEndVertex i = 0
  · have hregion := oneNodeRawTransportedEndChart_root_above_neck s hs hlim
      (fun _ ↦ twoInputTriangleEndChart) (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) hv hq
    have hmul := mul_lt_mul_of_pos_left hlim (mul_pos two_pos oneNodeCayleyGap_pos)
    have hLo : 2 * oneNodeCayleyGap * s ≤ ‖oneNodeRootCoordinate z‖ := by
      change 3 * oneNodeCayleyGap / 4 < ‖oneNodeRootCoordinate z‖ at hregion
      linarith [oneNodeCayleyGap_pos]
    rw [hv] at hB
    change z = w at hB
    rw [twoInputRawFirstParentPolygonData_root P Z J hJ s hs hlim hz hLo x]
    change ((firstRoot P Z J hJ).hamiltonianForm z x)
      (fderivWithin ℝ (oneNodeGauge (oneNodeEndVertex i) s hs).toFun closedDisc w
        (fderivWithin ℝ A.toFun U q v)) = _
    rw [hB, hv, hU]
    have hd : fderivWithin ℝ (oneNodeGauge 0 s hs).toFun closedDisc w = ContinuousLinearMap.id ℝ ℂ := by
      change fderivWithin ℝ id closedDisc w = _
      have hUnique : UniqueDiffOn ℝ closedDisc := by
        apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
        exact ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
      exact (hasFDerivAt_id w).hasFDerivWithinAt.fderivWithin (hUnique _ hw.1)
    rw [hd, ContinuousLinearMap.id_apply]
    have he := (twoInputTrianglePolygonData_matchesEnds P (oneNodeRootLabels Z) J hJ hP
      (oneNodeEndMark i) hq' x).1 v
    rw [twoInputTrianglePolygonData_endChart] at he
    have hPair : pathStripData P (oneNodeRootLabels Z) (oneNodeEndMark i) = pathStripData P Z i := by
      fin_cases i <;> first | rfl | exfalso; exact (by decide : (1 : Fin 2) ≠ 0) hv
    rw [hPair] at he
    exact he
  · have hv' : oneNodeEndVertex i = 1 := by omega
    have hregion := oneNodeRawTransportedEndChart_child_below_neck s hs hlim
      (fun _ ↦ twoInputTriangleEndChart) (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) hv' hq
    change ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 2 at hregion
    rw [hv'] at hB
    let g := oneNodeChildGauge s hs
    change z = g.toFun w at hB
    rw [twoInputRawFirstParentPolygonData_child P Z J hJ s hs hlim hregion.le x]
    change ((firstChild P Z J hJ).hamiltonianForm (g.invFun z) x)
      (fderivWithin ℝ g.invFun closedDisc z
        (fderivWithin ℝ (oneNodeGauge (oneNodeEndVertex i) s hs).toFun closedDisc w
          (fderivWithin ℝ A.toFun U q v))) = _
    rw [hB, hv', hU]
    have hinv := g.inverse.1 hw.1
    have hder := inverse_differential g hw.1
      (fderivWithin ℝ A.toFun (endHalfStrip (decide (oneNodeEndMark i = 0))) q v)
    change (firstChild P Z J hJ).hamiltonianForm (g.invFun (g.toFun w)) x
      (fderivWithin ℝ g.invFun closedDisc (g.toFun w)
        (fderivWithin ℝ g.toFun closedDisc w _)) = _
    rw [hinv, hder]
    have he := (twoInputTrianglePolygonData_matchesEnds P (oneNodeChildLabels Z) J hJ hP
      (oneNodeEndMark i) hq' x).1 v
    rw [twoInputTrianglePolygonData_endChart] at he
    have hPair : pathStripData P (oneNodeChildLabels Z) (oneNodeEndMark i) = pathStripData P Z i := by
      fin_cases i <;> first | rfl | exfalso; exact (by decide : (0 : Fin 2) ≠ 1) hv'
    rw [hPair] at he
    exact he

end JainFirst.NativeInterface.V2
