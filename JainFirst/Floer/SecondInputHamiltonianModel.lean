module

public import JainFirst.Floer.SecondInputHamiltonianPatches
public import JainFirst.NativeInterface.V2.CommonOutputSewingEnds
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.CommonOutputSewingEnds
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# Labelled second-input perturbations

The parent is sewn from the same fixed triangle assignment used in the
first-input channel. The ordered root second-input and child output pairs
coincide, and the normalized gauges transport their common neck exactly.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The labels of the parent formed by sewing at the second input. -/
def secondInputParentLabels (X Y : Fin 3 → O) : Fin 4 → O :=
  ![X 0, X 1, Y 1, X 2]

/-- Recover the corresponding root triangle from the parent labels. -/
def secondInputRootLabels (Z : Fin 4 → O) : Fin 3 → O :=
  ![Z 0, Z 1, Z 3]

/-- Recover the corresponding child triangle from the parent labels. -/
def secondInputChildLabels (Z : Fin 4 → O) : Fin 3 → O :=
  ![Z 1, Z 2, Z 3]

@[simp] theorem secondInputRootLabels_parent (X Y : Fin 3 → O) :
    secondInputRootLabels (secondInputParentLabels X Y) = X := by
  funext i
  fin_cases i <;> rfl

theorem secondInputChildLabels_parent (X Y : Fin 3 → O) (hleft : X 1 = Y 0) (hright : X 2 = Y 2) :
    secondInputChildLabels (secondInputParentLabels X Y) = Y := by
  funext i
  fin_cases i
  · exact hleft
  · rfl
  · exact hright

private theorem parentLabels_components (Z : Fin 4 → O) :
    secondInputParentLabels (secondInputRootLabels Z) (secondInputChildLabels Z) = Z := by
  funext i
  fin_cases i <;> rfl

theorem secondInput_nodalPair_agrees (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) : pathStripData P X 2 = pathStripData P Y 0 := by
  change P (X 1) (X 2) = P (Y 0) (Y 2)
  rw [hleft, hright]

/-- Transport the actual selected charts of both fixed triangles. -/
def secondInputParentEndChart (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) :
    StripLikeEnd (secondInputParent r hr hr').val i :=
  secondInputTransportedEndChart (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) r hr hr' hs i

theorem secondInputParentEndChart_separated (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) :
    Pairwise fun i j ↦
      Disjoint ((secondInputParentEndChart r hr hr' hs i).toFun '' endHalfStrip (decide (i = 0)))
        ((secondInputParentEndChart r hr hr' hs j).toFun '' endHalfStrip (decide (j = 0))) :=
  secondInputTransportedEndChart_separated (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) r hr hr' hs

private theorem endGauge_eq_componentGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 2) :
    secondInputEndGauge r hr hr' i = secondInputComponentGauge r hr hr' i := by
  fin_cases i <;> rfl

theorem secondInputParentEndChart_apply (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) (q : ℝ × ℝ) :
    (secondInputParentEndChart r hr hr' hs i).toFun q =
      (secondInputComponentGauge r hr hr' (secondInputEndVertex i)).toFun
        ((twoInputTriangleEndChart (secondInputEndMark i)).toFun q) := by
  rw [← endGauge_eq_componentGauge]
  exact secondInputTransportedEndChart_apply (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) r hr hr' hs i q

/-- The actual positive second-input polygon datum with the inherited external ends. -/
def secondInputParentPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16) :
    PolygonData (secondInputParent r hr hr').val form :=
  secondInputSewnPolygonData (twoInputTrianglePolygonData P (secondInputRootLabels Z) J hJ)
    (twoInputTrianglePolygonData P (secondInputChildLabels Z) J hJ)
    (pathStripData P (secondInputRootLabels Z) 2) J hJ r hr hr'
    (secondInputParentEndChart r hr hr' hs) (secondInputParentEndChart_separated r hr hr' hs)

@[simp] theorem secondInputParentPolygonData_endChart (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) :
    (secondInputParentPolygonData P Z J hJ r hr hr' hs).endChart i = secondInputParentEndChart r hr hr' hs i := by
  unfold secondInputParentPolygonData
  exact secondInputSewnPolygonData_endChart _ _ _ J hJ r hr hr' _ _ i

@[simp] theorem secondInputParentPolygonData_complexStructure (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16) (z : ℂ) :
    (secondInputParentPolygonData P Z J hJ r hr hr' hs).complexStructure z = J := by
  unfold secondInputParentPolygonData
  exact secondInputSewnPolygonData_complexStructure _ _ _ J hJ r hr hr' _ _ z

theorem secondInputParentPolygonData_tangent (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16)
    {z : ℂ} (hz : z ∈ (secondInputParent r hr hr').val.surface) (hb : z ∈ discBoundary) (x : M) :
    (secondInputParentPolygonData P Z J hJ r hr hr' hs).hamiltonianForm z x (Complex.I * z) = 0 := by
  unfold secondInputParentPolygonData
  exact secondInputSewnPolygonData_tangent _ _ _ J hJ r hr hr' _ _
    (fun _ h hb x ↦ twoInputTrianglePolygonData_tangent P _ J hJ h hb x)
    (fun _ h hb x ↦ twoInputTrianglePolygonData_tangent P _ J hJ h hb x) hz hb x

/-- The chosen second-input parent agrees exactly in each component's full region. -/
theorem secondInputParentPolygonData_patch_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16)
    (i : Fin 2) {z : ℂ} (hz : z ∈ secondInputComponentRegion r hr i) (x : M) (v : ℂ) :
    let Q := secondInputParentPolygonData P (secondInputParentLabels X Y) J hJ r hr hr' hs
    let g := secondInputComponentGauge r hr hr' i
    let T := twoInputTrianglePolygonData P (![X, Y] i) J hJ
    Q.hamiltonianForm (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z v) = T.hamiltonianForm z x v := by
  dsimp only
  let D := pathStripData P X 2
  let R := twoInputTrianglePolygonData P X J hJ
  let C := twoInputTrianglePolygonData P Y J hJ
  have hR (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8) (x : M) :
      R.hamiltonianForm z x = (oneNodeSecondNeckPolygonData D).hamiltonianForm z x :=
    twoInputTrianglePolygonData_input_two P X J hJ h x
  have hC (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
      C.hamiltonianForm z x = (oneNodeNeckPolygonData D).hamiltonianForm z x := by
    have he := twoInputTrianglePolygonData_output P Y J hJ h x
    rw [← secondInput_nodalPair_agrees P X Y hleft hright] at he
    exact he
  unfold secondInputParentPolygonData
  rw [secondInputRootLabels_parent, secondInputChildLabels_parent X Y hleft hright]
  have he := secondInputSewnPolygonData_patch_form R C D hR hC J hJ r hr hr'
    (secondInputParentEndChart r hr hr' hs) (secondInputParentEndChart_separated r hr hr' hs) i hz x v
  fin_cases i <;> exact he

private theorem inheritedPair_eq (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (i : Fin 4) :
    (if secondInputEndVertex i = 0 then pathStripData P X (secondInputEndMark i)
      else pathStripData P Y (secondInputEndMark i)) = pathStripData P (secondInputParentLabels X Y) i := by
  fin_cases i
  · change P (X 0) (X 2) = P (X 0) (X 2)
    rfl
  · change P (X 0) (X 1) = P (X 0) (X 1)
    rfl
  · change P (Y 0) (Y 1) = P (X 1) (Y 1)
    rw [hleft]
  · change P (Y 1) (Y 2) = P (Y 1) (X 2)
    rw [hright]

private theorem inheritedHalfStrip (i : Fin 4) :
    endHalfStrip (decide (i = 0)) = endHalfStrip (decide (secondInputEndMark i = 0)) :=
  (congrArg endHalfStrip (decide_eq_decide.mpr (secondEndMark_output i))).symm

private theorem inheritedPoint_in_region (r : ℝ) (hr : 0 < r)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hcol : z ∈ oneNodeOuterCollar (secondInputEndMark i)) :
    z ∈ secondInputComponentRegion r hr (secondInputEndVertex i) := by
  let s := secondInputDilation r hr
  by_cases hv : secondInputEndVertex i = 0
  · rw [hv]
    change z ∈ secondInputRootRegion r hr
    have h := secondInputRootOuterCollar_above_neck (secondRootEndMark_external hv) hcol (contour_ne_one hz)
    have hscale := mul_lt_mul_of_pos_left hs (mul_pos two_pos oneNodeCayleyGap_pos)
    change 2 * oneNodeCayleyGap * s < 2 * oneNodeCayleyGap * (1 / 16) at hscale
    refine ⟨hz, ?_⟩
    change 2 * oneNodeCayleyGap * s < ‖oneNodeSecondRootCoordinate z‖
    linarith [oneNodeCayleyGap_pos]
  · have hv' : secondInputEndVertex i = 1 := by omega
    rw [hv']
    change z ∈ secondInputChildRegion r hr
    have h := oneNodeChildOuterCollar_below_neck (secondChildEndMark_external hv') hcol
    refine ⟨hz, ?_⟩
    calc
      s * ‖oneNodeRootCoordinate z‖ ≤ s * (5 * oneNodeCayleyGap / 4) :=
        mul_le_mul_of_nonneg_left h.le (secondInputDilation_pos r hr).le
      _ < (1 / 16) * (5 * oneNodeCayleyGap / 4) :=
        mul_lt_mul_of_pos_right hs (by positivity [oneNodeCayleyGap_pos])
      _ < oneNodeCayleyGap / 8 := by linarith [oneNodeCayleyGap_pos]

private theorem parentEndChart_differential (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let A := twoInputTriangleEndChart (secondInputEndMark i)
    let g := secondInputComponentGauge r hr hr' (secondInputEndVertex i)
    let U := endHalfStrip (decide (i = 0))
    fderivWithin ℝ (secondInputParentEndChart r hr hr' hs i).toFun U q v =
      fderivWithin ℝ g.toFun closedDisc (A.toFun q) (fderivWithin ℝ A.toFun U q v) := by
  intro A g U
  have hU : U = endHalfStrip (decide (secondInputEndMark i = 0)) := inheritedHalfStrip i
  have ha : ContDiffOn ℝ ∞ A.toFun U := by rw [hU]; exact A.smooth
  have hm : MapsTo A.toFun U closedDisc := by
    rw [hU]
    exact fun _ hp ↦ (A.mapsTo_surface hp).1
  have he : EqOn (secondInputParentEndChart r hr hr' hs i).toFun (g.toFun ∘ A.toFun) U :=
    fun p _ ↦ secondInputParentEndChart_apply r hr hr' hs i p
  have hc := fderivWithin_comp q (g.differentiableWithinAt_closedDisc (hm hq))
    ((ha q hq).differentiableWithinAt (by simp)) hm (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℂ ↦ D v) ((fderivWithin_congr' he hq).trans hc)

/-- All four inherited external strip ends have their given pair perturbations. -/
theorem secondInputParentPolygonData_matchesEnds (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := secondInputParentPolygonData P Z J hJ r hr hr' hs
    let A := Q.endChart i
    (∀ v : ℝ × ℝ, Q.hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P Z i).hamiltonian (q.2, x)) ∧
    (Q.complexStructure (A.toFun q)).toEndomorphism x =
      (pathStripData P Z i).complexStructure.tangentEndomorphism (q.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · let X := secondInputRootLabels Z
    let Y := secondInputChildLabels Z
    let j := secondInputEndMark i
    let k := secondInputEndVertex i
    let A := twoInputTriangleEndChart j
    let U := endHalfStrip (decide (i = 0))
    let w := A.toFun q
    have hU : U = endHalfStrip (decide (j = 0)) := inheritedHalfStrip i
    have hq' := inheritedHalfStrip i ▸ hq
    have hw : w ∈ normalizedTriangle.surface := A.mapsTo_surface hq'
    have hcol : w ∈ oneNodeOuterCollar j := twoInputTriangleEndChart_mapsTo_outerCollar j hq'
    have hregion := inheritedPoint_in_region r hr hs i hw hcol
    have he := secondInputParentPolygonData_patch_form P X Y rfl rfl J hJ r hr hr' hs k hregion x
      (fderivWithin ℝ A.toFun U q v)
    dsimp only at he
    change (secondInputParentPolygonData P (secondInputParentLabels (secondInputRootLabels Z) (secondInputChildLabels Z))
      J hJ r hr hr' hs).hamiltonianForm _ _ _ = _ at he
    rw [parentLabels_components] at he
    rw [secondInputParentPolygonData_endChart, parentEndChart_differential r hr hr' hs i hq v,
      secondInputParentEndChart_apply, he]
    have hD := inheritedPair_eq P X Y rfl rfl i
    change (if k = 0 then pathStripData P X j else pathStripData P Y j) =
      pathStripData P (secondInputParentLabels (secondInputRootLabels Z) (secondInputChildLabels Z)) i at hD
    rw [parentLabels_components] at hD
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hD
      rw [← hD, hk, hU]
      change (twoInputTrianglePolygonData P X J hJ).hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (j = 0))) q v) = _
      have h := (twoInputTrianglePolygonData_matchesEnds P X J hJ hP j hq' x).1 v
      rw [twoInputTrianglePolygonData_endChart] at h
      exact h
    · have hk' : k = 1 := by omega
      rw [ite_eq_right hk] at hD
      rw [← hD, hk', hU]
      change (twoInputTrianglePolygonData P Y J hJ).hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (j = 0))) q v) = _
      have h := (twoInputTrianglePolygonData_matchesEnds P Y J hJ hP j hq' x).1 v
      rw [twoInputTrianglePolygonData_endChart] at h
      exact h
  · rw [secondInputParentPolygonData_complexStructure, pathStripData_structure P J hP Z i q.2 x]

end JainFirst.NativeInterface.V2.CommonOutputSewing
