module

public import JainFirst.Floer.OneNodeComponentHamiltonians
public import JainFirst.Floer.OneNodeHamiltonianPatches
public import JainFirst.NativeInterface.V2.OneNodeNodalEnds
public import JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# Labelled Floer data for first-input sewing

Both triangles use the same rule at their three ends, with the ordered
input and output pairs prescribing their two cylindrical collars. The
quadrilateral is determined by its own labels and its sewing parameter.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The ordered strip pair at an indexed end of a labelled path. -/
def pathStripData {n : ℕ} (P : O → O → StripData form) (X : Fin (n + 1) → O) :
    Fin (n + 1) → StripData form :=
  Fin.cases (P (X 0) (X (Fin.last n))) (fun i ↦ P (X i.castSucc) (X i.succ))

private theorem pathStripData_structure
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    {n : ℕ} (X : Fin (n + 1) → O) (i : Fin (n + 1)) (t : ℝ) (x : M) :
    (pathStripData P X i).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> exact hP _ _ _ _

/-- The input of the root and the output of the child have the same ordered pair. -/
theorem oneNode_nodalPair_agrees (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) : pathStripData P X 1 = pathStripData P Y 0 := by
  change P (X 0) (X 1) = P (Y 0) (Y 2)
  rw [hleft, hright]

/-- A fixed triangle assignment, with the same charts and rule in either component role. -/
def oneNodeTrianglePolygonData (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) : PolygonData normalizedTriangle form :=
  oneNodeComponentPolygonData
    (StableEndHamiltonians.stablePolygonData normalizedTriangle (pathStripData P X) J hJ)
    (oneNodeNeckPolygonData (pathStripData P X 1)) (oneNodeNeckPolygonData (pathStripData P X 0)) J hJ
    oneNodeAlignedTriangleChart oneNodeAlignedTriangleChart_separated

@[simp] theorem oneNodeTrianglePolygonData_endChart (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 3) :
    (oneNodeTrianglePolygonData P X J hJ).endChart i = oneNodeAlignedTriangleChart i := by
  unfold oneNodeTrianglePolygonData
  exact oneNodeComponentPolygonData_endChart _ _ _ J hJ _ _ i

@[simp] theorem oneNodeTrianglePolygonData_complexStructure (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) :
    (oneNodeTrianglePolygonData P X J hJ).complexStructure z = J := by
  unfold oneNodeTrianglePolygonData
  exact oneNodeComponentPolygonData_complexStructure _ _ _ J hJ _ _ z

theorem oneNodeTrianglePolygonData_input (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
    (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeNeckPolygonData (pathStripData P X 1)).hamiltonianForm z x := by
  unfold oneNodeTrianglePolygonData
  exact oneNodeComponentPolygonData_input _ _ _ J hJ _ _ hz x

theorem oneNodeTrianglePolygonData_output (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
    (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeNeckPolygonData (pathStripData P X 0)).hamiltonianForm z x := by
  unfold oneNodeTrianglePolygonData
  exact oneNodeComponentPolygonData_output _ _ _ J hJ _ _ hz x

theorem oneNodeTrianglePolygonData_tangent (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm z x (Complex.I * z) = 0 := by
  unfold oneNodeTrianglePolygonData
  exact oneNodeComponentPolygonData_tangent _ _ _ J hJ _ _
    (fun _ h hb x ↦ oneNodeRadialTriangle_tangent (pathStripData P X) J hJ h hb x) hz hb x

theorem oneNodeTrianglePolygonData_end_form (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin 3) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) (x : M) :
    let Q := oneNodeTrianglePolygonData P X J hJ
    let A := Q.endChart i
    Q.hamiltonianForm (A.toFun q) x (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P X i).hamiltonian (q.2, x) := by
  dsimp only
  rw [oneNodeTrianglePolygonData_endChart]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · rw [oneNodeAlignedTriangleChart_zero,
      oneNodeTrianglePolygonData_output P X J hJ (oneNodeNodalChart_child_plateau hq),
      oneNodeNeckPolygonData_form]
    exact oneNodeNodalChart_form _ 0 hq v x
  · rw [oneNodeAlignedTriangleChart_one,
      oneNodeTrianglePolygonData_input P X J hJ (oneNodeNodalChart_root_plateau hq),
      oneNodeNeckPolygonData_form]
    exact oneNodeNodalChart_form _ 1 hq v x
  · rw [oneNodeAlignedTriangleChart_two]
    let A := stableEndChart normalizedTriangle 2
    have hz := oneNodeStableEnd_mapsTo_outerCollar 2 hq
    have hlo := oneNodeRootOuterCollar_above_neck (i := 2) (by decide) hz
      (contour_ne_one (A.mapsTo_surface hq))
    have hhi := oneNodeChildOuterCollar_below_neck (i := 2) (by decide) hz
    unfold oneNodeTrianglePolygonData
    rw [oneNodeComponentPolygonData_external _ _ _ J hJ _ _ hlo.le hhi.le, PolygonData.hamiltonianForm_apply]
    have h := (StableEndHamiltonians.stablePolygonData_matchesEnds normalizedTriangle (pathStripData P X)
      J hJ (pathStripData_structure P J hP X) 2 hq x).1 v
    simpa only [StableEndHamiltonians.stablePolygonData_endChart] using h

/-- All three fixed triangle ends carry their prescribed pair data. -/
theorem oneNodeTrianglePolygonData_matchesEnds (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin 3) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := oneNodeTrianglePolygonData P X J hJ
    let A := Q.endChart i
    (∀ v : ℝ × ℝ, Q.hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P X i).hamiltonian (q.2, x)) ∧
    (Q.complexStructure (A.toFun q)).toEndomorphism x =
      (pathStripData P X i).complexStructure.tangentEndomorphism (q.2, x) := by
  dsimp only
  refine ⟨fun v ↦ oneNodeTrianglePolygonData_end_form P X J hJ hP i hq v x, ?_⟩
  rw [oneNodeTrianglePolygonData_complexStructure, pathStripData_structure P J hP X i q.2 x]

/-- Recover the labels of the root triangle from the parent labels. -/
def oneNodeRootLabels (Z : Fin 4 → O) : Fin 3 → O := ![Z 0, Z 2, Z 3]

/-- Recover the labels of the child triangle from the parent labels. -/
def oneNodeChildLabels (Z : Fin 4 → O) : Fin 3 → O := ![Z 0, Z 1, Z 2]

@[simp] theorem oneNodeRootLabels_parent (X Y : Fin 3 → O) :
    oneNodeRootLabels (oneNodeParentLabels X Y) = X := by
  funext i
  fin_cases i <;> rfl

theorem oneNodeChildLabels_parent (X Y : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2) :
    oneNodeChildLabels (oneNodeParentLabels X Y) = Y := by
  funext i
  fin_cases i
  · exact hleft
  · rfl
  · exact hright

private theorem parentLabels_components (Z : Fin 4 → O) :
    oneNodeParentLabels (oneNodeRootLabels Z) (oneNodeChildLabels Z) = Z := by
  funext i
  fin_cases i <;> rfl

private theorem inheritedPair_eq (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (i : Fin 4) :
    (if oneNodeEndVertex i = 0 then pathStripData P X (oneNodeEndMark i)
      else pathStripData P Y (oneNodeEndMark i)) = pathStripData P (oneNodeParentLabels X Y) i := by
  fin_cases i
  · change P (X 0) (X 2) = P (X 0) (X 2)
    rfl
  · change P (Y 0) (Y 1) = P (X 0) (Y 1)
    rw [hleft]
  · change P (Y 1) (Y 2) = P (Y 1) (X 1)
    rw [hright]
  · change P (X 1) (X 2) = P (X 1) (X 2)
    rfl

/-- The parent uses the actual transported charts of the prepared triangles. -/
def oneNodeParentEndChart (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    StripLikeEnd (oneNodeParentDomain u) i :=
  oneNodeTransportedEndChart (fun _ ↦ oneNodeAlignedTriangleChart)
    (fun _ ↦ oneNodeAlignedTriangleChart_mapsTo_outerCollar) u hu i

theorem oneNodeParentEndChart_separated (u : SewingParameters 1 0) (hu : SewingPositive u) :
    Pairwise fun i j ↦
      Disjoint ((oneNodeParentEndChart u hu i).toFun '' endHalfStrip (decide (i = 0)))
        ((oneNodeParentEndChart u hu j).toFun '' endHalfStrip (decide (j = 0))) :=
  oneNodeTransportedEndChart_separated (fun _ ↦ oneNodeAlignedTriangleChart)
    (fun _ ↦ oneNodeAlignedTriangleChart_mapsTo_outerCollar) u hu

theorem oneNodeParentEndChart_apply (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4)
    (q : ℝ × ℝ) :
    (oneNodeParentEndChart u hu i).toFun q =
      (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun
        ((oneNodeAlignedTriangleChart (oneNodeEndMark i)).toFun q) :=
  oneNodeTransportedEndChart_apply (fun _ ↦ oneNodeAlignedTriangleChart)
    (fun _ ↦ oneNodeAlignedTriangleChart_mapsTo_outerCollar) u hu i q

/-- Actual Floer perturbations for every positive first-input sewing parameter. -/
def oneNodeParentPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) : PolygonData (oneNodeParentDomain u) form :=
  oneNodeSewnPolygonData (oneNodeTrianglePolygonData P (oneNodeRootLabels Z) J hJ)
    (oneNodeTrianglePolygonData P (oneNodeChildLabels Z) J hJ)
    (oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1)) J hJ u hu
    (oneNodeParentEndChart u hu) (oneNodeParentEndChart_separated u hu)

@[simp] theorem oneNodeParentPolygonData_endChart (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (u : SewingParameters 1 0)
    (hu : SewingPositive u) (i : Fin 4) :
    (oneNodeParentPolygonData P Z J hJ u hu).endChart i = oneNodeParentEndChart u hu i := by
  unfold oneNodeParentPolygonData
  exact oneNodeSewnPolygonData_endChart _ _ _ J hJ u hu _ _ i

@[simp] theorem oneNodeParentPolygonData_complexStructure (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (u : SewingParameters 1 0)
    (hu : SewingPositive u) (z : ℂ) : (oneNodeParentPolygonData P Z J hJ u hu).complexStructure z = J := by
  unfold oneNodeParentPolygonData
  exact oneNodeSewnPolygonData_complexStructure _ _ _ J hJ u hu _ _ z

theorem oneNodeParentPolygonData_tangent (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ (oneNodeParentDomain u).surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeParentPolygonData P Z J hJ u hu).hamiltonianForm z x (Complex.I * z) = 0 := by
  unfold oneNodeParentPolygonData
  exact oneNodeSewnPolygonData_tangent _ _ _ J hJ u hu _ _
    (fun _ h hb x ↦ oneNodeTrianglePolygonData_tangent P _ J hJ h hb x)
    (fun _ h hb x ↦ oneNodeTrianglePolygonData_tangent P _ J hJ h hb x)
    (fun _ h hb x ↦ oneNodeNeckPolygonData_tangent (pathStripData P (oneNodeRootLabels Z) 1) h hb x)
    hz hb x

private theorem inherited_mark_indices (i : Fin 4) :
    (oneNodeEndVertex i = 0 → oneNodeEndMark i ≠ 1) ∧
      (oneNodeEndVertex i = 1 → oneNodeEndMark i ≠ 0) := by
  fin_cases i <;> simp [oneNodeEndVertex, oneNodeEndMark]

private theorem inherited_halfStrip (i : Fin 4) :
    endHalfStrip (decide (i = 0)) = endHalfStrip (decide (oneNodeEndMark i = 0)) :=
  (congrArg endHalfStrip (decide_eq_decide.mpr (endMark_output i))).symm

private theorem parentEndChart_differential (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let A := oneNodeAlignedTriangleChart (oneNodeEndMark i)
    let g := oneNodeSewingGauge (oneNodeEndVertex i) u
    let U := endHalfStrip (decide (i = 0))
    fderivWithin ℝ (oneNodeParentEndChart u hu i).toFun U q v =
      fderivWithin ℝ g.toFun closedDisc (A.toFun q) (fderivWithin ℝ A.toFun U q v) := by
  intro A g U
  have hU : U = endHalfStrip (decide (oneNodeEndMark i = 0)) := inherited_halfStrip i
  have ha : ContDiffOn ℝ ∞ A.toFun U := by rw [hU]; exact A.smooth
  have hm : MapsTo A.toFun U closedDisc := by
    rw [hU]
    exact fun _ hp ↦ (A.mapsTo_surface hp).1
  have he : EqOn (oneNodeParentEndChart u hu i).toFun (g.toFun ∘ A.toFun) U :=
    fun p _ ↦ oneNodeParentEndChart_apply u hu i p
  have hc := fderivWithin_comp q (g.differentiableWithinAt_closedDisc (hm hq))
    ((ha q hq).differentiableWithinAt (by simp)) hm (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℂ ↦ D v) ((fderivWithin_congr' he hq).trans hc)

/-- Both the Hamiltonian and the common structure exactly match the pair prescribed
on each complete inherited end of the positive quadrilateral. -/
theorem oneNodeParentPolygonData_matchesEnds (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := oneNodeParentPolygonData P Z J hJ u hu
    let A := Q.endChart i
    (∀ v : ℝ × ℝ, Q.hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P Z i).hamiltonian (q.2, x)) ∧
    (Q.complexStructure (A.toFun q)).toEndomorphism x =
      (pathStripData P Z i).complexStructure.tangentEndomorphism (q.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · let X := oneNodeRootLabels Z
    let Y := oneNodeChildLabels Z
    let R := oneNodeTrianglePolygonData P X J hJ
    let C := oneNodeTrianglePolygonData P Y J hJ
    let D := pathStripData P X 1
    let N := oneNodeNeckPolygonData D
    let j := oneNodeEndMark i
    let A := oneNodeAlignedTriangleChart j
    have hq' := inherited_halfStrip i ▸ hq
    have hz : A.toFun q ∈ normalizedTriangle.surface := A.mapsTo_surface hq'
    have hcol : A.toFun q ∈ oneNodeOuterCollar j := oneNodeAlignedTriangleChart_mapsTo_outerCollar j hq'
    have hD := inheritedPair_eq P X Y rfl rfl i
    change (if oneNodeEndVertex i = 0 then pathStripData P X j else pathStripData P Y j) =
      pathStripData P (oneNodeParentLabels (oneNodeRootLabels Z) (oneNodeChildLabels Z)) i at hD
    rw [parentLabels_components] at hD
    have hR (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
        (h : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
        R.hamiltonianForm z x = N.hamiltonianForm z x :=
      oneNodeTrianglePolygonData_input P X J hJ h x
    have hC (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
        (h : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
        C.hamiltonianForm z x = N.hamiltonianForm z x := by
      have he := oneNodeTrianglePolygonData_output P Y J hJ h x
      rw [← oneNode_nodalPair_agrees P X Y rfl rfl] at he
      exact he
    have hzs := (oneNodeParentEndChart u hu i).mapsTo_surface hq
    rw [oneNodeParentEndChart_apply] at hzs
    rw [oneNodeParentPolygonData_endChart, parentEndChart_differential u hu i hq v, oneNodeParentEndChart_apply]
    change (oneNodeSewnPolygonData R C N J hJ u hu _ _).hamiltonianForm _ _ _ = _
    rw [oneNodeSewnPolygonData_form]
    by_cases hV : oneNodeEndVertex i = 0
    · have hcut := oneNodeRootOuterCollar_above_neck ((inherited_mark_indices i).1 hV) hcol (contour_ne_one hz)
      have hsc : 2 * oneNodeCayleyGap * oneNodeScale (u.1 0) < oneNodeCayleyGap / 2 := by
        have h := mul_lt_mul_of_pos_left (oneNodeScale_lt (u.1 0)) (mul_pos two_pos oneNodeCayleyGap_pos)
        linarith
      have hcut' := hsc.le.trans ((by linarith [oneNodeCayleyGap_pos] :
        oneNodeCayleyGap / 2 ≤ 3 * oneNodeCayleyGap / 4).trans hcut.le)
      rw [hV, oneNodeRootGauge_apply u hu] at hzs
      rw [hV, oneNodeRootGauge_apply u hu, rootGauge_differential u hu hz.1,
        oneNodeSewnHamiltonianForm_root R C N D.hamiltonian (oneNodeNeckPolygonData_form D) hC u hu hzs hcut']
      rw [ite_eq_left hV] at hD
      rw [← hD, inherited_halfStrip i, ← oneNodeTrianglePolygonData_endChart P X J hJ j]
      exact oneNodeTrianglePolygonData_end_form P X J hJ hP j hq' v x
    · have hV' : oneNodeEndVertex i = 1 := by omega
      let g := oneNodeSewingGauge 1 u
      let s := oneNodeScale (u.1 0)
      have hs := oneNodePositiveScale u hu
      have hcut := oneNodeChildOuterCollar_below_neck ((inherited_mark_indices i).2 hV') hcol
      have hcut' : ‖oneNodeRootCoordinate (g.toFun (A.toFun q))‖ ≤ oneNodeCayleyGap / 2 := by
        rw [oneNodeChildGauge_apply_at_parameter u hu,
          oneNodeChildGauge_norm_rootCoordinate hs hz.1 (contour_ne_one hz)]
        apply le_of_lt
        calc
          s * ‖oneNodeRootCoordinate (A.toFun q)‖ ≤ s * (5 * oneNodeCayleyGap / 4) :=
            mul_le_mul_of_nonneg_left hcut.le hs.le
          _ < (1 / 4) * (5 * oneNodeCayleyGap / 4) :=
            mul_lt_mul_of_pos_right (oneNodeScale_lt (u.1 0)) (by positivity [oneNodeCayleyGap_pos])
          _ ≤ oneNodeCayleyGap / 2 := by linarith [oneNodeCayleyGap_pos]
      rw [hV'] at hzs
      rw [hV', oneNodeSewnHamiltonianForm_child R C N hR u hu hzs hcut',
        ContinuousLinearMap.comp_apply, g.inverse.1 hz.1, inverse_differential g hz.1]
      rw [ite_eq_right hV] at hD
      rw [← hD, inherited_halfStrip i]
      have he := oneNodeTrianglePolygonData_end_form P Y J hJ hP j hq' v x
      dsimp only at he
      rw [oneNodeTrianglePolygonData_endChart] at he
      exact he
  · rw [oneNodeParentPolygonData_complexStructure, pathStripData_structure P J hP Z i q.2 x]

end JainFirst.NativeInterface.V2
