module

public import JainFirst.Floer.TwoInputTriangleHamiltonians
public import JainFirst.Floer.OneNodeHamiltonianSewing
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.OneNodeHamiltonianPatches
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.OneNodeHamiltonianSewing
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars

/-!
# First-input sewing with the triangle assignment for both inputs

The new collar at the other triangle input leaves the first nodal plateau
and the fixed child output plateau intact. Its actual narrowed charts are
transported when that input is an external mark.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual inherited charts of the prepared triangles in the first-input sewing. -/
def twoInputFirstParentEndChart (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    StripLikeEnd (oneNodeParentDomain u) i :=
  oneNodeTransportedEndChart (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) u hu i

theorem twoInputFirstParentEndChart_separated (u : SewingParameters 1 0) (hu : SewingPositive u) :
    Pairwise fun i j ↦
      Disjoint ((twoInputFirstParentEndChart u hu i).toFun '' endHalfStrip (decide (i = 0)))
        ((twoInputFirstParentEndChart u hu j).toFun '' endHalfStrip (decide (j = 0))) :=
  oneNodeTransportedEndChart_separated (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) u hu

theorem twoInputFirstParentEndChart_apply (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4)
    (q : ℝ × ℝ) :
    (twoInputFirstParentEndChart u hu i).toFun q = (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun
      ((twoInputTriangleEndChart (oneNodeEndMark i)).toFun q) :=
  oneNodeTransportedEndChart_apply (fun _ ↦ twoInputTriangleEndChart)
    (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) u hu i q

/-- The first-input parent sewn from the same prepared triangles as the second-input model. -/
def twoInputFirstParentPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) : PolygonData (oneNodeParentDomain u) form :=
  oneNodeSewnPolygonData (twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ)
    (twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ)
    (oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1)) J hJ u hu
    (twoInputFirstParentEndChart u hu) (twoInputFirstParentEndChart_separated u hu)

@[simp] theorem twoInputFirstParentPolygonData_endChart (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (u : SewingParameters 1 0)
    (hu : SewingPositive u) (i : Fin 4) :
    (twoInputFirstParentPolygonData P Z J hJ u hu).endChart i = twoInputFirstParentEndChart u hu i := by
  unfold twoInputFirstParentPolygonData
  exact oneNodeSewnPolygonData_endChart _ _ _ J hJ u hu _ _ i

@[simp] theorem twoInputFirstParentPolygonData_complexStructure (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (z : ℂ) :
    (twoInputFirstParentPolygonData P Z J hJ u hu).complexStructure z = J := by
  unfold twoInputFirstParentPolygonData
  exact oneNodeSewnPolygonData_complexStructure _ _ _ J hJ u hu _ _ z

theorem twoInputFirstParentPolygonData_tangent (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ (oneNodeParentDomain u).surface) (hb : z ∈ discBoundary) (x : M) :
    (twoInputFirstParentPolygonData P Z J hJ u hu).hamiltonianForm z x (Complex.I * z) = 0 := by
  unfold twoInputFirstParentPolygonData
  exact oneNodeSewnPolygonData_tangent _ _ _ J hJ u hu _ _
    (fun _ h hb x ↦ twoInputTrianglePolygonData_tangent P _ J hJ h hb x)
    (fun _ h hb x ↦ twoInputTrianglePolygonData_tangent P _ J hJ h hb x)
    (fun _ h hb x ↦ oneNodeNeckPolygonData_tangent (pathStripData P (oneNodeRootLabels Z) 1) h hb x)
    hz hb x

/-- The full first-input patch equality continues to hold with both collar inputs prepared. -/
theorem twoInputFirstParentPolygonData_patch_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 2) {z : ℂ}
    (hz : (u, z) ∈ (oneNodeSewingPatch X Y i).region) (x : M) (v : ℂ) :
    let C := oneNodeSewingPatch X Y i
    let Q := twoInputFirstParentPolygonData P (oneNodeParentLabels X Y) J hJ u hu
    let T := twoInputTrianglePolygonData P (![X, Y] i) J hJ
    Q.hamiltonianForm (C.embed u z) x (fderivWithin ℝ (C.embed u) (C.componentDomain u).surface z v) =
      T.hamiltonianForm z x v := by
  dsimp only
  let D := pathStripData P X 1
  let N := oneNodeNeckPolygonData D
  let R := twoInputTrianglePolygonData P X J hJ
  let S := twoInputTrianglePolygonData P Y J hJ
  have hR (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
      R.hamiltonianForm z x = N.hamiltonianForm z x :=
    twoInputTrianglePolygonData_input_one P X J hJ h x
  have hS (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
      S.hamiltonianForm z x = N.hamiltonianForm z x := by
    have he := twoInputTrianglePolygonData_output P Y J hJ h x
    rw [← oneNode_nodalPair_agrees P X Y hleft hright] at he
    exact he
  unfold twoInputFirstParentPolygonData
  rw [oneNodeRootLabels_parent, oneNodeChildLabels_parent X Y hleft hright]
  have he := oneNodeSewnPolygonData_patch_form X Y R S N D.hamiltonian
    (oneNodeNeckPolygonData_form D) hR hS J hJ u hu
    (twoInputFirstParentEndChart u hu) (twoInputFirstParentEndChart_separated u hu) i hz x v
  fin_cases i <;> exact he

theorem twoInputFirstParentPolygonData_compact_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (h₀ : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) {F : Set ℂ}
    (hF : IsCompact F) (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ (x : M) (v : ℂ),
      (twoInputFirstParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k)).hamiltonianForm
        ((oneNodeSewingGauge i (seq k)).toFun z) x
        (fderivWithin ℝ (oneNodeSewingGauge i (seq k)).toFun closedDisc z v) =
      (twoInputTrianglePolygonData P (![X, Y] i) J hJ).hamiltonianForm z x v := by
  filter_upwards [oneNodeSewingPatch_eventually_compact X Y i seq hu h₀ hF hFS] with k hk z hz x v
  have h := twoInputFirstParentPolygonData_patch_form P X Y hleft hright J hJ (seq k) (hu k) i (hk z hz) x v
  dsimp only at h
  rw [patch_embed_eqOn_gauge X Y i (hu k) (hFS hz),
    patch_embed_differential X Y i (hu k) (hFS hz)] at h
  exact h

private theorem inheritedPoint_in_first_patch (X Y : Fin 3 → O)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface) (hcol : z ∈ oneNodeOuterCollar (oneNodeEndMark i)) :
    (u, z) ∈ (oneNodeSewingPatch X Y (oneNodeEndVertex i)).region := by
  let s := scaleAt u
  have hs : 0 < s := scaleAt_pos hu
  by_cases hv : oneNodeEndVertex i = 0
  · rw [hv]
    change z ∈ normalizedTriangle.surface ∧ 2 * oneNodeCayleyGap * |s| < ‖oneNodeRootCoordinate z‖
    have h := oneNodeRootOuterCollar_above_neck ((inherited_mark_indices i).1 hv) hcol (contour_ne_one hz)
    refine ⟨hz, ?_⟩
    rw [abs_of_pos hs]
    have hscale := mul_lt_mul_of_pos_left (scaleAt_lt u) (mul_pos two_pos oneNodeCayleyGap_pos)
    change 2 * oneNodeCayleyGap * s < 2 * oneNodeCayleyGap * (1 / 4) at hscale
    linarith [oneNodeCayleyGap_pos]
  · have hv' : oneNodeEndVertex i = 1 := by omega
    rw [hv']
    change z ∈ normalizedTriangle.surface ∧ |s| * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 2 ∧
      childDenominator (u, z) ≠ 0
    have h := oneNodeChildOuterCollar_below_neck ((inherited_mark_indices i).2 hv') hcol
    refine ⟨hz, ?_, add_I_ne_zero_of_im_nonneg
      (affine_im_nonneg a hs.le (inverseCayley_im_nonneg hz.1 (contour_ne_one hz)))⟩
    rw [abs_of_pos hs]
    calc
      s * ‖oneNodeRootCoordinate z‖ ≤ s * (5 * oneNodeCayleyGap / 4) :=
        mul_le_mul_of_nonneg_left h.le hs.le
      _ < (1 / 4) * (5 * oneNodeCayleyGap / 4) :=
        mul_lt_mul_of_pos_right (scaleAt_lt u) (by positivity [oneNodeCayleyGap_pos])
      _ < oneNodeCayleyGap / 2 := by linarith [oneNodeCayleyGap_pos]

private theorem twoInputFirstEndChart_differential (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let A := twoInputTriangleEndChart (oneNodeEndMark i)
    let g := oneNodeSewingGauge (oneNodeEndVertex i) u
    let U := endHalfStrip (decide (i = 0))
    fderivWithin ℝ (twoInputFirstParentEndChart u hu i).toFun U q v =
      fderivWithin ℝ g.toFun closedDisc (A.toFun q) (fderivWithin ℝ A.toFun U q v) := by
  intro A g U
  have hU : U = endHalfStrip (decide (oneNodeEndMark i = 0)) := inherited_halfStrip i
  have ha : ContDiffOn ℝ ∞ A.toFun U := by rw [hU]; exact A.smooth
  have hm : MapsTo A.toFun U closedDisc := by
    rw [hU]
    exact fun _ hp ↦ (A.mapsTo_surface hp).1
  have he : EqOn (twoInputFirstParentEndChart u hu i).toFun (g.toFun ∘ A.toFun) U :=
    fun p _ ↦ twoInputFirstParentEndChart_apply u hu i p
  have hc := fderivWithin_comp q (g.differentiableWithinAt_closedDisc (hm hq))
    ((ha q hq).differentiableWithinAt (by simp)) hm (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℂ ↦ D v) ((fderivWithin_congr' he hq).trans hc)

/-- The first-input parent matches all external pair data inherited from the same prepared triangles. -/
theorem twoInputFirstParentPolygonData_matchesEnds (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := twoInputFirstParentPolygonData P Z J hJ u hu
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
    let j := oneNodeEndMark i
    let k := oneNodeEndVertex i
    let A := twoInputTriangleEndChart j
    let U := endHalfStrip (decide (i = 0))
    let w := A.toFun q
    have hU : U = endHalfStrip (decide (j = 0)) := inherited_halfStrip i
    have hq' := inherited_halfStrip i ▸ hq
    have hw : w ∈ normalizedTriangle.surface := A.mapsTo_surface hq'
    have hcol : w ∈ oneNodeOuterCollar j := twoInputTriangleEndChart_mapsTo_outerCollar j hq'
    have hregion := inheritedPoint_in_first_patch X Y u hu i hw hcol
    have he := twoInputFirstParentPolygonData_patch_form P X Y rfl rfl J hJ u hu k hregion x
      (fderivWithin ℝ A.toFun U q v)
    dsimp only at he
    change (twoInputFirstParentPolygonData P (oneNodeParentLabels (oneNodeRootLabels Z) (oneNodeChildLabels Z))
      J hJ u hu).hamiltonianForm _ _ _ = _ at he
    rw [parentLabels_components, patch_embed_eqOn_gauge X Y k hu hw,
      patch_embed_differential X Y k hu hw] at he
    rw [twoInputFirstParentPolygonData_endChart, twoInputFirstEndChart_differential u hu i hq v,
      twoInputFirstParentEndChart_apply, he]
    have hD := inheritedPair_eq P X Y rfl rfl i
    change (if k = 0 then pathStripData P X j else pathStripData P Y j) =
      pathStripData P (oneNodeParentLabels (oneNodeRootLabels Z) (oneNodeChildLabels Z)) i at hD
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
  · rw [twoInputFirstParentPolygonData_complexStructure, pathStripData_structure P J hP Z i q.2 x]

end JainFirst.NativeInterface.V2
