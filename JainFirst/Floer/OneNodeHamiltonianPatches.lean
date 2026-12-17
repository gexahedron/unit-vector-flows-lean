module

public import JainFirst.Floer.OneNodeHamiltonianCoordinates
public import JainFirst.NativeInterface.V2.OneNodeWideCollars
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars

/-!
# Equality on the two first-input plumbing patches

If the fixed triangle Hamiltonians already have the common cylindrical form
on the two fixed nodal collars, the parent Hamiltonian agrees with each
triangle throughout its patch, including the full thin region.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Add the component forms in parent coordinates and subtract their common neck form. -/
def oneNodeSewnHamiltonianForm (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (u : SewingParameters 1 0) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let g := oneNodeSewingGauge 1 u
  R.hamiltonianForm z x +
    (C.hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z) -
    N.hamiltonianForm z x

private theorem sewnHamiltonianForm_smooth (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (u : SewingParameters 1 0) (hu : SewingPositive u) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ oneNodeSewnHamiltonianForm R C N u p.1 p.2 v)
      ((oneNodeParentDomain u).surface ×ˢ univ) := by
  have hR := (hamiltonianForm_smooth R v).mono (prod_mono (oneNodeParent_surface_subset_root u hu) subset_rfl)
  have hC := hamiltonianForm_pullback_smooth C (oneNodeSewingGauge 1 u).symm
    (oneNodeChild_inv_mapsTo_surface u hu) v
  have hN := (hamiltonianForm_smooth N v).mono (prod_mono (oneNodeParent_surface_subset_neck hu) subset_rfl)
  exact ((hR.add hC).sub hN).congr fun p _ ↦ by simp [oneNodeSewnHamiltonianForm, DiscAutomorphism.symm]

/-- Actual parent polygon data with any given separated inherited charts. -/
def oneNodeSewnPolygonData (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u)
    (A : ∀ i, StripLikeEnd (oneNodeParentDomain u) i)
    (hA : Pairwise fun i j ↦ Disjoint ((A i).toFun '' endHalfStrip (decide (i = 0)))
      ((A j).toFun '' endHalfStrip (decide (j = 0)))) : PolygonData (oneNodeParentDomain u) form where
  hamiltonianReal z x := oneNodeSewnHamiltonianForm R C N u z x 1
  hamiltonianImag z x := oneNodeSewnHamiltonianForm R C N u z x Complex.I
  smoothReal := sewnHamiltonianForm_smooth R C N u hu 1
  smoothImag := sewnHamiltonianForm_smooth R C N u hu Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := A
  separatedEnds := hA

@[simp] theorem oneNodeSewnPolygonData_endChart (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (A : ∀ i, StripLikeEnd (oneNodeParentDomain u) i)
    (hA) (i : Fin 4) : (oneNodeSewnPolygonData R C N J hJ u hu A hA).endChart i = A i := by
  unfold oneNodeSewnPolygonData
  rfl

@[simp] theorem oneNodeSewnPolygonData_complexStructure (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (A : ∀ i, StripLikeEnd (oneNodeParentDomain u) i)
    (hA) (z : ℂ) : (oneNodeSewnPolygonData R C N J hJ u hu A hA).complexStructure z = J := by
  unfold oneNodeSewnPolygonData
  rfl

theorem oneNodeSewnPolygonData_form (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (A : ∀ i, StripLikeEnd (oneNodeParentDomain u) i)
    (hA) (z : ℂ) (x : M) :
    (oneNodeSewnPolygonData R C N J hJ u hu A hA).hamiltonianForm z x = oneNodeSewnHamiltonianForm R C N u z x := by
  ext v
  let F := oneNodeSewnHamiltonianForm R C N u z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * F 1 + v.im * F Complex.I = F v
  calc
    _ = F (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg F hv

theorem oneNodeSewnPolygonData_tangent (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (A : ∀ i, StripLikeEnd (oneNodeParentDomain u) i) (hA)
    (hR : ∀ z ∈ normalizedTriangle.surface, z ∈ discBoundary → ∀ x : M,
      R.hamiltonianForm z x (Complex.I * z) = 0)
    (hC : ∀ z ∈ normalizedTriangle.surface, z ∈ discBoundary → ∀ x : M,
      C.hamiltonianForm z x (Complex.I * z) = 0)
    (hN : ∀ z ∈ oneNodeNeckDomain.surface, z ∈ discBoundary → ∀ x : M,
      N.hamiltonianForm z x (Complex.I * z) = 0)
    {z : ℂ} (hz : z ∈ (oneNodeParentDomain u).surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeSewnPolygonData R C N J hJ u hu A hA).hamiltonianForm z x (Complex.I * z) = 0 := by
  let g := oneNodeSewingGauge 1 u
  obtain ⟨r, hr⟩ := g.symm.fderivWithin_boundary_tangent hb
  have hc : C.hamiltonianForm ((oneNodeSewingGauge 1 u).invFun z) x
      (fderivWithin ℝ (oneNodeSewingGauge 1 u).invFun closedDisc z (Complex.I * z)) = 0 := by
    change C.hamiltonianForm _ _ (fderivWithin ℝ g.symm.toFun _ _ _) = _
    rw [hr, map_smul]
    change r • C.hamiltonianForm ((oneNodeSewingGauge 1 u).invFun z) x
      (Complex.I * (oneNodeSewingGauge 1 u).invFun z) = 0
    rw [hC _ (oneNodeChild_inv_mapsTo_surface u hu hz) (g.boundary_inv hb) x, smul_zero]
  rw [oneNodeSewnPolygonData_form]
  simp [oneNodeSewnHamiltonianForm, hR _ (oneNodeParent_surface_subset_root u hu hz) hb x, hc,
    hN _ (oneNodeParent_surface_subset_neck hu hz) hb x]

private theorem patch_embed_eqOn_gauge (X Y : Fin 3 → O) (i : Fin 2)
    {u : SewingParameters 1 0} (hu : SewingPositive u) :
    EqOn ((oneNodeSewingPatch X Y i).embed u) (oneNodeSewingGauge i u).toFun normalizedTriangle.surface := by
  intro z hz
  fin_cases i
  · exact (oneNodeRootGauge_apply u hu z).symm
  · change forwardFormula (scaleAt u, z) = (oneNodeSewingGauge 1 u).toFun z
    rw [oneNodeChildGauge_apply_at_parameter u hu]
    exact (childGauge_apply (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu) hz.1
      (contour_ne_one hz)).symm

private theorem patch_embed_differential (X Y : Fin 3 → O) (i : Fin 2)
    {u : SewingParameters 1 0} (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) :
    fderivWithin ℝ ((oneNodeSewingPatch X Y i).embed u)
        ((oneNodeSewingPatch X Y i).componentDomain u).surface z =
      fderivWithin ℝ (oneNodeSewingGauge i u).toFun closedDisc z := by
  let g := oneNodeSewingGauge i u
  change fderivWithin ℝ ((oneNodeSewingPatch X Y i).embed u) normalizedTriangle.surface z =
    fderivWithin ℝ g.toFun closedDisc z
  rw [fderivWithin_congr' (patch_embed_eqOn_gauge X Y i hu) hz]
  have hs : normalizedTriangle.surface ⊆ closedDisc := fun _ hw ↦ hw.1
  exact ((g.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono hs).fderivWithin
    (normalizedTriangle.uniqueDiffOn_surface z hz)

private theorem neckForm_pullback (N : PolygonData oneNodeNeckDomain form)
    (H₀ : ℝ × M → ℝ) (hN : ∀ z v x, N.hamiltonianForm z x v = oneNodeNeckForm H₀ z v x)
    {u : SewingParameters 1 0} (hu : SewingPositive u)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface) (v : ℂ) (x : M) :
    N.hamiltonianForm ((oneNodeSewingGauge 1 u).toFun z) x
        (fderivWithin ℝ (oneNodeSewingGauge 1 u).toFun closedDisc z v) =
      N.hamiltonianForm z x v := by
  rw [oneNodeChildGauge_eq_at_parameter u hu, hN, hN]
  exact oneNodeNeckForm_childGauge H₀ _ _ (oneNodeTriangle_surface_subset_neck hz) v x

theorem oneNodeSewnHamiltonianForm_root (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (H₀ : ℝ × M → ℝ)
    (hN : ∀ z v x, N.hamiltonianForm z x v = oneNodeNeckForm H₀ z v x)
    (hC : ∀ z ∈ normalizedTriangle.surface, 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ →
      ∀ x, C.hamiltonianForm z x = N.hamiltonianForm z x)
    (u : SewingParameters 1 0) (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ (oneNodeParentDomain u).surface)
    (hlo : 2 * oneNodeCayleyGap * oneNodeScale (u.1 0) ≤ ‖oneNodeRootCoordinate z‖)
    (x : M) :
    oneNodeSewnHamiltonianForm R C N u z x = R.hamiltonianForm z x := by
  let g := oneNodeSewingGauge 1 u
  let w := g.invFun z
  have hw : w ∈ normalizedTriangle.surface := oneNodeChild_inv_mapsTo_surface u hu hz
  have hg : g.toFun w = z := g.inverse.2 hz.1
  have hs := oneNodePositiveScale u hu
  have hn : ‖oneNodeRootCoordinate z‖ = oneNodeScale (u.1 0) * ‖oneNodeRootCoordinate w‖ := by
    rw [← hg, oneNodeChildGauge_apply_at_parameter u hu,
      oneNodeChildGauge_norm_rootCoordinate hs hw.1 (contour_ne_one hw)]
  have hlo' : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate w‖ := by
    rw [hn, mul_comm (2 * oneNodeCayleyGap)] at hlo
    exact le_of_mul_le_mul_left hlo hs
  have hChild : (C.hamiltonianForm w x).comp (fderivWithin ℝ g.invFun closedDisc z) =
      N.hamiltonianForm z x := by
    ext v
    rw [ContinuousLinearMap.comp_apply, hC w hw hlo' x]
    have h := neckForm_pullback N H₀ hN hu hw (fderivWithin ℝ g.invFun closedDisc z v) x
    change N.hamiltonianForm (g.toFun w) x
      (fderivWithin ℝ g.toFun closedDisc w (fderivWithin ℝ g.invFun closedDisc z v)) = _ at h
    have hder := inverse_differential g.symm hz.1 v
    change fderivWithin ℝ g.toFun closedDisc w (fderivWithin ℝ g.invFun closedDisc z v) = v at hder
    rw [hg, hder] at h
    exact h.symm
  change R.hamiltonianForm z x + (C.hamiltonianForm w x).comp (fderivWithin ℝ g.invFun closedDisc z)
    - N.hamiltonianForm z x = _
  rw [hChild, add_sub_cancel_right]

theorem oneNodeSewnHamiltonianForm_child (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form)
    (hR : ∀ z ∈ normalizedTriangle.surface, ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2 →
      ∀ x, R.hamiltonianForm z x = N.hamiltonianForm z x)
    (u : SewingParameters 1 0) (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ (oneNodeParentDomain u).surface)
    (hhi : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
    let g := oneNodeSewingGauge 1 u
    oneNodeSewnHamiltonianForm R C N u z x =
      (C.hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z) := by
  simp [oneNodeSewnHamiltonianForm, hR z (oneNodeParent_surface_subset_root u hu hz) hhi x]

/-- The sewn one-form agrees with the fixed component on the entire corresponding positive patch. -/
theorem oneNodeSewnPolygonData_patch_form (X Y : Fin 3 → O)
    (R C : PolygonData normalizedTriangle form) (N : PolygonData oneNodeNeckDomain form)
    (H₀ : ℝ × M → ℝ) (hN : ∀ z v x, N.hamiltonianForm z x v = oneNodeNeckForm H₀ z v x)
    (hR : ∀ z ∈ normalizedTriangle.surface, ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2 →
      ∀ x, R.hamiltonianForm z x = N.hamiltonianForm z x)
    (hC : ∀ z ∈ normalizedTriangle.surface, 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ →
      ∀ x, C.hamiltonianForm z x = N.hamiltonianForm z x)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u)
    (A : ∀ j, StripLikeEnd (oneNodeParentDomain u) j)
    (hA : Pairwise fun j k ↦ Disjoint ((A j).toFun '' endHalfStrip (decide (j = 0)))
      ((A k).toFun '' endHalfStrip (decide (k = 0))))
    (i : Fin 2) {z : ℂ} (hz : (u, z) ∈ (oneNodeSewingPatch X Y i).region)
    (x : M) (v : ℂ) :
    let P := oneNodeSewingPatch X Y i
    let Q := oneNodeSewnPolygonData R C N J hJ u hu A hA
    let T : PolygonData normalizedTriangle form := Fin.cases R (fun _ ↦ C) i
    Q.hamiltonianForm (P.embed u z) x
        (fderivWithin ℝ (P.embed u) (P.componentDomain u).surface z v) =
      T.hamiltonianForm z x v := by
  dsimp only
  let s := oneNodeScale (u.1 0)
  have hs : 0 < s := oneNodePositiveScale u hu
  have hz₀ : z ∈ normalizedTriangle.surface := oneNodeSewingPatch_region_surface X Y i hz
  have hz₁ := oneNodeSewingPatch_mapsTo X Y i hu hz
  rw [oneNodeSewingPatch_eq_gauge X Y i hu hz] at hz₁
  rw [oneNodeSewingPatch_eq_gauge X Y i hu hz, patch_embed_differential X Y i hu hz₀,
    oneNodeSewnPolygonData_form]
  fin_cases i
  · change (u, z) ∈ rootRegion at hz
    have hlo := hz.2
    change 2 * oneNodeCayleyGap * |s| < ‖oneNodeRootCoordinate z‖ at hlo
    rw [abs_of_pos hs] at hlo
    change (oneNodeSewingGauge 0 u).toFun z ∈ (oneNodeParentDomain u).surface at hz₁
    rw [oneNodeRootGauge_apply u hu] at hz₁
    change oneNodeSewnHamiltonianForm R C N u ((oneNodeSewingGauge 0 u).toFun z) x
      (fderivWithin ℝ (oneNodeSewingGauge 0 u).toFun closedDisc z v) = R.hamiltonianForm z x v
    rw [oneNodeRootGauge_apply u hu, rootGauge_differential u hu hz₀.1 v,
      oneNodeSewnHamiltonianForm_root R C N H₀ hN hC u hu hz₁ hlo.le]
  · change (u, z) ∈ childRegion at hz
    let g := oneNodeSewingGauge 1 u
    change g.toFun z ∈ (oneNodeParentDomain u).surface at hz₁
    have hhi := hz.2.1
    change |s| * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 2 at hhi
    rw [abs_of_pos hs] at hhi
    have hcut : ‖oneNodeRootCoordinate (g.toFun z)‖ ≤ oneNodeCayleyGap / 2 := by
      rw [oneNodeChildGauge_apply_at_parameter u hu,
        oneNodeChildGauge_norm_rootCoordinate hs hz₀.1 (contour_ne_one hz₀)]
      exact hhi.le
    change oneNodeSewnHamiltonianForm R C N u (g.toFun z) x
      (fderivWithin ℝ g.toFun closedDisc z v) = C.hamiltonianForm z x v
    rw [oneNodeSewnHamiltonianForm_child R C N hR u hu hz₁ hcut, ContinuousLinearMap.comp_apply,
      g.inverse.1 hz₀.1, inverse_differential g hz₀.1 v]

end JainFirst.NativeInterface.V2
