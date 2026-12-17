module

public import JainFirst.Floer.TwoInputFirstSewing
public import JainFirst.NativeInterface.V2.OneNodeRawInheritedEnds
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.OneNodeHamiltonianPatches
import all JainFirst.Floer.TwoInputFirstSewing

/-!
# The additive first-input perturbation on a wider interval

The physical sewing scale can run up to one third. This gives room beyond
the exact first sewing chart while preserving the actual end support.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def rawFirstHamiltonianForm (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (s : ℝ) (hs : 0 < s) (z : ℂ) (x : M) :
    ℂ →L[ℝ] ℝ :=
  let g := oneNodeChildGauge s hs
  R.hamiltonianForm z x +
    (C.hamiltonianForm (g.invFun z) x).comp (fderivWithin ℝ g.invFun closedDisc z) -
    N.hamiltonianForm z x

private theorem rawFirstHamiltonianForm_smooth (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ rawFirstHamiltonianForm R C N s hs p.1 p.2 v)
      ((oneNodeRawParentDomain s hs hlim).surface ×ˢ univ) := by
  let g := oneNodeChildGauge s hs
  have hsub := oneNodeRawParent_surface_subset_root s hs hlim
  have hN := hsub.trans oneNodeTriangle_surface_subset_neck
  have hR := (hamiltonianForm_smooth R v).mono (prod_mono hsub subset_rfl)
  have hC := hamiltonianForm_pullback_smooth C g.symm (oneNodeRawChild_inv_mapsTo_surface s hs hlim) v
  have hn := (hamiltonianForm_smooth N v).mono (prod_mono hN subset_rfl)
  exact ((hR.add hC).sub hn).congr fun p _ ↦ by
    simp [rawFirstHamiltonianForm, DiscAutomorphism.symm, g]

private def rawFirstPolygonData (R C : PolygonData normalizedTriangle form)
    (N : PolygonData oneNodeNeckDomain form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3)
    (A : ∀ i, StripLikeEnd (oneNodeRawParentDomain s hs hlim) i)
    (hA : Pairwise fun i j ↦ Disjoint ((A i).toFun '' endHalfStrip (decide (i = 0)))
      ((A j).toFun '' endHalfStrip (decide (j = 0)))) : PolygonData (oneNodeRawParentDomain s hs hlim) form where
  hamiltonianReal z x := rawFirstHamiltonianForm R C N s hs z x 1
  hamiltonianImag z x := rawFirstHamiltonianForm R C N s hs z x Complex.I
  smoothReal := rawFirstHamiltonianForm_smooth R C N s hs hlim 1
  smoothImag := rawFirstHamiltonianForm_smooth R C N s hs hlim Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := A
  separatedEnds := hA

/-- The actual shared-triangle first parent on the outer interval. -/
def twoInputRawFirstParentPolygonData (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3) : PolygonData (oneNodeRawParentDomain s hs hlim) form :=
  rawFirstPolygonData (twoInputTrianglePolygonData P (oneNodeRootLabels Z) J hJ)
    (twoInputTrianglePolygonData P (oneNodeChildLabels Z) J hJ)
    (oneNodeNeckPolygonData (pathStripData P (oneNodeRootLabels Z) 1)) J hJ s hs hlim
    (oneNodeRawTransportedEndChart s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar))
    (oneNodeRawTransportedEndChart_separated s hs hlim (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar))

private theorem polygonData_heq {n : ℕ} {d e : PolygonDomain n} (hde : d = e)
    (D : PolygonData d form) (F : PolygonData e form)
    (hR : D.hamiltonianReal = F.hamiltonianReal) (hI : D.hamiltonianImag = F.hamiltonianImag)
    (hJ : D.complexStructure = F.complexStructure) (hA : ∀ i, HEq (D.endChart i) (F.endChart i)) : HEq D F := by
  subst e
  have hA' : D.endChart = F.endChart := funext fun i ↦ eq_of_heq (hA i)
  apply heq_of_eq
  cases D
  cases F
  cases hR
  cases hI
  cases hJ
  cases hA'
  rfl

/-- The wider formula installs exactly the old first-input datum on the entire exact sewing chart. -/
theorem twoInputRawFirstParentPolygonData_atParameter (P : O → O → StripData form) (Z : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    HEq (twoInputRawFirstParentPolygonData P Z J hJ (oneNodeScale (u.1 0))
      (oneNodePositiveScale u hu) (oneNodeScale_lt_oneThird _))
      (twoInputFirstParentPolygonData P Z J hJ u hu) := by
  have hg : oneNodeChildGauge (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu) = oneNodeSewingGauge 1 u :=
    oneNodeRawGauge_atParameter 1 u hu
  refine polygonData_heq (oneNodeRawParentDomain_atParameter u hu) _ _ ?_ ?_ ?_ ?_
  · funext z x
    simp only [twoInputRawFirstParentPolygonData, rawFirstPolygonData, rawFirstHamiltonianForm,
      twoInputFirstParentPolygonData, oneNodeSewnPolygonData, oneNodeSewnHamiltonianForm, hg]
  · funext z x
    simp only [twoInputRawFirstParentPolygonData, rawFirstPolygonData, rawFirstHamiltonianForm,
      twoInputFirstParentPolygonData, oneNodeSewnPolygonData, oneNodeSewnHamiltonianForm, hg]
  · funext z
    rw [twoInputFirstParentPolygonData_complexStructure]
    unfold twoInputRawFirstParentPolygonData rawFirstPolygonData
    rfl
  · intro i
    rw [twoInputFirstParentPolygonData_endChart]
    unfold twoInputRawFirstParentPolygonData rawFirstPolygonData twoInputFirstParentEndChart
    exact oneNodeRawTransportedEndChart_atParameter (fun _ ↦ twoInputTriangleEndChart)
      (fun _ ↦ twoInputTriangleEndChart_mapsTo_outerCollar) u hu i

end JainFirst.NativeInterface.V2
