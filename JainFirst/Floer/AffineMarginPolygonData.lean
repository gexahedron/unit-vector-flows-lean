module

public import JainFirst.Floer.AffineMarginHamiltonianGluing
public import JainFirst.Floer.AffinePreparedHamiltonianBoundary
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing

/-! Install the exact one-edge additive form and the prescribed target structure on the sewn disc. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem sewingImageHamiltonianForm_tangent {n : ℕ} {d : PolygonDomain n}
    (D : PolygonData d form) (g : DiscAutomorphism) {z : ℂ} (hb : z ∈ discBoundary) (x : M)
    (hD : D.hamiltonianForm (g.invFun z) x (Complex.I * g.invFun z) = 0) :
    sewingImageHamiltonianForm D g z x (Complex.I * z) = 0 := by
  obtain ⟨r, hr⟩ := g.symm.fderivWithin_boundary_tangent hb
  change D.hamiltonianForm (g.invFun z) x (fderivWithin ℝ g.symm.toFun closedDisc z (Complex.I * z)) = 0
  rw [hr, map_smul]
  change r • D.hamiltonianForm (g.invFun z) x (Complex.I * g.invFun z) = 0
  rw [hD, smul_zero]

variable {p c : ℕ} (d : Domain p) (e : Domain c) (a : Fin p) {hp : 1 ≤ p} (hc : 1 ≤ c)
  (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
  (R : AffineEndRadii d hp) (C : AffineEndRadii e hc)
  (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

/-- The actual one-edge form has zero tangential boundary restriction. -/
theorem marginSewnHamiltonianForm_zeroBoundary {z : ℂ}
    (hz : z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface)
    (hb : z ∈ discBoundary) (x : M) :
    marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ z x (Complex.I * z) = 0 := by
  let G := outputFrame d
  let F := childGauge d e a hc r hr
  have hR := sewingImageHamiltonianForm_tangent (R.polygonData P J hJ) G hb x
    (R.polygonData_zeroBoundary P J hJ (mergedDomain_inv_mapsTo_root d e a hc r hr hr' hz) (G.boundary_inv hb) x)
  have hC := sewingImageHamiltonianForm_tangent (C.polygonData Q J hJ) F hb x
    (C.polygonData_zeroBoundary Q J hJ (mergedDomain_inv_mapsTo_child d e a hc r hr hr' hz) (F.boundary_inv hb) x)
  have hN := sewingImageHamiltonianForm_tangent (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)) G hb x (by
    rw [neckPolygonData_form, affineNeckCovector, smul_apply,
      affineNeckTime_tangent a (mergedDomain_inv_mapsTo_root d e a hc r hr hr' hz) (G.boundary_inv hb), smul_zero])
  rw [marginSewnHamiltonianForm, sub_apply, add_apply, hR, hC, hN, add_zero, sub_zero]

local notation "Sewn" => mergedDomain d e a hc r hr (hr'.trans (by norm_num))

/-- The sewn `PolygonData` with the actual selected end charts. -/
def marginSewnPolygonData (A : ∀ i, StripLikeEnd Sewn i)
    (hA : Pairwise fun i j ↦ Disjoint ((A i).toFun '' endHalfStrip (decide (i = 0)))
      ((A j).toFun '' endHalfStrip (decide (j = 0)))) : PolygonData Sewn form where
  hamiltonianReal z x := marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ z x 1
  hamiltonianImag z x := marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ z x Complex.I
  smoothReal := marginSewnHamiltonianForm_smooth d e a hc r hr hr' R C P Q J hJ 1
  smoothImag := marginSewnHamiltonianForm_smooth d e a hc r hr hr' R C P Q J hJ Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := A
  separatedEnds := hA

theorem marginSewnPolygonData_form (A : ∀ i, StripLikeEnd Sewn i)
    (hA : Pairwise fun i j ↦ Disjoint ((A i).toFun '' endHalfStrip (decide (i = 0)))
      ((A j).toFun '' endHalfStrip (decide (j = 0)))) (z : ℂ) (x : M) :
    (marginSewnPolygonData d e a hc r hr hr' R C P Q J hJ A hA).hamiltonianForm z x =
      marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ z x := by
  ext v
  let B := marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * B 1 + v.im * B Complex.I = B v
  calc
    _ = B (v.re • (1 : ℂ) + v.im • Complex.I) := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg B hv

end JainFirst.NativeInterface.V2.MarkedAffineSplice
