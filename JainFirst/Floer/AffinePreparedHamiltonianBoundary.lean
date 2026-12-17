module

public import JainFirst.Floer.AffinePreparedHamiltonians
import JainFirst.Floer.CenteredCayleyTime
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! The prepared affine Hamiltonian one-form vanishes on each boundary tangent. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n}

theorem affineNeckTime_tangent (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) :
    fderiv ℝ (affineNeckTime d i) z (Complex.I * z) = 0 := by
  let A := ((d.puncture 0)⁻¹ • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ
  have hA (w : ℂ) : A w = (outputFrame d).toFun w := by
    rw [DomainTree.outputFrame_toFun_eq]
    rfl
  have hAb : A z ∈ discBoundary := by
    rw [mem_sphere_zero_iff_norm, hA, DomainTree.outputFrame_toFun_eq, norm_mul, norm_inv, output_norm,
      inv_one, one_mul]
    exact mem_sphere_zero_iff_norm.mp hb
  have hz1 : A z ≠ 1 := by rw [hA]; exact (DomainTree.outputFrame_on_surface hz).2
  have hzn : halfPlaneCoordinate (A z) - (finiteCoordinate d i : ℂ) ≠ 0 := by
    rw [hA]
    exact sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz i)
  have ht : affineNeckTime d i = centeredTime (finiteCoordinate d i) ∘ A := by
    funext w
    rw [affineNeckTime_coordinate, Function.comp_apply, centeredTime, hA]
    rfl
  have hd := ((centeredTime_contDiffAt _ (sphere_subset_closedBall hAb) hz1 hzn).differentiableAt
    (by simp)).hasFDerivAt.comp z A.hasFDerivAt
  have hi : A (Complex.I * z) = Complex.I * A z := by
    simp only [hA, DomainTree.outputFrame_toFun_eq]
    ring
  rw [ht, hd.fderiv, ContinuousLinearMap.comp_apply, hi]
  exact centeredTime_tangent _ hAb hz1 hzn

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

theorem AffineEndRadii.polygonData_zeroBoundary (R : AffineEndRadii d hn)
    (P : Fin (n + 1) → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) (x : M) :
    (R.polygonData P J hJ).hamiltonianForm z x (Complex.I * z) = 0 := by
  have ht (i : Fin n) : fderiv ℝ (affineNeckTime d i) z (Complex.I * z) = 0 := affineNeckTime_tangent i hz hb
  rw [R.polygonData_form]
  simp [AffineEndRadii.preparedForm, affineNeckCovector, sum_apply, ht]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
