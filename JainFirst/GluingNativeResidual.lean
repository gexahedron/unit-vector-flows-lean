module

public import JainFirst.GluingNativeCharts
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.StripGluingWeightedEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import all JainFirst.StripGluingEquation

/-!
# The native Floer residual in an arbitrary curved boundary chart

The coefficient below is conjugation by the differential of an actual partial
diffeomorphism. Its lower order term uses the actual Hamiltonian vector fields. The
coordinate residual is exactly the native residual in this frame. This applies to
adapted Lagrangian charts as well as Darboux charts; it does not require constant
symplectic coefficients in the chart.
-/

public noncomputable section

open Function Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology ENNReal

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => 𝓘(ℝ, V)

/-- The genuine almost complex coefficient in a curved chart. -/
def nativeChartA (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (z : ℝ × ℝ) (y : V) : V →L[ℝ] V :=
  (mfderiv I Q ψ (ψ.symm y)).comp
    ((J z (ψ.symm y)).toLinearMap.toContinuousLinearMap.comp
      (mfderiv Q I ψ.symm y))

/-- An actual vector field read through the differential of the chart. -/
def nativeChartVector (ψ : PartialDiffeomorph I Q M V ∞)
    (X : ℝ × ℝ → (x : M) → TangentSpace I x) (z : ℝ × ℝ) (y : V) : V :=
  mfderiv I Q ψ (ψ.symm y) (X z (ψ.symm y))

/-- The actual Hamiltonian lower order term of the native equation in a curved chart. -/
def nativeChartG (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (z : ℝ × ℝ) (y : V) : V :=
  -nativeChartVector ψ (fun q x ↦ form.hamiltonianVectorField (Ks q) x) z y -
    nativeChartA ψ J z y
      (nativeChartVector ψ (fun q x ↦ form.hamiltonianVectorField (Kt q) x) z y)

/-- The native perturbed strip residual before choosing any frame. -/
def nativeResidual (form : SmoothTwoForm I M)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    TangentSpace I (u z) :=
  form.perturbedMFDeriv Ks Kt u z (1, 0) +
    J z (u z) (form.perturbedMFDeriv Ks Kt u z (0, 1))

omit [IsManifold I ∞ M] in
/-- The chart coefficient intertwines the native structure with the actual tangent frame. -/
theorem nativeChartA_apply_frame (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (z : ℝ × ℝ) {x : M} (hx : x ∈ ψ.source) (v : TangentSpace I x) :
    nativeChartA ψ J z (ψ x) (mfderiv I Q ψ x v) =
      mfderiv I Q ψ x (J z x v) := by
  change mfderiv I Q ψ (ψ.symm (ψ x))
    (J z (ψ.symm (ψ x)) (mfderiv Q I ψ.symm (ψ x) (mfderiv I Q ψ x v))) = _
  erw [ψ.left_inv hx, ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx]

omit [IsManifold I ∞ M] in
/-- The actual chart coefficient is elliptic everywhere in the chart target. -/
theorem nativeChartA_apply_apply (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (z : ℝ × ℝ) {y : V} (hy : y ∈ ψ.target) (v : V) :
    nativeChartA ψ J z y (nativeChartA ψ J z y v) = -v := by
  change mfderiv I Q ψ (ψ.symm y) (J z (ψ.symm y)
    (mfderiv Q I ψ.symm y (mfderiv I Q ψ (ψ.symm y)
      (J z (ψ.symm y) (mfderiv Q I ψ.symm y v))))) = -v
  have h := ψ.mfderiv_symm_apply_mfderiv_apply (by simp) (ψ.map_target hy)
    (J z (ψ.symm y) (mfderiv Q I ψ.symm y v))
  erw [ψ.right_inv hy] at h
  erw [h, AlmostComplexStructure.apply_apply, map_neg,
    ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The first derivative of the coordinate map is the actual chart differential
composed with the native derivative. -/
theorem fderiv_nativeChart_comp (ψ : PartialDiffeomorph I Q M V ∞)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : MDifferentiableAt P I u z)
    (hz : u z ∈ ψ.source) :
    fderiv ℝ (ψ ∘ u) z = (mfderiv I Q ψ (u z)).comp (mfderiv P I u z) := by
  have h := mfderiv_comp z (ψ.mdifferentiableAt (by simp) hz) hu
  rwa [mfderiv_eq_fderiv] at h

/-- Exact residual identification for the native Floer equation in any smooth curved
chart. This proves the residual/frame identity rather than assuming it. -/
theorem coordinateOperator_nativeChart (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : MDifferentiableAt P I u z)
    (hz : u z ∈ ψ.source) :
    coordinateOperator (nativeChartA ψ J) (nativeChartG ψ J form Ks Kt) (ψ ∘ u) z =
      mfderiv I Q ψ (u z) (nativeResidual form J Ks Kt u z) := by
  have hd (v : ℝ × ℝ) : fderiv ℝ (ψ ∘ u) z v =
      mfderiv I Q ψ (u z) (mfderiv P I u z v) :=
    DFunLike.congr_fun (fderiv_nativeChart_comp ψ hu hz) v
  have hX (K : ℝ × ℝ → M → ℝ) :
      nativeChartVector ψ (fun q x ↦ form.hamiltonianVectorField (K q) x) z (ψ (u z)) =
        mfderiv I Q ψ (u z) (form.hamiltonianVectorField (K z) (u z)) := by
    change mfderiv I Q ψ (ψ.symm (ψ (u z)))
      (form.hamiltonianVectorField (K z) (ψ.symm (ψ (u z)))) = _
    erw [ψ.left_inv hz]
  change fderiv ℝ (ψ ∘ u) z (1, 0) +
    nativeChartA ψ J z (ψ (u z)) (fderiv ℝ (ψ ∘ u) z (0, 1)) +
    (-nativeChartVector ψ (fun q x ↦ form.hamiltonianVectorField (Ks q) x) z (ψ (u z)) -
      nativeChartA ψ J z (ψ (u z))
        (nativeChartVector ψ (fun q x ↦ form.hamiltonianVectorField (Kt q) x) z
          (ψ (u z)))) = _
  rw [hd, hd, hX, hX, nativeChartA_apply_frame ψ J z hz,
    nativeChartA_apply_frame ψ J z hz]
  simp only [nativeResidual, SmoothTwoForm.perturbedMFDeriv_apply,
    one_smul, zero_smul, sub_zero, map_sub, map_add]
  module

/-- Vanishing of the native residual is equivalent to vanishing of its coordinate
residual. The injectivity is obtained from the actual partial diffeomorphism. -/
theorem coordinateOperator_nativeChart_zero_iff (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : MDifferentiableAt P I u z)
    (hz : u z ∈ ψ.source) :
    coordinateOperator (nativeChartA ψ J) (nativeChartG ψ J form Ks Kt) (ψ ∘ u) z = 0 ↔
      nativeResidual form J Ks Kt u z = 0 := by
  rw [coordinateOperator_nativeChart ψ J form Ks Kt hu hz]
  exact ((ψ.isInvertible_mfderiv (by simp) hz).injective).eq_iff' (by simp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Smooth coordinates in the target of a genuine chart give a smooth manifold map. -/
theorem contMDiffOn_nativeChart_symm (ψ : PartialDiffeomorph I Q M V ∞)
    {S : Set (ℝ × ℝ)} {v : ℝ × ℝ → V} (hv : ContDiffOn ℝ ∞ v S)
    (hmap : MapsTo v S ψ.target) :
    ContMDiffOn P I ∞ (ψ.symm ∘ v) S := by
  exact ψ.symm.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.mpr hv) hmap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The actual flattened image condition transports the corrected trace back to its
curved Lagrangian boundary. No affine boundary assumption is made on the manifold. -/
theorem nativeChart_symm_mem_boundary (ψ : PartialDiffeomorph I Q M V ∞)
    {L : Set M} {F : Submodule ℝ V}
    (hflat : ψ.toOpenPartialHomeomorph.IsImage L (F : Set V))
    {y : V} (hy : y ∈ ψ.target) (hF : y ∈ F) : ψ.symm y ∈ L :=
  (hflat.symm hy).mpr hF

/-- The two perturbed native derivatives, read in the actual chart differential. -/
def nativeChartPerturbedDerivative (ψ : PartialDiffeomorph I Q M V ∞)
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) (v : ℝ × ℝ) : V :=
  mfderiv I Q ψ (u z) (form.perturbedMFDeriv Ks Kt u z v)

omit [FiniteDimensional ℝ E] in
/-- The geometric Floer density is exactly the pullback form on the two perturbed
derivatives. Curvature of the Lagrangian or of the chart does not change this identity. -/
theorem floerEnergyDensity_nativeChart (ψ : PartialDiffeomorph I Q M V ∞)
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hz : u z ∈ ψ.source) :
    form.floerEnergyDensity Ks Kt u z =
      boundaryChartForm form ψ (ψ (u z))
        ![nativeChartPerturbedDerivative ψ form Ks Kt u z (1, 0),
          nativeChartPerturbedDerivative ψ form Ks Kt u z (0, 1)] := by
  rw [SmoothTwoForm.floerEnergyDensity_def]
  exact (boundaryChartForm_apply_mfderiv form ψ hz _ _).symm

/-- A vanishing native residual identifies the perturbed time derivative with `J`
times the longitudinal derivative, in the very same curved chart frame. -/
theorem nativeChartPerturbedDerivative_time
    (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hz : u z ∈ ψ.source)
    (heq : nativeResidual form J Ks Kt u z = 0) :
    nativeChartPerturbedDerivative ψ form Ks Kt u z (0, 1) =
      nativeChartA ψ J z (ψ (u z))
        (nativeChartPerturbedDerivative ψ form Ks Kt u z (1, 0)) := by
  have h := congrArg (J z (u z)) heq
  simp only [nativeResidual, map_add, AlmostComplexStructure.apply_apply, map_zero] at h
  rw [nativeChartPerturbedDerivative, nativeChartPerturbedDerivative,
    nativeChartA_apply_frame ψ J z hz]
  exact congrArg (mfderiv I Q ψ (u z)) (by linear_combination (norm := module) -h)

/-- The native energy density has a proved quadratic bound in its actual longitudinal
coordinate reading. Bounds on the chart form and on the principal coefficient can
therefore be used with the pinned weighted-energy theorem. -/
theorem norm_floerEnergyDensity_nativeChart_le
    (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hz : u z ∈ ψ.source)
    (heq : nativeResidual form J Ks Kt u z = 0) :
    ‖form.floerEnergyDensity Ks Kt u z‖ ≤
      ‖boundaryChartForm form ψ (ψ (u z))‖ * ‖nativeChartA ψ J z (ψ (u z))‖ *
        ‖nativeChartPerturbedDerivative ψ form Ks Kt u z (1, 0)‖ ^ 2 := by
  rw [floerEnergyDensity_nativeChart ψ form Ks Kt u hz,
    nativeChartPerturbedDerivative_time ψ J form Ks Kt u hz heq]
  let f := nativeChartPerturbedDerivative ψ form Ks Kt u z (1, 0)
  let A := nativeChartA ψ J z (ψ (u z))
  calc
    _ ≤ ‖boundaryChartForm form ψ (ψ (u z))‖ * (‖f‖ * ‖A f‖) := by
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using
        (boundaryChartForm form ψ (ψ (u z))).le_opNorm ![f, A f]
    _ ≤ ‖boundaryChartForm form ψ (ψ (u z))‖ * (‖f‖ * (‖A‖ * ‖f‖)) := by
      gcongr
      exact A.le_opNorm f
    _ = _ := by ring

/-- Finite native energy from the actual pinned weighted longitudinal reading, with
the density/frame comparison proved rather than supplied as a hypothesis. -/
theorem integrable_floerEnergyDensity_of_pinned_chart
    (ψ : PartialDiffeomorph I Q M V ∞)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (form : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) {T : Set (ℝ × ℝ)}
    (hT : T ⊆ univ ×ˢ Icc (0 : ℝ) 1) (hmap : MapsTo u T ψ.source)
    (heq : ∀ z ∈ T, nativeResidual form J Ks Kt u z = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hf : MemLp (fun z ↦ JainFirst.Floer.V4.sobolevEndMultiplier δ z •
      nativeChartPerturbedDerivative ψ form Ks Kt u z (1, 0)) 4 (volume.restrict T))
    {B C : ℝ} (hβ : ∀ z ∈ T, ‖boundaryChartForm form ψ (ψ (u z))‖ ≤ B)
    (hA : ∀ z ∈ T, ‖nativeChartA ψ J z (ψ (u z))‖ ≤ C)
    (hTm : MeasurableSet T)
    (he : AEStronglyMeasurable (form.floerEnergyDensity Ks Kt u) (volume.restrict T)) :
    IntegrableOn (form.floerEnergyDensity Ks Kt u) T := by
  apply integrable_density_of_pinned_weight hδ hT hf he (C := max B 0 * max C 0)
  filter_upwards [ae_restrict_mem hTm] with z hz
  exact (norm_floerEnergyDensity_nativeChart_le ψ J form Ks Kt u (hmap hz)
    (heq z hz)).trans (by
      gcongr
      · exact (hβ z hz).trans (le_max_left _ _)
      · exact (hA z hz).trans (le_max_left _ _))

end JainFirst.StripGluing
