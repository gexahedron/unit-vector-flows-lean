module

public import JainFirst.Native.BlockG2ErrorLp
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockG2ErrorLp
import all JainFirst.Native.BlockG2Preglue
import all JainFirst.StripGluingSmooth
import all JainFirst.StripGluingLp
import all JainFirst.GluingNativeResidual
import all JainFirst.StripGluingEquation
import all JainFirst.StripGluingPreglue
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.StripCompactnessEnergy
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# The block pregluing error is the native equation in its actual neck frame

The unperturbed residual is literally the V2 strip residual. On the pregluing
neck its chart representation agrees with the equation estimated in
`BlockG2ErrorLp`. Off the neck the manifold pregluing is a translated native
solution and has zero residual. These are pointwise equation realizations,
not assertions about the derivative of a completed nonlinear Banach section.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 TauCeti.Floer TauCeti.StripSobolev
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

/-- The literal unperturbed block equation before choosing a target frame. -/
@[expose] def blockResidual (u : ℝ × ℝ → Fin 3 → UnitSphere) (z : ℝ × ℝ) :
    TangentSpace (sphereProductModel (Fin 3)) (u z) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) u z (1, 0) +
    potentialProductStructure (Fin 3) (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) u z (0, 1))

/-- This is the frozen V2 strip residual, with the actual zero-Hamiltonian block data. -/
theorem blockResidual_eq_v2 (u : C(ChordInterval × ChordInterval, Fin 3 → UnitSphere))
    (z : ℝ × ℝ) :
    blockResidual (stripMap u) z = NativeInterface.V2.stripResidual stripData u z := by
  simp only [blockResidual, NativeInterface.V2.stripResidual, stripTimeDerivative,
    stripData_hamiltonian, SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply,
    sub_zero]
  rfl

private theorem native_residual_zero {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    blockResidual (stripMap u.map) z = 0 := by
  have h := u.timeDerivative_eq_complexStructure hz
  rw [timeDerivative_of_zero_hamiltonian u stripData_hamiltonian,
    stripData_complexStructure] at h
  rw [blockResidual, h, SmoothAlmostComplexStructure.apply_apply, add_neg_cancel]

private theorem blockResidual_translate (u : ℝ × ℝ → Fin 3 → UnitSphere)
    (z c : ℝ × ℝ) :
    blockResidual (fun w ↦ u (w + c)) z = blockResidual u (z + c) := by
  simp only [blockResidual, TauCeti.mfderiv_comp_add_right]
  rfl

/-- The actual manifold pregluing solves the native block equation off the fixed neck. -/
theorem chartPreglue_residual_zero_off_neck {t : ℝ} {input output : Chord t}
    (p : Corner t) {n : ℕ}
    (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) (R : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (hneck : 1 < |z.1|) :
    blockResidual (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
      (stripMap u.map) (stripMap v.map) R) z = 0 := by
  rcases lt_abs.mp hneck with hr | hl
  · have heq : StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) R =ᶠ[𝓝 z]
        fun w ↦ stripMap v.map (w + (-(R, 0))) := by
      filter_upwards [(continuousAt_const.eventually_lt continuous_fst.continuousAt hr)]
        with w hw
      simpa only [sub_eq_add_neg] using
        StripGluing.chartPreglue_right ψ.toOpenPartialHomeomorph
          (stripMap u.map) (stripMap v.map) hw.le
    have he := heq.eq_of_nhds
    simp only [blockResidual, heq.mfderiv_eq, ContinuousLinearMap.comp_apply,
      tangentSpaceCast]
    rw [he]
    change blockResidual (fun w ↦ stripMap v.map (w + (-(R, 0)))) z = 0
    rw [blockResidual_translate]
    exact native_residual_zero v (by simpa using hz)
  · have heq : StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) R =ᶠ[𝓝 z]
        fun w ↦ stripMap u.map (w + (R, 0)) := by
      filter_upwards [(continuous_fst.continuousAt.eventually_lt continuousAt_const
        (by linarith : z.1 < -1))] with w hw
      exact StripGluing.chartPreglue_left ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) hw.le
    have he := heq.eq_of_nhds
    simp only [blockResidual, heq.mfderiv_eq, ContinuousLinearMap.comp_apply,
      tangentSpaceCast]
    rw [he]
    change blockResidual (fun w ↦ stripMap u.map (w + (R, 0))) z = 0
    rw [blockResidual_translate]
    exact native_residual_zero u (by simpa using hz)

/-- On the actual target chart the coordinate equation is the native equation in the
derivative frame. No equation, right inverse, or Banach-chart realization is assumed. -/
theorem chart_blockResidual {n : ℕ}
    (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
    {u : ℝ × ℝ → Fin 3 → UnitSphere} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) u z)
    (hz : u z ∈ ψ.source) :
    (stripEndSymplecticForm n).floerOperator
      (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
        ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (ψ ∘ u) z =
      mfderiv (sphereProductModel (Fin 3)) 𝓘(ℝ, BoundaryCoordinates n)
        ψ (u z) (blockResidual u z) := by
  let J : ℝ × ℝ → (x : Fin 3 → UnitSphere) →
      AlmostComplexStructure (TangentSpace (sphereProductModel (Fin 3)) x) :=
    fun _ ↦ (potentialProductStructure (Fin 3)).almostComplexStructureAt
  have h := StripGluing.coordinateOperator_nativeChart ψ J
    (sphereProductForm (Fin 3)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) hu hz
  have hA : StripGluing.nativeChartA ψ J =
      fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
        ψ.toOpenPartialHomeomorph := by
    funext w y
    ext a
    rfl
  have hG : StripGluing.nativeChartG ψ J (sphereProductForm (Fin 3))
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
    funext w y
    simp only [StripGluing.nativeChartG, StripGluing.nativeChartVector,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero, neg_zero,
      sub_zero]
  simp only [StripGluing.nativeResidual, SmoothTwoForm.perturbedMFDeriv_apply,
    one_smul, zero_smul, sub_zero] at h
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at h
  simpa only [SymplecticForm.floerOperator_def,
    SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, StripGluing.coordinateOperator,
    hA, hG, Pi.zero_apply, add_zero,
    J, SmoothAlmostComplexStructure.almostComplexStructureAt_apply, blockResidual] using h

private theorem ae_fst_ne (a : ℝ) : ∀ᵐ z : ℝ × ℝ ∂stripMeasure, z.1 ≠ a := by
  have hset : {z : ℝ × ℝ | z.1 = a} = ({a} : Set ℝ) ×ˢ univ := by ext z; simp
  have hnull : volume {z : ℝ × ℝ | z.1 = a} = 0 := by
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have ha : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ a := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  rw [StripGluing.stripMeasure_eq_openBand]
  exact ae_restrict_of_ae ha

/-- On the whole strip the localized error is almost everywhere the weighted actual
native residual in the derivative of the common target chart. That derivative is used
as a genuine frame on the neck; off the neck the native residual itself is zero. -/
theorem eventually_weightedNeckError_eq_native {t : ℝ} {input output : Chord t}
    (p : Corner t) {n : ℕ}
    (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
    (hp : p.val ∈ ψ.source) (hzero : ψ p.val = 0)
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) (σ : ℝ) :
    let W := fun R ↦ StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
      (stripMap u.map) (stripMap v.map) R
    ∀ᶠ R : ℝ in atTop, weightedNeckError p ψ u v σ R =ᵐ[stripMeasure]
      fun z ↦ Real.exp (σ * |z.1|) •
        mfderiv (sphereProductModel (Fin 3)) 𝓘(ℝ, BoundaryCoordinates n)
          ψ (W R z) (blockResidual (W R) z) := by
  let W := fun R ↦ StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
    (stripMap u.map) (stripMap v.map) R
  let w := fun R ↦ preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
  have hlimu := native_end_limit u (p := p.val) rfl
  have hlimv := native_start_limit v (p := p.val) rfl
  have hneck := StripGluing.eventually_commonChart_preglue_mem_target
    ψ.toOpenPartialHomeomorph hp hzero hlimu hlimv
  have hstrip : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp
  have hglue := StripGluing.eventually_contMDiffOn_chartPreglue ψ hp hzero
    (by simpa only [← hstrip] using u.smooth)
    (by simpa only [← hstrip] using v.smooth) hlimu hlimv
  have hzBand : ∀ᵐ z : ℝ × ℝ ∂stripMeasure, z ∈ StripGluing.openBand := by
    rw [StripGluing.stripMeasure_eq_openBand]
    exact ae_restrict_mem (isOpen_univ.prod isOpen_Ioo).measurableSet
  filter_upwards [hneck, hglue] with R hn hR
  filter_upwards [ae_fst_ne (-1), ae_fst_ne 1, hzBand] with z hs₀ hs₁ hz
  have hzopen : z ∈ openStrip := hz.2
  by_cases hzN : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have hsub {x : ℝ × ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) :
        x ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    have hzO : z ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨⟨by linarith [hzN.1.1], by linarith [hzN.1.2]⟩, hzN.2⟩
    have heq : ψ ∘ W R =ᶠ[𝓝 z] w R := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hzO] with x hx
      change ψ (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) R x) = w R x
      rw [StripGluing.chartPreglue_eq_inverse _ _ _ (hn x (hsub hx)).1
        (hn x (hsub hx)).2.1]
      exact ψ.right_inv (hn x (hsub hx)).2.2
    have hsource : W R z ∈ ψ.source := by
      change StripGluing.chartPreglue _ _ _ _ z ∈ _
      rw [StripGluing.chartPreglue_eq_inverse _ _ _ (hn z (hsub hzO)).1
        (hn z (hsub hzO)).2.1]
      exact ψ.map_target (hn z (hsub hzO)).2.2
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
        (W R) z :=
      (hR.mdifferentiableOn (by simp) z
        ⟨mem_univ _, Ioo_subset_Icc_self hzopen⟩).mdifferentiableAt (mem_of_superset
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzopen⟩)
          (prod_mono subset_rfl Ioo_subset_Icc_self))
    have hF : (stripEndSymplecticForm n).floerOperator
        (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
          ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w R) z =
        (stripEndSymplecticForm n).floerOperator
          (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
            ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (ψ ∘ W R) z := by
      simp only [SymplecticForm.floerOperator_def, heq.fderiv_eq, heq.eq_of_nhds]
    rw [weightedNeckError, indicator_of_mem hzN]
    rw [hF, chart_blockResidual ψ hdiff hsource]
  · have habs : 1 < |z.1| := by
      by_contra h
      have hb := abs_le.mp (le_of_not_gt h)
      have h₀ : -1 < z.1 := lt_of_le_of_ne hb.1 hs₀.symm
      have h₁ : z.1 < 1 := lt_of_le_of_ne hb.2 hs₁
      exact hzN ⟨⟨h₀, h₁⟩, hzopen⟩
    have hzero := chartPreglue_residual_zero_off_neck p ψ u v R hzopen habs
    rw [weightedNeckError, indicator_of_notMem hzN, hzero, map_zero, smul_zero]

end JainFirst.Native.BlockG2
