module

public import JainFirst.NativeInterface.PolygonPhysicalCRFactor
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import all JainFirst.NativeInterface.PolygonPhysicalCRFactor
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-! The exact change of coordinates for a weak polygon equation under the
holomorphic local source chart at a side. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Both real derivative slots transform by the actual holomorphic factor. -/
theorem polygonConformalCR_read (J : V →L[ℝ] V) (hJ : J * J = -1)
    (D : ℂ →L[ℝ] V) (a : ℂ) :
    D a + J (D (Complex.I * a)) =
      Floer.crDirectionChange J.toLinearMap a (D 1 + J (D Complex.I)) := by
  have hs (u : V) : J (J u) = -u := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using DFunLike.congr_fun hJ u
  let E := D 1 + J (D Complex.I)
  calc
    D a + J (D (Complex.I * a)) = J (D (Complex.I * a) - J (D a)) := by
      rw [map_sub, hs]
      abel
    _ = J (polygonPhysicalCRFactor a J E) :=
      congrArg J (polygonPhysicalCRFactor_apply a J hJ D).symm
    _ = Floer.crDirectionChange J.toLinearMap a E := by
      simp only [polygonPhysicalCRFactor, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        zero_add, map_sub, map_smul, hs, Floer.crDirectionChange_apply, ContinuousLinearMap.coe_coe]
      module

/-- Complete weak data and the physical CR residual pull back through a
holomorphic source coordinate, with the derivative bounds reaching the side. -/
theorem weakCauchyRiemannOn_comp_conformal_closedWindow [CompleteSpace V]
    {p : ℝ≥0∞} {U K N : Set ℂ} {J : ℂ → V → V →L[ℝ] V} {R : ℂ → V → V}
    {u : ℂ → V} (hu : IsWeakCauchyRiemannOn p U J R u)
    (hJ : ∀ w ∈ U, J w (u w) * J w (u w) = -1)
    {Φ : ℂ → ℂ} (hN : IsOpen N) (hKN : K ⊆ N) (hΦ : ContDiffOn ℝ 1 Φ N)
    (hInj : InjOn Φ K) (hDet : ∀ z ∈ K, (fderiv ℝ Φ z).det ≠ 0)
    (hMaps : MapsTo Φ K U) (hInterior : MapsTo Φ (interior K) (interior U))
    (hAE : (volume.restrict (interior K)).map Φ ≪ (volume : Measure ℂ).restrict (interior U))
    (a : ℂ → ℂ) (hC : ∀ z ∈ K, ∀ v, fderiv ℝ Φ z v = a z * v) :
    IsWeakCauchyRiemannOn p K (fun z v ↦ J (Φ z) v)
      (fun z v ↦ Floer.crDirectionChange (J (Φ z) v).toLinearMap (a z) (R (Φ z) v))
      (u ∘ Φ) := by
  obtain ⟨hUC, hULp, D, hD, hDLp, hPDE⟩ := isWeakCauchyRiemannOn_iff.mp hu
  let Ω : Opens ℂ := Opens.interior K
  have hSub : (Ω : Set ℂ) ⊆ N := interior_subset.trans hKN
  have hΦΩ : ContDiffOn ℝ 1 Φ Ω := hΦ.mono hSub
  refine isWeakCauchyRiemannOn_iff.mpr ⟨hUC.comp (hΦ.continuousOn.mono hKN) hMaps,
    hULp.comp_contDiffOn_diffeo hN hΦ hInj hDet hKN hMaps,
    fun z ↦ (D (Φ z)).comp (fderiv ℝ Φ z), ?_,
    hDLp.comp_fderiv_contDiffOn_diffeo hN hΦ hInj hDet hKN hMaps, ?_⟩
  · exact hD.comp_contDiffOn_diffeo hΦΩ (hInj.mono interior_subset)
      (fun z hz ↦ hDet z (interior_subset hz)) hInterior
  · have hP := ae_comp_of_map_absolutelyContinuous
      (hΦΩ.continuousOn.aemeasurable Ω.isOpen.measurableSet) hAE hPDE
    filter_upwards [hP, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    have hzK := interior_subset hzΩ
    have hJz := hJ (Φ z) (hMaps hzK)
    change D (Φ z) (fderiv ℝ Φ z 1) + J (Φ z) (u (Φ z)) (D (Φ z) (fderiv ℝ Φ z Complex.I)) = _
    rw [hC z hzK, hC z hzK, mul_one, mul_comm (a z) Complex.I, polygonConformalCR_read _ hJz, hz]
    rfl

end JainFirst.NativeInterface
