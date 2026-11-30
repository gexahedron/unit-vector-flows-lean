module

public import JainFirst.PaperFaithful.Pearl.MixedPSSPerturbationData
public import JainFirst.NativeInterface.PolygonEndResidual
public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V4.PolygonCharts.ConformalEndEnergy

/-! Solutions of the constructed mixed datum have the actual ordinary
equation near the pearl attachment and the prescribed finite-energy
Hamiltonian equation on either physical end. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (d : PolygonDomain 0) (out : Bool) (P : StripData form) (hJ : form.Compatible J)


/-- On the attachment region the full perturbed derivative is exactly
the ordinary derivative, on every real tangent vector. -/
theorem mixedPSS_derivative_attachment (u : ℂ → M) {z : ℂ}
    (hz : z ∈ mixedPSSAttachmentRegion d) (hs : z ∈ d.surface) (v : ℂ) :
    ((mixedPSSPolygonData d out P hJ)).derivative u z v = mfderiv 𝓘(ℝ, ℂ) I u z v := by
  have hK : (fun x ↦ ((mixedPSSPolygonData d out P hJ)).hamiltonianForm z x v) = fun _ ↦ 0 := by
    funext x
    rw [(mixedPSSPolygonData_attachment d out P hJ hz x).1]
    rfl
  rw [PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm _ _ hs, hK,
    form.hamiltonianVectorField_const]
  simp

variable {labels : Fin 1 → Set M} {ends : Fin 1 → C(ChordInterval, M)}
  (u : Polygon (I := I) (form := form) ((mixedPSSPolygonData d out P hJ)) labels ends)

include d out P hJ u

/-- Every actual mixed solution is J-holomorphic on the ordinary
attachment neighborhood. This is an equation for the unchanged map. -/
theorem mixedPSS_solution_attachment {z : ℂ} (hz : z ∈ mixedPSSAttachmentRegion d)
    (hi : z ∈ openDisc) :
    mfderiv 𝓘(ℝ, ℂ) I u.toFun z Complex.I =
      J (u.toFun z) (mfderiv 𝓘(ℝ, ℂ) I u.toFun z (1 : ℂ)) := by
  have h := u.equation z hi
  have hs := DiscBoundaryExpansion.openDisc_subset_surface d hi
  rw [mixedPSS_derivative_attachment d out P hJ _ hz hs,
    mixedPSS_derivative_attachment d out P hJ _ hz hs,
    (mixedPSSPolygonData_attachment d out P hJ hz (u.toFun z)).2] at h
  exact h

/-- The full covariant derivative on the physical end reads the
prescribed Hamiltonian, including the positive-end time reversal. -/
theorem mixedPSS_derivative_end {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip out))
    (v : ℝ × ℝ) :
    ((mixedPSSPolygonData d out P hJ)).derivative u.toFun ((mixedPSSEndChart d out) p) (fderiv ℝ (mixedPSSEndChart d out) p v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p v -
        v.2 • form.hamiltonianVectorField (fun x ↦ P.hamiltonian (p.2, x)) (u.toFun ((mixedPSSEndChart d out) p)) := by
  have hi := mixedPSSEndChart_mapsTo_interior d out hp
  have hs := DiscBoundaryExpansion.openDisc_subset_surface d hi
  have hm : d.surface ∈ 𝓝 ((mixedPSSEndChart d out) p) := mem_of_superset (Metric.isOpen_ball.mem_nhds hi)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hu := ((u.smooth _ hs).mdifferentiableWithinAt (by simp)).mdifferentiableAt hm
  have he := ((mixedPSSEndChart_smooth d out).contDiffAt
    (mem_interior_iff_mem_nhds.mp hp)).differentiableAt (by simp)
  have hchain := mfderiv_comp p hu he.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hchain
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p v =
      mfderiv 𝓘(ℝ, ℂ) I u.toFun (mixedPSSEndChart d out p)
        (fderiv ℝ (mixedPSSEndChart d out) p v) := DFunLike.congr_fun hchain v
  have hK : (fun x ↦ ((mixedPSSPolygonData d out P hJ)).hamiltonianForm ((mixedPSSEndChart d out) p) x (fderiv ℝ (mixedPSSEndChart d out) p v)) =
      v.2 • (fun x ↦ P.hamiltonian (p.2, x)) := by
    funext x
    have h := (mixedPSSPolygonData_matchesEnd d out P hJ (interior_subset hp) x).1 v
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)] at h
    exact h
  rw [PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm _ _ hs, hK,
    form.hamiltonianVectorField_const_smul, hv]

/-- In either physical direction the actual mixed solution obeys the
original Hamiltonian strip equation, with its original time coordinate. -/
theorem mixedPSS_solution_end {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip out)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (1, 0) +
      P.complexStructure.tangentEndomorphism (p.2, u.toFun ((mixedPSSEndChart d out) p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (0, 1) -
          form.hamiltonianVectorField (fun x ↦ P.hamiltonian (p.2, x)) (u.toFun ((mixedPSSEndChart d out) p))) = 0 := by
  have hr : ((mixedPSSPolygonData d out P hJ)).residualAlong u.toFun ((mixedPSSEndChart d out) p) (fderiv ℝ (mixedPSSEndChart d out) p (1, 0)) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange, PolygonData.residualAlong_one,
      u.equation _ (mixedPSSEndChart_mapsTo_interior d out hp), sub_self, map_zero]
  rw [PolygonData.residualAlong, ← mixedPSSEndChart_conformal d out hp,
    mixedPSS_derivative_end d out P hJ u hp (0, 1),
    mixedPSS_derivative_end d out P hJ u hp (1, 0)] at hr
  simp only [one_smul, zero_smul, sub_zero] at hr
  have hStruct := (mixedPSSPolygonData_matchesEnd d out P hJ
    (interior_subset hp) (u.toFun ((mixedPSSEndChart d out) p))).2
  change (((mixedPSSPolygonData d out P hJ)).complexStructure ((mixedPSSEndChart d out) p)).toEndomorphism (u.toFun ((mixedPSSEndChart d out) p)) =
    P.complexStructure.tangentEndomorphism (p.2, u.toFun ((mixedPSSEndChart d out) p)) at hStruct
  change _ - (((mixedPSSPolygonData d out P hJ)).complexStructure ((mixedPSSEndChart d out) p)).toEndomorphism (u.toFun ((mixedPSSEndChart d out) p)) _ = 0 at hr
  rw [hStruct, sub_eq_zero] at hr
  rw [hr]
  have hsq := P.complexStructure.tangentEndomorphism_apply_apply
    (p.2, u.toFun (mixedPSSEndChart d out p))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (1, 0))
  exact (congrArg (fun w : TangentSpace I (u.toFun (mixedPSSEndChart d out p)) ↦
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (1, 0) + w)
    hsq).trans (add_neg_cancel _)

/-- Exact conformal density for the unchanged Hamiltonian strip data. -/
theorem mixedPSS_solution_end_density {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip out)) :
    form.eval₂ (u.toFun ((mixedPSSEndChart d out) p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (0, 1) -
          form.hamiltonianVectorField (fun x ↦ P.hamiltonian (p.2, x)) (u.toFun ((mixedPSSEndChart d out) p))) =
      Complex.normSq (fderiv ℝ (mixedPSSEndChart d out) p (1, 0)) * ((mixedPSSPolygonData d out P hJ)).energyDensity u.toFun ((mixedPSSEndChart d out) p) := by
  rw [← ((mixedPSSPolygonData d out P hJ)).energyDensity_conformalDirection u.toFun ((mixedPSSEndChart d out) p) (fderiv ℝ (mixedPSSEndChart d out) p (1, 0)),
    ← mixedPSSEndChart_conformal d out hp,
    mixedPSS_derivative_end d out P hJ u hp (1, 0),
    mixedPSS_derivative_end d out P hJ u hp (0, 1)]
  simp only [zero_smul, sub_zero, one_smul]

/-- Native finite polygon energy gives finite physical strip energy
on each end, with the original real Lebesgue measure. -/
theorem mixedPSS_solution_end_finiteEnergy :
    IntegrableOn (fun p : ℝ × ℝ ↦ form.eval₂ (u.toFun ((mixedPSSEndChart d out) p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ u.toFun (mixedPSSEndChart d out q)) p (0, 1) -
          form.hamiltonianVectorField (fun x ↦ P.hamiltonian (p.2, x)) (u.toFun ((mixedPSSEndChart d out) p))))
      (interior (endHalfStrip out)) := by
  have he (p : ℝ × ℝ) (hp : p ∈ interior (endHalfStrip out)) :
      DifferentiableAt ℝ (mixedPSSEndChart d out) p :=
    ((mixedPSSEndChart_smooth d out).contDiffAt
      (mem_interior_iff_mem_nhds.mp hp)).differentiableAt (by simp)
  have hImage : (mixedPSSEndChart d out) '' interior (endHalfStrip out) ⊆ openDisc :=
    image_subset_iff.mpr (mixedPSSEndChart_mapsTo_interior d out)
  have h := integrableOn_stripConformal_pullback isOpen_interior he
    (fun _ hp ↦ mixedPSSEndChart_conformal d out hp)
    ((mixedPSSEndChart_injOn d out).mono interior_subset)
    (u.finiteEnergy.mono_set hImage)
  exact h.congr_fun (fun p hp ↦ (mixedPSS_solution_end_density d out P hJ u hp).symm)
    isOpen_interior.measurableSet

end JainFirst.PaperFaithful.Pearl
