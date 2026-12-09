module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! At each true frozen end, the same complementary derivative can
be read across an entire analytic model strip. Its normalized trace
planes and exact vanishing covariant defect are literal at that end. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 110000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Planes" => (Bool → ℝ → Submodule ℝ Fibre)
local notation "edge" b => (ite (b = true) (1 : ℝ) 0)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)


omit [Fintype D] in
/-- When both input gains are the same actual end gain, the selected
smooth splice is exactly that whole transverse end map, for every real
longitudinal coordinate. -/
theorem continuationIndexSplicedShear_constGain (a : ℝ) (z : Point) :
    continuationIndexSplicedShear (D := D) a a z = continuationIndexFibreShear (z.2 * a) := by
  unfold continuationIndexSplicedShear
  congr 1
  ring

/-- The physical completed full-time end map and its inverse keep the
literal raw trace and have exactly zero derivative defect after the
original frozen cancellation. Norm bounds are those of the existing
same true shear, not of a new endpoint chart. -/
theorem exists_selectedFrozenShearEndFibreMaps
    (P : Bool → Submodule ℝ Fibre) (a : ℝ) (J Z : ℝ → Endo)
    (hCancel : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      J t (deriv (fun w ↦ continuationIndexFibreShear (D := D) (w * a)) t x) +
        Z t (continuationIndexFibreShear (t * a) x) = 0) :
    let Pr : Planes := fun b _ ↦ P b
    let Q : Planes := fun b _ ↦ (P b).comap (continuationIndexFibreShear (D := D) ((edge b)*a)).toLinearMap
    ∃ (A : StripFibreMap Q Pr) (B : StripFibreMap Pr Q),
      (∀ z, A.toFun z = continuationIndexFibreShear (z.2*a)) ∧
      (∀ z, B.toFun z = continuationIndexFibreShear (-(z.2*a))) ∧
      (∀ z x, B.toFun z (A.toFun z x) = x) ∧ (∀ z x, A.toFun z (B.toFun z x) = x) ∧
      ∀ᵐ z ∂ν, stripFibreCRCorrection A.toFun (J ∘ Prod.snd) 0 (Z ∘ Prod.snd) z = 0 := by
  let Pr : Planes := fun b _ ↦ P b
  let Q : Planes := fun b _ ↦ (P b).comap (continuationIndexFibreShear (D := D) ((edge b)*a)).toLinearMap
  have hPlane : continuationIndexNormalizedPlanes Pr a a = Q := by
    funext b s
    change (P b).comap (continuationIndexSplicedShear (D := D) a a (s,edge b)).toLinearMap =
      (P b).comap (continuationIndexFibreShear (D := D) ((edge b)*a)).toLinearMap
    rw [continuationIndexSplicedShear_constGain]
  obtain ⟨A,B,hA,hB,hBA,hAB⟩ := exists_continuationIndexSplicedShear_fibreMaps (D := D) Pr a a
  let g : ℝ → Endo := fun t ↦ continuationIndexFibreShear (D := D) (t*a)
  have hAg : A.toFun = g ∘ Prod.snd := by
    rw [hA]
    funext z
    exact continuationIndexSplicedShear_constGain a z
  have hBg (z : Point) : B.toFun z = continuationIndexFibreShear (-(z.2*a)) := by
    rw [hB,continuationIndexSplicedShear_constGain,mul_neg]
  have hg : ContDiff ℝ ∞ g := (contDiff_continuationIndexFibreShear (D := D)).comp
    (contDiff_id.mul contDiff_const)
  have hD (z : Point) :
      fderiv ℝ A.toFun z = (fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [hAg]
    exact (((hg.differentiable (by simp) _).hasFDerivAt).comp z
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).fderiv
  have hZero : ∀ᵐ z ∂ν, stripFibreCRCorrection A.toFun (J ∘ Prod.snd) 0 (Z ∘ Prod.snd) z = 0 := by
    filter_upwards [Floer.openStrip_ae] with z hz
    apply ContinuousLinearMap.ext
    intro x
    have hd0 : (fderiv ℝ A.toFun z) (1,0) = 0 := by
      rw [hD,ContinuousLinearMap.comp_apply]
      change (fderiv ℝ g z.2) 0 = 0
      exact ContinuousLinearMap.map_zero (fderiv ℝ g z.2)
    have hd1 : (fderiv ℝ A.toFun z) (0,1) = deriv g z.2 := by
      rw [hD,ContinuousLinearMap.comp_apply]
      change (fderiv ℝ g z.2) (1 : ℝ) = deriv g z.2
      exact fderiv_apply_one_eq_deriv
    have hAt : A.toFun z = continuationIndexFibreShear (z.2*a) := congrFun hAg z
    have hOp : stripFibreCRCorrection A.toFun (J ∘ Prod.snd) 0 (Z ∘ Prod.snd) z =
        (Z z.2).comp (continuationIndexFibreShear (z.2*a)) + (J z.2).comp (deriv g z.2) := by
      change (Z z.2).comp (A.toFun z) - (A.toFun z).comp (0 : Endo) +
        fderiv ℝ A.toFun z (1,0) + (J z.2).comp (fderiv ℝ A.toFun z (0,1)) = _
      rw [ContinuousLinearMap.comp_zero,sub_zero,hd0,add_zero,hd1,hAt]
    rw [hOp]
    change Z z.2 (continuationIndexFibreShear (D := D) (z.2*a) x) +
      J z.2 (deriv g z.2 x) = (0 : Fibre)
    exact (add_comm _ _).trans (hCancel z.2 hz x)
  have hout :
      ∃ (A : StripFibreMap (continuationIndexNormalizedPlanes Pr a a) Pr)
        (B : StripFibreMap Pr (continuationIndexNormalizedPlanes Pr a a)),
      (∀ z, A.toFun z = continuationIndexFibreShear (z.2*a)) ∧
      (∀ z, B.toFun z = continuationIndexFibreShear (-(z.2*a))) ∧
      (∀ z x, B.toFun z (A.toFun z x) = x) ∧ (∀ z x, A.toFun z (B.toFun z x) = x) ∧
      ∀ᵐ z ∂ν, stripFibreCRCorrection A.toFun (J ∘ Prod.snd) 0 (Z ∘ Prod.snd) z = 0 :=
    ⟨A,B,fun z ↦ congrFun hAg z,hBg,hBA,hAB,hZero⟩
  change ∃ (A : StripFibreMap Q Pr) (B : StripFibreMap Pr Q), _
  rwa [hPlane] at hout

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selectedFrozenShearEndFibreMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selectedFrozenShearEndFibreMaps

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_constGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_constGain
