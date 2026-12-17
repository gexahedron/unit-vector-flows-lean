module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmWeight
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndParametrix
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! Translate a genuine localized end model by its signed weight without
altering its geometric frame defect. Both end frame maps vanish outside
their supports, on which the original weight shift is that same constant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

def subtractScalar (B : Point → Endo) (a : Point → ℝ) (z : Point) : Endo :=
  B z - a z • ContinuousLinearMap.id ℝ V

theorem commutator_subtractScalar (F J S T : Point → Endo) (a b : Point → ℝ)
    (z : Point) (h : a z = b z ∨ F z = 0) :
    stripFibreCRCorrection F J (subtractScalar S a) (subtractScalar T b) z =
      stripFibreCRCorrection F J S T z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [stripFibreCRCorrection, subtractScalar, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
  rcases h with he | he
  · rw [he]
    abel
  · simp [he]

/-- Passing to the signed end symbol gives exactly the same cutoff patch.
No extra zeroth-order defect is introduced at either end. -/
def timeEndPatch_with_signedWeight
    {P : Planes} {J S : Point → Endo}
    (F : CobordismFixedBoundaryTimeEndPatch P J S) (δ a : ℝ)
    (hIn : ∀ᵐ z ∂ν, signedWeight δ z.1 = a ∨ F.intoModel.toFun z = 0)
    (hOut : ∀ᵐ z ∂ν, signedWeight δ z.1 = a ∨ F.outOfModel.toFun z = 0) :
    CobordismFixedBoundaryTimeEndPatch P J (subtractScalar S (fun z ↦ signedWeight δ z.1)) := by
  have hI : stripFibreCRCorrection F.intoModel.toFun F.modelPrincipal
      (subtractScalar S (fun z ↦ signedWeight δ z.1))
      (subtractScalar F.modelPotential (fun _ ↦ a)) =ᵐ[ν]
      stripFibreCRCorrection F.intoModel.toFun F.modelPrincipal S F.modelPotential :=
    hIn.mono fun z hz ↦ commutator_subtractScalar _ _ _ _ _ _ z hz
  have hO : stripFibreCRCorrection F.outOfModel.toFun J
      (subtractScalar F.modelPotential (fun _ ↦ a))
      (subtractScalar S (fun z ↦ signedWeight δ z.1)) =ᵐ[ν]
      stripFibreCRCorrection F.outOfModel.toFun J F.modelPotential S :=
    hOut.mono fun z hz ↦ commutator_subtractScalar _ _ _ _ _ _ z (hz.imp Eq.symm id)
  refine
    { modelPlanes := F.modelPlanes
      modelPrincipal := F.modelPrincipal
      modelPotential := subtractScalar F.modelPotential (fun _ ↦ a)
      modelSymbol := stripDirectionalSymbol F.modelSymbol a
      modelExact := ?_
      intoModel := F.intoModel
      outOfModel := F.outOfModel
      intoPrincipal := F.intoPrincipal
      outPrincipal := F.outPrincipal
      intoBound := (memLp_congr_ae hI).2 F.intoBound
      outBound := (memLp_congr_ae hO).2 F.outBound
      intoDecay := ?_
      outDecay := ?_ }
  · filter_upwards [stripDirectionalSymbol_ae F.modelSymbol a, F.modelExact]
      with z hNew hOld q
    rw [hNew, hOld]
    simp only [subtractScalar, sub_apply, smul_apply, id_apply]
    abel
  · obtain ⟨C, hC, r, hr, h⟩ := F.intoDecay
    exact ⟨C, hC, r, hr, (hI.and h).mono (fun z hz ↦ hz.1.symm ▸ hz.2)⟩
  · obtain ⟨C, hC, r, hr, h⟩ := F.outDecay
    exact ⟨C, hC, r, hr, (hO.and h).mono (fun z hz ↦ hz.1.symm ▸ hz.2)⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
