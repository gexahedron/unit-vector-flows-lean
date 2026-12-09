module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
public import JainFirst.Floer.RoundDiscProductEquatorOffShell
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundDiscProductEquatorOffShell

/-! Exact physical nonlinear section of the selected original indexed
moving lower hemisphere, with its two actual constant factors. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "H" => roundTorusMovingHemisphereDiscIndexedTargetEquiv (q := q)
local notation "A" => roundTorusMovingHemisphereDiscIndexedResidual (q := q)
local notation "f₁" => roundTorusMovingHemisphereDiscNativeSection
local notation "d₁" => roundTorusMovingHemisphereDiscNativeResidual (q := q)
local notation "f₂" => roundDiscEquatorNativeResidual (q := q)

/-- The literal exact nonlinear physical section in its original indexed Lp target. -/
def roundTorusMovingHemisphereDiscIndexedSection (hq : 2 < q) (x : U) : Lp E q μ :=
  (H).symm (f₁ hq (G x).1, f₂ (G x).2.1, f₂ (G x).2.2)

theorem contDiff_roundTorusMovingHemisphereDiscIndexedSection (hq : 2 < q) :
    ContDiff ℝ ∞ (roundTorusMovingHemisphereDiscIndexedSection hq) := by
  have hf := contDiff_roundTorusMovingHemisphereDiscNativeSection hq
  exact (H).symm.toContinuousLinearMap.contDiff.comp
    (((hf.comp contDiff_fst).prodMk (((f₂).contDiff.comp contDiff_fst).prodMk
      ((f₂).contDiff.comp contDiff_snd) |>.comp contDiff_snd)).comp (G).toContinuousLinearMap.contDiff)

@[simp] theorem roundTorusMovingHemisphereDiscIndexedSection_zero (hq : 2 < q) :
    roundTorusMovingHemisphereDiscIndexedSection hq 0 = 0 := by
  simp [roundTorusMovingHemisphereDiscIndexedSection]

/-- At the actual zero the state derivative is the literal Cartesian
direct sum, in exactly the same completed source and target. -/
theorem hasFDerivAt_roundTorusMovingHemisphereDiscIndexedSection (hq : 2 < q) :
    HasFDerivAt (roundTorusMovingHemisphereDiscIndexedSection hq) A 0 := by
  have h₁ := hasFDerivAt_roundTorusMovingHemisphereDiscNativeSection hq
  have h₂ := (f₂).hasFDerivAt (x := (0 : RoundDiscEquatorNativeGraph (q := q)))
  have hp := h₁.prodMap (p := (0, (0, 0))) (h₂.prodMap (p := (0, 0)) h₂)
  have he : G 0 = (0, 0, 0) := (G).map_zero
  have h := (H).symm.toContinuousLinearMap.hasFDerivAt.comp 0
    ((show HasFDerivAt (fun x ↦ (f₁ hq x.1, f₂ x.2.1, f₂ x.2.2))
      ((d₁).prodMap ((f₂).prodMap f₂)) (G (0 : U)) from he.symm ▸ hp).comp 0
        ((G).toContinuousLinearMap.hasFDerivAt))
  exact h

theorem roundTorusMovingHemisphereDiscIndexedSection_eq_zero (hq : 2 < q) (x : U) :
    roundTorusMovingHemisphereDiscIndexedSection hq x = 0 ↔
      f₁ hq (G x).1 = 0 ∧ f₂ (G x).2.1 = 0 ∧ f₂ (G x).2.2 = 0 := by
  let b : Lp F q μ × Lp F q μ × Lp F q μ := (f₁ hq (G x).1, f₂ (G x).2.1, f₂ (G x).2.2)
  change (H).symm b = 0 ↔ _
  constructor
  · intro h
    have hb : b = 0 := (H).symm.injective (h.trans (H).symm.map_zero.symm)
    exact ⟨congrArg Prod.fst hb, congrArg (fun v ↦ v.2.1) hb, congrArg (fun v ↦ v.2.2) hb⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hb : b = 0 := Prod.ext h₁ (Prod.ext h₂ h₃)
    exact (congrArg (H).symm hb).trans (H).symm.map_zero

end JainFirst.NativeInterface.V2
