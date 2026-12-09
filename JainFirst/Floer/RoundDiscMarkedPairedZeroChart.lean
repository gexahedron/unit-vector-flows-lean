module

public import JainFirst.DiscSobolevBoundaryChart
import all JainFirst.DiscSobolevBoundaryChart

/-!
# Evaluation coordinates from the actual paired nonlinear section

An invertible derivative of a paired CR-and-readout map gives an actual
local chart of the zero set of the first component, with the second
component as its exact coordinate and a smooth inverse.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {X Y R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The prescribed second readout is a local coordinate on the literal zero
set of the first component of a smooth paired section. -/
theorem exists_markedPairedZeroChart (F : X → Y × R) (D : X ≃L[ℝ] Y × R)
    (hC : ContDiffAt ℝ ∞ F 0) (hD : HasFDerivAt F D.toContinuousLinearMap 0)
    (h₀ : F 0 = 0) {U : Set X} (hU : IsOpen U) (hu : 0 ∈ U) :
    ∃ (k : OpenPartialHomeomorph {x | (F x).1 = 0} R) (hz : (F 0).1 = 0),
      (⟨0, hz⟩ : {x | (F x).1 = 0}) ∈ k.source ∧ k ⟨0, hz⟩ = 0 ∧
        0 ∈ k.target ∧ ContDiffAt ℝ ∞ (fun p ↦ (k.symm p).val) 0 ∧
      ∀ x ∈ k.source, x.val ∈ U ∧ k x = (F x.val).2 := by
  let Z : Set X := {x | (F x).1 = 0}
  let Q : Set (Y × R) := {y | y.1 = 0}
  have hs : HasStrictFDerivAt F D.toContinuousLinearMap 0 := hC.hasStrictFDerivAt hD (by simp)
  let J := hs.toOpenPartialHomeomorph F
  have hJ : (J : X → Y × R) = F := hs.toOpenPartialHomeomorph_coe
  have hJ₀ : (0 : X) ∈ J.source := hs.mem_toOpenPartialHomeomorph_source
  let E := J.restrOpen U hU
  have hE : (E : X → Y × R) = F := hJ
  have hE₀ : (0 : X) ∈ E.source := ⟨hJ₀, hu⟩
  have hEQ : ∀ x ∈ E.source, x ∈ Z ↔ E x ∈ Q := by
    intro x _
    change (F x).1 = 0 ↔ (E x).1 = 0
    rw [hE]
  have hEZ : ∀ y ∈ E.target, y ∈ Q ↔ E.symm y ∈ Z := by
    intro y hy
    have h := (hEQ _ (E.map_target hy)).symm
    rwa [E.right_inv hy] at h
  have hz : (F 0).1 = 0 := congrArg (fun y : Y × R ↦ y.1) h₀
  let z₀ : Z := ⟨0, hz⟩
  let q₀ : Q := ⟨0, rfl⟩
  let l := DiscSobolev.restrictBoundary E Z Q z₀ q₀ hEQ
  let H : Q ≃ₜ R :=
    { toFun := fun p ↦ p.val.2
      invFun := fun p ↦ ⟨(0, p), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  let k := l.trans H.toOpenPartialHomeomorph
  have hz₀ : z₀ ∈ k.source := ⟨hE₀, trivial⟩
  have hread (ξ : Z) (hξ : ξ ∈ k.source) : k ξ = (F ξ.val).2 := by
    have hh := DiscSobolev.restrictBoundary_apply E Z Q z₀ q₀ hEQ ξ hξ.1
    rw [hE] at hh
    exact congrArg (fun y : Y × R ↦ y.2) hh
  have hk₀ : k z₀ = 0 := by
    rw [hread z₀ hz₀]
    exact congrArg (fun y : Y × R ↦ y.2) h₀
  have hInv₀ : J.symm 0 = 0 := by
    have h := J.left_inv hJ₀
    rwa [hJ, h₀] at h
  have hinv : ContDiffAt ℝ ∞ J.symm 0 := by
    have hT : (0 : Y × R) ∈ J.target := by
      have h := J.map_source hJ₀
      rwa [hJ, h₀] at h
    apply J.contDiffAt_symm (f₀' := D) hT
    · rwa [hJ, hInv₀]
    · rwa [hJ, hInv₀]
  refine ⟨k, hz, hz₀, hk₀, hk₀ ▸ k.map_source hz₀, ?_, ?_⟩
  · have hh : ContDiffAt ℝ ∞ (fun p : R ↦ (0, p) : R → Y × R) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    have hComp : ContDiffAt ℝ ∞ (fun p : R ↦ J.symm (0, p)) 0 := hinv.comp 0 hh
    apply hComp.congr_of_eventuallyEq
    filter_upwards [k.open_target.mem_nhds (hk₀ ▸ k.map_source hz₀)] with p hp
    have hHp : H.symm p ∈ l.target := hp.2
    exact DiscSobolev.restrictBoundary_apply E.symm Q Z q₀ z₀ hEZ (H.symm p) hHp
  · intro x hx
    exact ⟨hx.1.2, hread x hx⟩

end JainFirst.Floer
