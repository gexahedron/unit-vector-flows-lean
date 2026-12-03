module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionChart
public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.NativeInterface.V2.Data

/-! Curved tangent transport for the actual original lower brane. The
ambient half turn and intrinsic circle inversion give the very same
embedded brane, including the ranges of its actual derivatives. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 95000

local notation "X" => (Fin 3 → UnitSphere)
local notation "C" => (Fin 3 → Circle)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "φ" => roundTorusMovingHemisphereDiscActiveInversion
local notation "κ" => roundTorusMovingHemisphereDiscActiveInversionCarrierDiffeomorph
local notation "trB" => roundDiscHamiltonianTransportBrane

private theorem tangentAt_reparametrized (i : Fin 3) (x : X) (v : TangentSpace Iπ x) :
    (trB (φ i) B).TangentAt x v ↔ (B).TangentAt x v := by
  let B' := trB (φ i) B
  let b : C → X := lowerParam 0
  let b' : C → X := (φ i) ∘ b
  have h (a : C) : b' a = b (κ i a) := roundTorusMovingHemisphereDiscActiveInversion_embedding i a
  have h' : b' = b ∘ κ i := funext h
  have hB : ContMDiff LowerModel Iπ ∞ b := contMDiff_lowerParam 0
  have hd (a : C) :
      (mfderiv LowerModel Iπ b' a : TangentSpace LowerModel a →L[ℝ] E) =
        (mfderiv LowerModel Iπ b (κ i a)).comp (mfderiv LowerModel LowerModel (κ i) a) := by
    rw [h', mfderiv_comp a (hB.mdifferentiable (by simp) _)
      ((κ i).mdifferentiable (by simp) _)]
  constructor
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change C at a
    change TangentSpace LowerModel a at w
    let w' := mfderiv LowerModel LowerModel (κ i) a w
    have H : B'.embedding a = (B).embedding (κ i a) := h a
    refine ⟨κ i a, H.symm.trans ha, mfderiv LowerModel Iπ b (κ i a) w', ⟨w', rfl⟩, ?_⟩
    have he := DFunLike.congr_fun (hd a) w
    change (mfderiv LowerModel Iπ b' a w : E) = mfderiv LowerModel Iπ b (κ i a) w' at he
    exact he.symm.trans (hw.trans hv)
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change C at a
    obtain ⟨a₀, rfl⟩ := (κ i).surjective a
    change TangentSpace LowerModel (κ i a₀) at w
    let R := (κ i).mfderivToContinuousLinearEquiv (by simp) a₀
    let w₀ := R.symm w
    have H := DFunLike.congr_fun ((κ i).mfderivToContinuousLinearEquiv_coe (by simp) (x := a₀)) w₀
    have hW : mfderiv LowerModel LowerModel (κ i) a₀ w₀ = w := H.symm.trans (R.apply_symm_apply w)
    have H' : B'.embedding a₀ = (B).embedding (κ i a₀) := h a₀
    refine ⟨a₀, H'.trans ha, mfderiv LowerModel Iπ b' a₀ w₀, ⟨w₀, rfl⟩, ?_⟩
    have he := DFunLike.congr_fun (hd a₀) w₀
    change (mfderiv LowerModel Iπ b' a₀ w₀ : E) =
      mfderiv LowerModel Iπ b (κ i a₀) (mfderiv LowerModel LowerModel (κ i) a₀ w₀) at he
    rw [hW] at he
    exact he.trans (hw.trans hv)

/-- The actual target is the same curved lower brane, not a surrogate
embedding or an assumed tangent-plane equivalence. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_tangentAt (i : Fin 3)
    (x : X) (v : TangentSpace Iπ x) :
    (B).TangentAt (φ i x) (mfderiv Iπ Iπ (φ i) x v) ↔ (B).TangentAt x v :=
  (tangentAt_reparametrized i (φ i x) (mfderiv Iπ Iπ (φ i) x v)).symm.trans
    (roundDiscHamiltonianTransportBrane_tangentAt (φ i) B (contMDiff_lowerParam 0) x v)

end JainFirst.NativeInterface.V2
