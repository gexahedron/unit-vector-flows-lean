module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The exact literal physical vertical frame and Gram inverse at every compact strip centre. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The compact end evaluation of the ambient vertical derivative preserves
the literal physical central frame, including at a compactified end face. -/
theorem trineSpatialResidualVertical_at_compactCenter (q : Square) (v : Fibre) :
    fiberDerivative (trineSpatialResidualAmbient f) (trineSpatialFeatures f T q, 0) v =
      dι (f q) (trineSpatialCenterFrame f T q v) := by
  let Φ (x : Fibre) := trineSpatialCompactTube f T (q, x)
  let F := trineSpatialResidualAmbient f
  have he : (fun x : Fibre ↦ F (trineSpatialFeatures f T q, x)) =
      trineSpatialInclusion ∘ Φ := funext (trineSpatialResidualAmbient_eq_compactTube f T q)
  have h₀ := hasFDerivAt_fiberDerivative F (p := (trineSpatialFeatures f T q, (0 : Fibre)))
    ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) _)
  have hΦ := (contMDiff_trineSpatialCompactTube_fibre f T q).mdifferentiableAt (by simp)
    (x := (0 : Fibre))
  have hI := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := Φ 0)
  change HasFDerivAt (fun x : Fibre ↦ F (trineSpatialFeatures f T q, x)) _ 0 at h₀
  rw [he] at h₀
  have h := DFunLike.congr_fun (h₀.unique (hI.hasMFDerivAt.comp 0 hΦ.hasMFDerivAt).hasFDerivAt) v
  change _ = dι (Φ 0) (mfderiv 𝓘(ℝ, Fibre) I₃ Φ 0 v) at h
  rw [show Φ 0 = f q from trineSpatialCompactTube_zero f T q] at h
  let L : Fibre →L[ℝ] Ambient :=
    (tangentSpaceCastModel Iₐ (trineSpatialInclusion (f q))).toContinuousLinearMap.comp
      ((dι (f q)).comp (tangentSpaceCastModel I₃ (f q)).symm.toContinuousLinearMap)
  have h' : fiberDerivative F (trineSpatialFeatures f T q, 0) v = L (mfderiv 𝓘(ℝ, Fibre) I₃ Φ 0 v) := h
  have hv : (mfderiv 𝓘(ℝ, Fibre) I₃ Φ 0 v : Fibre) = trineSpatialCenterFrame f T q v :=
    trineSpatialCompactTube_mfderiv_zero f T q v
  exact h'.trans (congrArg L hv)

/-- At every compact centre the Gram readout returns the exact physical
central frame inverse, independently of a weighted within-strip state. -/
theorem trineSpatialResidualRead_at_compactCenter (q : Square) (v : TangentSpace I₃ (f q)) :
    trineSpatialResidualRead f (trineSpatialFeatures f T q, 0) (dι (f q) v) =
      (trineSpatialCenterFrame f T q).symm v := by
  let C := trineSpatialCenterFrame f T q
  obtain ⟨U, r, _, hr, hR, hD⟩ := exists_trineSpatialResidualDomain f T
  have hZ : (trineSpatialFeatures f T q, 0) ∈ trineSpatialResidualDomain f :=
    hD ⟨hR (mem_range_self q), mem_ball_self hr⟩
  have h := trineSpatialResidualVertical_at_compactCenter f T q (C.symm v)
  change _ = dι (f q) (C (C.symm v)) at h
  rw [C.apply_symm_apply] at h
  rw [← h]
  exact trineSpatialResidualRead_apply f _ hZ _

end JainFirst.Pairwise.TrineAmbient
