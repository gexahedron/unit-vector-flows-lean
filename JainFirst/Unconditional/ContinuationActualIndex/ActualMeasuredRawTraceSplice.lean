module
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredRealCoordinateGauge

/-! Undo the actual physical compact splice on the true weighted trace,
in the measured coordinates belonging to that same original frame. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 850000

variable {D V : Type} [Fintype D] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "endFace" b:max => ite (b = true) chordFinish chordStart

/-- Applying the same physical splice in Euclidean coordinates cancels
the normalization of the two retained native sides. -/
theorem actualMeasuredSplice_rawTrace_readback
    (e : Fibre ≃L[ℝ] V) (P P' : Submodule ℝ Fibre) (am ap : ℝ)
    (b : Bool) (s : ℝ)
    (hP : P'.map (continuationIndexSplicedShear am ap (s, (endFace b : ℝ))).toLinearMap = P) :
    (P'.map e.toLinearMap).map
      ((e.symm.trans (continuationIndexFibreShearEquiv
        ((endFace b : ℝ)*((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap)))).trans e).toLinearMap =
      P.map e.toLinearMap := by
  let S := continuationIndexFibreShearEquiv (D := D)
    ((endFace b : ℝ)*((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap))
  let q := (s,(endFace b : ℝ))
  have hS : S.toLinearMap = (continuationIndexSplicedShear am ap q).toLinearMap := rfl
  have h := measuredRealGauge_map_native_plane e S P'
  change (P'.map e.toLinearMap).map (measuredRealGauge e S).toLinearMap = P.map e.toLinearMap
  have hPS : P'.map S.toLinearMap = P := by simpa only [hS] using hP
  exact h.trans (congrArg (fun T : Submodule ℝ Fibre ↦ T.map e.toLinearMap) hPS)

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMeasuredSplice_rawTrace_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMeasuredSplice_rawTrace_readback

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

