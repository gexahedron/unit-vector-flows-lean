module

public import JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.DiscSobolev
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse

/-!
# Closed native range and a smaller completion criterion

The full weak triangle operator has a bounded right inverse. The native image
is closed and contains the whole weak kernel. Consequently its image under the
weak operator is already closed. To identify the two completed source spaces,
it therefore suffices to solve the equation for a dense set of right-hand
sides in the native source. No approximation theorem preserving a moving real
boundary condition is needed for this reduction.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
  (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)
  (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf P w)

/-- The normalized Cartesian equation on the literal native compact-disc space. -/
def compactTrineDbarL : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ]
    DiscLp TrineComplexCoordinates q :=
  (boundaryDbarL hq id (triangleTangentPlanesOf P)).comp
    (compactTrineWeakL hq P planes hplanes)

/-- The normalized equation reads the original Cartesian residual with its
precise nonzero factor. -/
theorem compactTrineDbarL_residual
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactDiscLpRead (compactDiscResidualL planes x) =
      (-2 * I : ℂ) • compactTrineDbarL hq P planes hplanes x :=
  compactDiscResidualL_eq_dbarL planes x

/-- Normalization does not change the zero set of the native Cartesian residual. -/
theorem compactTrineDbarL_eq_zero_iff
    (x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactTrineDbarL hq P planes hplanes x = 0 ↔ compactDiscResidualL planes x = 0 :=
  (compactDiscResidualL_eq_zero_iff planes x).symm

/-- The normalized native operator has closed range. This uses the already
proved inclusion of the entire weak kernel in the native completion. -/
theorem isClosed_range_compactTrineDbarL :
    IsClosed (range (compactTrineDbarL hq P planes hplanes)) := by
  obtain ⟨Q, hQR, _⟩ := trineMarked_inverse hq P
  let R : DiscLp TrineComplexCoordinates q →L[ℝ] TrineMarkedDomain hq P :=
    Q.comp (ContinuousLinearMap.inl ℝ _ _)
  have hR (f : DiscLp TrineComplexCoordinates q) :
      boundaryDbarL hq id (triangleTangentPlanesOf P) (R f) = f :=
    congrArg Prod.fst (DFunLike.congr_fun hQR (f, 0))
  let V : DiscLp TrineComplexCoordinates q →L[ℝ] DiscW1p TrineComplexCoordinates q :=
    (boundarySubmodule hq id (triangleTangentPlanesOf P)).subtypeL.comp R
  have he : range (compactTrineDbarL hq P planes hplanes) =
      V ⁻¹' range (compactDiscWeakL (p := (q : ℝ≥0∞)) planes) := by
    ext f
    constructor
    · rintro ⟨x, hx⟩
      let y : TrineMarkedDomain hq P := R f - compactTrineWeakL hq P planes hplanes x
      have hy : boundaryDbarL hq id (triangleTangentPlanesOf P) y = 0 := by
        change boundaryDbarL hq id (triangleTangentPlanesOf P)
          (R f - compactTrineWeakL hq P planes hplanes x) = 0
        rw [map_sub, hR]
        exact sub_eq_zero.mpr hx.symm
      have hm := compactDiscRawJetL_mem_of_trine_kernel hq P planes hplanes y hy
      let z : CompactDiscW1p (p := (q : ℝ≥0∞)) planes := ⟨compactDiscRawJetL y.val, hm⟩
      have hz : compactDiscWeakL planes z = y.val :=
        compactDiscWeakL_compactDiscRawJetL planes y.val hm
      refine ⟨x + z, ?_⟩
      rw [map_add, hz]
      change compactDiscWeakL planes x + ((R f).val - compactDiscWeakL planes x) = (R f).val
      abel
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have heq : compactTrineWeakL hq P planes hplanes x = R f := Subtype.ext hx
      change boundaryDbarL hq id (triangleTangentPlanesOf P)
        (compactTrineWeakL hq P planes hplanes x) = f
      rw [heq, hR]
  rw [he]
  exact (compactDiscWeakL_isClosedEmbedding (p := (q : ℝ≥0∞)) planes).isClosed_range.preimage V.continuous

/-- Native solvability of the equation already identifies the entire source
completion, because every difference of two solutions is in the smooth kernel. -/
theorem compactTrineWeakL_surjective_of_dbar_surjective
    (hD : Surjective (compactTrineDbarL hq P planes hplanes)) :
    Surjective (compactTrineWeakL hq P planes hplanes) := by
  intro u
  obtain ⟨x, hx⟩ := hD (boundaryDbarL hq id (triangleTangentPlanesOf P) u)
  let y : TrineMarkedDomain hq P := u - compactTrineWeakL hq P planes hplanes x
  have hy : boundaryDbarL hq id (triangleTangentPlanesOf P) y = 0 := by
    change boundaryDbarL hq id (triangleTangentPlanesOf P)
      (u - compactTrineWeakL hq P planes hplanes x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  have hm := compactDiscRawJetL_mem_of_trine_kernel hq P planes hplanes y hy
  let z : CompactDiscW1p (p := (q : ℝ≥0∞)) planes := ⟨compactDiscRawJetL y.val, hm⟩
  have hz : compactTrineWeakL hq P planes hplanes z = y :=
    Subtype.ext (compactDiscWeakL_compactDiscRawJetL planes y.val hm)
  refine ⟨x + z, ?_⟩
  rw [map_add, hz]
  change compactTrineWeakL hq P planes hplanes x +
    (u - compactTrineWeakL hq P planes hplanes x) = u
  abel

/-- A dense set of explicitly solvable right-hand sides suffices; no rough
boundary-compatible density theorem is part of this criterion. -/
theorem compactTrineWeakL_surjective_of_dense_solvability
    (S : Set (DiscLp TrineComplexCoordinates q)) (hS : Dense S)
    (hsolve : ∀ f ∈ S, ∃ x : CompactDiscW1p (p := (q : ℝ≥0∞)) planes,
      compactTrineDbarL hq P planes hplanes x = f) :
    Surjective (compactTrineWeakL hq P planes hplanes) := by
  apply compactTrineWeakL_surjective_of_dbar_surjective hq P planes hplanes
  have hd : Dense (range (compactTrineDbarL hq P planes hplanes)) := hS.mono hsolve
  intro f
  have hf : f ∈ closure (range (compactTrineDbarL hq P planes hplanes)) := hd f
  rw [(isClosed_range_compactTrineDbarL hq P planes hplanes).closure_eq] at hf
  exact hf

end JainFirst.NativeInterface.V2
