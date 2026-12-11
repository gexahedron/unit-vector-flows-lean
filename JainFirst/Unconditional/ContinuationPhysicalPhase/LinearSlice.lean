module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence
import all JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence

/-!
# One physical phase on the original weighted trace source

A normalized compact interior test gives a nonzero continuous linear
functional on the literal `StripW1p δ planes 4`, at every shift and for every
fixed fibre equivalence. The separation argument uses the existing compact
smooth interior state construction; its traces vanish on the actual two
boundary planes. It does not enlarge or replace the source.

The functional has a bounded linear right inverse and a closed kernel of
codimension one. This right inverse belongs to the scalar phase functional.
It gives no inverse, kernel dimension or transversality statement about a
Floer derivative. No bound uniform in the neck is asserted here.

The literal-twist corollaries write the exact defining expression of
`literalPhaseFunctional`, namely the same upstream source functional with
the inverse twist. No functional is redefined. Physical pullback and
continuity under the retained equation gauges are separate obligations.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- A normalized test detects an actual compact interior state in the
unchanged weighted source, for arbitrary original boundary planes. -/
theorem exists_sourceFunctional_positive
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    ∃ x : StripW1p δ planes 4,
      0 < K.sourceFunctional hδ a e x := by
  let J : InteriorPhaseTest E := {
    cutoff := 0
    smooth := contDiff_const
    compact := HasCompactSupport.zero
    interior := by simp
    covector := 0
  }
  obtain ⟨x, hx, -⟩ :=
    K.exists_separating_source_state (planes := planes) J hδ a 0 e
      (ContinuousLinearEquiv.refl ℝ E)
      (K.cutoff_ne_zero_of_normalized hnorm)
      (K.covector_ne_zero_of_normalized hnorm)
      (by intro z; simp [J])
  exact ⟨x, hx⟩

/-- A compact interior displacement gives a bounded linear right inverse
of this scalar phase, on the literal retained trace source. -/
theorem exists_sourceFunctional_rightInverse
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    ∃ Q : ℝ →L[ℝ] StripW1p δ planes 4,
      (K.sourceFunctional hδ a e).comp Q = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨x, hx⟩ := exists_sourceFunctional_positive (planes := planes) K hδ a e hnorm
  let L : StripW1p δ planes 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
  change 0 < L x at hx
  let Q : ℝ →L[ℝ] StripW1p δ planes 4 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((L x)⁻¹ • x)
  refine ⟨Q, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change L (t • ((L x)⁻¹ • x)) = t
  simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hx.ne', mul_one]

/-- Every scalar is realized by a state of the same original completion. -/
theorem sourceFunctional_surjective
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    Surjective (K.sourceFunctional (planes := planes) hδ a e) := by
  obtain ⟨Q, hQ⟩ := exists_sourceFunctional_rightInverse (planes := planes) K hδ a e hnorm
  intro t
  exact ⟨Q t, DFunLike.congr_fun hQ t⟩

/-- The nonzero covector is proved on the source with its true traces,
rather than only on the ambient space of raw jets. -/
theorem sourceFunctional_ne_zero
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    K.sourceFunctional (planes := planes) hδ a e ≠ 0 := by
  intro hzero
  obtain ⟨x, hx⟩ := sourceFunctional_surjective (planes := planes) K hδ a e hnorm 1
  simp [hzero] at hx

/-- The exact one-phase kernel is closed and its original-source
quotient has dimension one. -/
theorem sourceFunctional_closed_codim_one
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    let L : StripW1p δ planes 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
    IsClosed (L.ker : Set (StripW1p δ planes 4)) ∧
      Module.finrank ℝ (StripW1p δ planes 4 ⧸ L.ker) = 1 := by
  dsimp only
  let L : StripW1p δ planes 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
  have hsurj : Surjective L.toLinearMap :=
    sourceFunctional_surjective (planes := planes) K hδ a e hnorm
  refine ⟨L.isClosed_ker, ?_⟩
  calc
    _ = Module.finrank ℝ ℝ := (L.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq
    _ = 1 := by simp

/-- The literal original-source functional retains the prescribed
constant twist and is nonzero and onto. -/
theorem literalPhaseFunctional_nonzero_surjective
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    K.sourceFunctional (planes := planes) hδ a Θ.symm.toContinuousLinearEquiv ≠ 0 ∧
      Surjective (K.sourceFunctional (planes := planes) hδ a Θ.symm.toContinuousLinearEquiv) :=
  ⟨sourceFunctional_ne_zero K hδ a Θ.symm.toContinuousLinearEquiv hnorm,
    sourceFunctional_surjective K hδ a Θ.symm.toContinuousLinearEquiv hnorm⟩

/-- The same literal-twist functional has an actual scalar right inverse. -/
theorem exists_literalPhaseFunctional_rightInverse
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    ∃ Q : ℝ →L[ℝ] StripW1p δ planes 4,
      (K.sourceFunctional hδ a Θ.symm.toContinuousLinearEquiv).comp Q = ContinuousLinearMap.id ℝ ℝ :=
  exists_sourceFunctional_rightInverse K hδ a Θ.symm.toContinuousLinearEquiv hnorm

/-- The retained twist preserves the exact closed codimension-one slice,
without changing the original weighted source or its boundary planes. -/
theorem literalPhaseFunctional_closed_codim_one
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {f : Point → E}
    (hnorm : (∫ z, K.cutoff z * K.covector (f z)) = 1) :
    let L := K.sourceFunctional (planes := planes) hδ a Θ.symm.toContinuousLinearEquiv
    IsClosed (L.ker : Set (StripW1p δ planes 4)) ∧
      Module.finrank ℝ (StripW1p δ planes 4 ⧸ L.ker) = 1 :=
  sourceFunctional_closed_codim_one K hδ a Θ.symm.toContinuousLinearEquiv hnorm

end JainFirst.Unconditional.ContinuationPhysicalPhase
