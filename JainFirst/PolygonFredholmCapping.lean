module

public import JainFirst.PolygonFredholmExcision
public import JainFirst.DiscRiemannRoch
import all JainFirst.DiscSobolev
import all JainFirst.DiscSplit

/-!
# Disc capping comparisons and the polygon index

A capping comparison identifies the direct sum of a fixed-domain polygon operator and
its end caps with a compact disc problem, up to a compact operator. Disc Riemann--Roch
then proves Fredholmness of both summands and the formula
`index = rank + Maslov(boundary loop) - index(caps)`.
Adjoining the marked-point variables gives the parametrized polygon index.

`CappingData` contains bounded maps and coordinate choices only. `CompactComparison`
and `RealizesLinearization` are separate hypotheses. In particular, no construction
of the comparison on a punctured weighted Sobolev space is asserted here. Proving
compactness requires control of the noncompact ends; compactness of a coefficient on
the compact disc does not by itself provide that control.
-/

public noncomputable section

open Module TauCeti
open scoped ENNReal NNReal

namespace JainFirst.PolygonFredholm

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Bounded coordinate data for a capping construction with `m` marked-point variables.
All realization, regularity and compactness assertions are stated separately. -/
structure CappingData (hp : 2 < p) (m : ℕ) (B F : Type)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The complex rank of the compactified bundle pair. -/
  rank : ℕ
  /-- The actual closed boundary loop in an extending disc frame. -/
  boundaryLoop : TotallyRealLoop (Fin rank → ℂ)
  /-- The completed fixed-domain source. -/
  fixedSource : Type
  /-- The fixed-domain source norm. -/
  [fixedSourceNorm : NormedAddCommGroup fixedSource]
  /-- Real scalars on the fixed-domain source. -/
  [fixedSourceSpace : NormedSpace ℝ fixedSource]
  /-- Completeness of the fixed-domain source. -/
  [fixedSourceComplete : CompleteSpace fixedSource]
  /-- The completed fixed-domain target. -/
  fixedTarget : Type
  /-- The fixed-domain target norm. -/
  [fixedTargetNorm : NormedAddCommGroup fixedTarget]
  /-- Real scalars on the fixed-domain target. -/
  [fixedTargetSpace : NormedSpace ℝ fixedTarget]
  /-- Completeness of the fixed-domain target. -/
  [fixedTargetComplete : CompleteSpace fixedTarget]
  /-- The fixed-domain polygon operator to be studied. -/
  fixedOperator : fixedSource →L[ℝ] fixedTarget
  /-- The domain of the auxiliary end-cap operator. -/
  capSource : Type
  /-- The cap-source norm. -/
  [capSourceNorm : NormedAddCommGroup capSource]
  /-- Real scalars on the cap source. -/
  [capSourceSpace : NormedSpace ℝ capSource]
  /-- Completeness of the cap source. -/
  [capSourceComplete : CompleteSpace capSource]
  /-- The target of the auxiliary end-cap operator. -/
  capTarget : Type
  /-- The cap-target norm. -/
  [capTargetNorm : NormedAddCommGroup capTarget]
  /-- Real scalars on the cap target. -/
  [capTargetSpace : NormedSpace ℝ capTarget]
  /-- Completeness of the cap target. -/
  [capTargetComplete : CompleteSpace capTarget]
  /-- The direct sum of the operators used to cap the punctures. -/
  capOperator : capSource →L[ℝ] capTarget
  /-- The bounded zeroth-order coefficient of the compact disc problem. -/
  discCoefficient : DiscSobolev.DiscLp ((Fin rank → ℂ) →L[ℝ] (Fin rank → ℂ)) ∞
  /-- Bounded source coordinates for excision. -/
  discSourceEquiv : (fixedSource × capSource) ≃L[ℝ]
    DiscSobolev.boundarySubmodule hp id (DiscSobolev.circlePlanes boundaryLoop)
  /-- Bounded target coordinates for excision. -/
  discTargetEquiv : (fixedTarget × capTarget) ≃L[ℝ]
    DiscSobolev.DiscLp (Fin rank → ℂ) p
  /-- The derivative in the finite marked-point directions. -/
  parameterOperator : (Fin m → ℝ) →L[ℝ] fixedTarget
  /-- Coordinates separating map variations from marked-point variations. -/
  sourceEquiv : B ≃L[ℝ] (fixedSource × (Fin m → ℝ))
  /-- Target coordinates for the actual nonlinear derivative. -/
  targetEquiv : F ≃L[ℝ] fixedTarget

attribute [instance] CappingData.fixedSourceNorm CappingData.fixedSourceSpace
  CappingData.fixedSourceComplete CappingData.fixedTargetNorm CappingData.fixedTargetSpace
  CappingData.fixedTargetComplete CappingData.capSourceNorm CappingData.capSourceSpace
  CappingData.capSourceComplete CappingData.capTargetNorm CappingData.capTargetSpace
  CappingData.capTargetComplete

variable {hp : 2 < p} {m : ℕ} {B F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The compact-disc operator appearing in the excision comparison. -/
abbrev CappingData.discOperator (C : CappingData hp m B F) :=
  DiscSobolev.boundaryDbarAddL hp id (DiscSobolev.circlePlanes C.boundaryLoop)
    C.discCoefficient

/-- The exact compactness obligation for linear capping, together with the regularity
of the actual boundary loop. Neither is an existence assertion about `CappingData`. -/
def CappingData.CompactComparison (C : CappingData hp m B F) : Prop :=
  DiscSobolev.IsC1TotallyRealBoundary (DiscSobolev.circlePlanes C.boundaryLoop) ∧
    IsCompactOperator
      (C.discTargetEquiv.toContinuousLinearMap.comp
          (C.fixedOperator.prodMap C.capOperator) -
        C.discOperator.comp C.discSourceEquiv.toContinuousLinearMap)

/-- The derivative in the capping coordinates is the actual operator, including all
finite marked-point directions. This condition must be proved for that derivative. -/
def CappingData.RealizesLinearization (C : CappingData hp m B F) (D : B →L[ℝ] F) : Prop :=
  C.targetEquiv.toContinuousLinearMap.comp D =
    (C.fixedOperator.coprod C.parameterOperator).comp C.sourceEquiv.toContinuousLinearMap

/-- The integer supplied by the closed boundary loop and the auxiliary cap operator.
It equals the fixed-domain index only after a capping comparison is proved. -/
def CappingData.viterboIndex (C : CappingData hp m B F) : ℤ :=
  C.rank + C.boundaryLoop.maslovIndex - C.capOperator.index

/-- Compact excision and disc Riemann--Roch prove Fredholmness and the integer
fixed-domain index. No cap Fredholm theorem is assumed in this implication. -/
theorem CappingData.fixed_isFredholm_index (C : CappingData hp m B F)
    (hC : C.CompactComparison) :
    C.fixedOperator.IsFredholm ∧ C.capOperator.IsFredholm ∧
      C.fixedOperator.index = C.viterboIndex := by
  obtain ⟨hdisc, hi⟩ := DiscSobolev.boundaryDbarAddL_isFredholm_index_maslov hp
    C.boundaryLoop hC.1 C.discCoefficient
  obtain ⟨hfixed, hcap, hindex⟩ := fredholm_index_cancel_cap
    C.fixedOperator C.capOperator C.discOperator C.discSourceEquiv C.discTargetEquiv
    hdisc hC.2
  exact ⟨hfixed, hcap, by simpa only [viterboIndex, hi] using hindex⟩

/-- The parametrized operator has index `rank + Maslov - cap index + m`, where `m`
is the full number of marked-point parameters. Surjectivity is not needed. -/
theorem CappingData.isFredholm_index (C : CappingData hp m B F)
    (D : B →L[ℝ] F) (hC : C.CompactComparison) (hD : C.RealizesLinearization D) :
    D.IsFredholm ∧ D.index = C.viterboIndex + m := by
  obtain ⟨hfixed, -, hindex⟩ := C.fixed_isFredholm_index hC
  obtain ⟨hmarked, himarked⟩ :=
    fredholm_index_with_parameters C.fixedOperator C.parameterOperator hfixed
  have hfred := (ContinuousLinearMap.isFredholm_iff_of_comp_eq
    C.sourceEquiv C.targetEquiv hD).2 hmarked
  have hi := congrArg ContinuousLinearMap.index hD
  simp only [ContinuousLinearMap.index_equiv_comp,
    ContinuousLinearMap.index_comp_equiv] at hi
  refine ⟨hfred, hi.trans ?_⟩
  simpa only [hindex, Module.finrank_fin_fun] using himarked

/-- The cap-index normalization can be supplied separately, for example by linear
end gluing. This displays the dimension, boundary Maslov and end contributions. -/
theorem CappingData.index_eq_of_cap_index (C : CappingData hp m B F)
    (D : B →L[ℝ] F) (hC : C.CompactComparison) (hD : C.RealizesLinearization D)
    (ι : Type*) [Fintype ι] (chordIndex : ι → ℤ)
    (hcap : C.capOperator.index = ∑ i, chordIndex i) :
    D.index = (C.rank : ℤ) + C.boundaryLoop.maslovIndex - ∑ i, chordIndex i + m := by
  simpa only [viterboIndex, hcap] using (C.isFredholm_index D hC hD).2

/-- A comparison of the end caps with split rotating disc models computes their
contribution rather than assuming their integer index. Both comparisons remain explicit. -/
theorem CappingData.index_eq_of_split_cap_comparison (C : CappingData hp m B F)
    (D : B →L[ℝ] F) (hC : C.CompactComparison) (hD : C.RealizesLinearization D)
    {ι : Type} [Fintype ι] (k : ι → ℤ)
    (e : C.capSource ≃L[ℝ] DiscSobolev.boundarySubmodule hp id
      (DiscSobolev.splitRotatingPlanes k))
    (f : C.capTarget ≃L[ℝ] DiscSobolev.DiscLp (ι → ℂ) p)
    (herror : IsCompactOperator (f.toContinuousLinearMap.comp C.capOperator -
      (DiscSobolev.splitBoundaryDbarL hp k).comp e.toContinuousLinearMap)) :
    D.index = (C.rank : ℤ) + C.boundaryLoop.maslovIndex -
      (Fintype.card ι + ∑ i, k i) + m := by
  obtain ⟨hcap, hi⟩ := DiscSobolev.splitBoundaryDbarL_isFredholm_index hp k
  obtain ⟨-, hindex⟩ := fredholm_index_of_compact_comparison C.capOperator
    (DiscSobolev.splitBoundaryDbarL hp k) e f hcap herror
  simpa only [viterboIndex, hindex, hi] using (C.isFredholm_index D hC hD).2

end JainFirst.PolygonFredholm
