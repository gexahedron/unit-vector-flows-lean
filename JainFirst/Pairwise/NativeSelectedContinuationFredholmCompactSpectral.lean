module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSpectralReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmShiftFrame
public import JainFirst.Floer.StripCore
public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
public import JainFirst.GluingSpliceSpectral
public import TauCeti.Geometry.Symplectic.SymplecticTransport

/-! Compact endpoint spectral transfer: the actual Hamiltonian-time
frame transports the original symplectic form, and its normal operator
has no shifted null vector at the retained gap. We evaluate the number
measuring the gap in the original spectral realization, not in the
physical or newly chosen coordinate norm. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 NativeInterface NativeInterface.V2 StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1

def compactEndNormalizedACS
    (P : StripData form) (hω : form.IsNondegenerate) (x : M)
    (e : E ≃L[ℝ] TangentSpace I x) (t : ℝ) : AlmostComplexStructure E :=
  (chordFlowPulledStructure P hω x t).transport e.symm.toLinearEquiv

theorem compactEndNormalizedACS_compatible
    (P : StripData form) (hω : form.IsSymplectic) (x : M)
    (e : E ≃L[ℝ] TangentSpace I x) (t : ℝ) :
    ((hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv).Compatible
      (compactEndNormalizedACS P hω.isNondegenerate x e t) := by
  let σ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt x
  let J : AlmostComplexStructure E := chordFlowPulledStructure P hω.isNondegenerate x t
  have h := chordFlowPulledStructure_compatible P hω x t
  have hC : σ.Compatible J := by
    refine (σ.compatible_iff J).mpr ⟨(σ.invariant_iff J).mpr ?_, ?_⟩
    · intro v w
      rw [show σ (J v) (J w) = (form.eval₂ x (J v) (J w) : ℝ) from
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x (J v) (J w),
        show σ v w = (form.eval₂ x v w : ℝ) from
          SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x v w]
      exact h.2 v w
    · intro v hv
      rw [show σ v (J v) = (form.eval₂ x v (J v) : ℝ) from
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x v (J v)]
      exact h.1 v hv
  exact hC.transport (show E ≃ₗ[ℝ] E from e.symm.toLinearEquiv)

omit [I.Boundaryless] in
theorem compactEndNormalizedACS_continuous
    (P : StripData form) (hω : form.IsNondegenerate) (x : M)
    (e : E ≃L[ℝ] TangentSpace I x) :
    Continuous (fun t ↦ ((compactEndNormalizedACS P hω x e t).toLinearMap.toContinuousLinearMap)) := by
  apply continuous_clm_apply.mpr
  intro v
  have h := (continuous_clm_apply.mp (AlmostComplexStructure.continuous_iff.mp
    (continuous_chordFlowPulledStructure P hω x))) (e v)
  exact e.symm.continuous.comp h

omit [I.Boundaryless] in
/-- Two full physical chord frames, one produced by the actual normalized
variational columns and one by the retained spectral witness, describe
the same operator and count the gap in the witness's own norm. -/
theorem compactEndNormalizedACS_shiftTransverse
    (P : StripData form) (hω : form.IsSymplectic)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    (lower upper : BraneData I M) {gap : ℝ}
    (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    (e : E ≃L[ℝ] TangentSpace I (g.val chordStart))
    (Q₀ Q₁ : Submodule ℝ E)
    (hQ₀ : ∀ v ∈ Q₀, lower.TangentAt (g.val (chordParameter 0))
      (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 0 (e v)))
    (hQ₁ : ∀ v ∈ Q₁, upper.TangentAt (g.val (chordParameter 1))
      (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 1 (e v)))
    {a : ℝ} (ha : |a| < gap) :
    TransverseChordPlanes (shiftGenerator
      (compactEndNormalizedACS P hω.isNondegenerate (g.val chordStart) e) a) Q₀ Q₁ := by
  let hND := hω.isNondegenerate
  let x := g.val chordStart
  let A (t : ℝ) := chordFlowTangentTransport P hND x t
  let J := compactEndNormalizedACS P hND x e
  let F (t : ℝ) : E ≃L[ℝ] TangentSpace I (g.val (chordParameter t)) :=
    e.trans ((A t).trans (tangentSpaceCast I (chordFlow P 0 t x) (g.val (chordParameter t))))
  have hF (t : ℝ) (_ : t ∈ Width) (v : E) :
      F t v = (tangentSpaceCast I (chordFlow P 0 t x) (g.val (chordParameter t)))
        (mfderiv I I (chordFlow P 0 t) x (e v)) := by
    change (tangentSpaceCast I _ _) (A t (e v)) = _
    rw [chordFlowTangentTransport_apply]
  have hFJ (t : ℝ) (ht : t ∈ Width) (v : E) :
      F t (J t v) = P.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (F t v) := by
    have hc : chordFlow P 0 t x = g.val (chordParameter t) := (hSpec.1 t ht).symm
    let Jp (y : M) (w : E) : E := P.complexStructure.tangentEndomorphism (t,y) w
    have h := congrArg (fun y : M ↦ Jp y (show E from A t (e v))) hc
    change (A t (e (e.symm ((A t).symm (Jp (chordFlow P 0 t x) (A t (e v)))))) : E) =
      Jp (g.val (chordParameter t)) (A t (e v))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact h
  obtain ⟨Jref,U,R₀,R₁,hU,hU₀,hU₁,hGap⟩ :=
    exists_constSpectralComparison_of_hamiltonianFrame lower upper g hSpec e F hF J hFJ Q₀ Q₁ hQ₀ hQ₁
  exact transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv J a
    ((compactEndNormalizedACS_continuous P hND x e).const_smul (-a)) Jref U hU hU₀ hU₁ hGap ha

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
