module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactSpectral
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! The selected noncompact moving cylinder, and a compact final-frame
zero-Hamiltonian pair, have constant actual physical end chords. Use the
retained identity-flow spectral certificate in its own norm and keep the
arbitrary original weighted-frame trivialization as a separate gauge. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Unconditional.ContinuationWeight
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1

/-- The actual spectral structure in the one constant physical tangent
coordinate of the zero-Hamiltonian end. -/
def zeroHEndNormalizedACS (P : StripData form) (x : M) (e : E ≃L[ℝ] TangentSpace I x)
    (t : ℝ) : AlmostComplexStructure E :=
  (stripDataPointStructure P x t).transport e.symm.toLinearEquiv

omit [FiniteDimensional ℝ E] in
theorem zeroHEndNormalizedACS_compatible
    (P : StripData form) (hω : form.IsSymplectic) (x : M)
    (e : E ≃L[ℝ] TangentSpace I x) (t : ℝ) :
    ((hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv).Compatible
      (zeroHEndNormalizedACS P x e t) := by
  let σ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt x
  let J := stripDataPointStructure P x t
  have hC : σ.Compatible J := by
    refine (σ.compatible_iff J).mpr ⟨(σ.invariant_iff J).mpr ?_, ?_⟩
    · intro v w
      rw [show σ (J v) (J w) = (form.eval₂ x (J v) (J w) : ℝ) from
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x (J v) (J w),
        show σ v w = (form.eval₂ x v w : ℝ) from
          SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x v w]
      exact P.invariant t x v w
    · intro v hv
      rw [show σ v (J v) = (form.eval₂ x v (J v) : ℝ) from
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω.isNondegenerate x v (J v)]
      exact P.tame t x v hv
  exact hC.transport (show E ≃ₗ[ℝ] E from e.symm.toLinearEquiv)

theorem zeroHEndNormalizedACS_continuous
    (P : StripData form) (x : M) (e : E ≃L[ℝ] TangentSpace I x) :
    Continuous (fun t ↦ ((zeroHEndNormalizedACS P x e t).toLinearMap.toContinuousLinearMap)) := by
  apply continuous_clm_apply.mpr
  intro v
  have h := (continuous_clm_apply.mp (AlmostComplexStructure.continuous_iff.mp
    (continuous_stripData_pointStructure P x))) (e v)
  exact e.symm.continuous.comp h

theorem zeroHEndNormalizedACS_shiftTransverse
    (P : StripData form) (lower upper : BraneData I M) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) {gap : ℝ}
    (hSpec : EndSpectralRealization P lower upper (fun _ x ↦ x) g gap)
    (e : E ≃L[ℝ] TangentSpace I (g.val chordStart)) (Q₀ Q₁ : Submodule ℝ E)
    (hQ₀ : ∀ v ∈ Q₀, lower.TangentAt (g.val chordStart) (e v))
    (hQ₁ : ∀ v ∈ Q₁, upper.TangentAt (g.val chordStart) (e v))
    {a : ℝ} (ha : |a| < gap) :
    StripGluing.TransverseChordPlanes (shiftGenerator
      (zeroHEndNormalizedACS P (g.val chordStart) e) a) Q₀ Q₁ := by
  let x := g.val chordStart
  let J := zeroHEndNormalizedACS P x e
  let F (t : ℝ) : E ≃L[ℝ] TangentSpace I (g.val (chordParameter t)) := e
  have hF (t : ℝ) (_ : t ∈ Width) (v : E) :
      F t v = (tangentSpaceCast I x (g.val (chordParameter t))) (mfderiv I I id x (e v)) := by
    rw [mfderiv_id]
    rfl
  have hFJ (t : ℝ) (ht : t ∈ Width) (v : E) :
      F t (J t v) = P.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (F t v) := by
    have H := hSpec.1 t ht
    have h := congrArg (fun y : M ↦ P.complexStructure.tangentEndomorphism (t,y) (show E from e v)) H.symm
    change e (e.symm (P.complexStructure.tangentEndomorphism (t,x) (e v))) = _
    rw [e.apply_symm_apply]
    exact h
  have hAlt (b : BraneData I M) (t : ℝ) (ht : t ∈ Width) (v : E) :
      b.TangentAt x (e v) → b.TangentAt (g.val (chordParameter t)) (F t v) := by
    exact (congrArg (fun y : M ↦ b.TangentAt y (show E from e v)) (hSpec.1 t ht).symm).mp
  obtain ⟨Jref,U,R₀,R₁,hU,hU₀,hU₁,hGap⟩ :=
    exists_constSpectralComparison_of_hamiltonianFrame lower upper g hSpec e F hF J hFJ Q₀ Q₁
      (fun v hv ↦ hAlt lower 0 ⟨le_rfl,zero_le_one⟩ v (hQ₀ v hv))
      (fun v hv ↦ hAlt upper 1 ⟨zero_le_one,le_rfl⟩ v (hQ₁ v hv))
  exact transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv J a
    ((zeroHEndNormalizedACS_continuous P x e).const_smul (-a)) Jref U hU hU₀ hU₁ hGap ha

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
