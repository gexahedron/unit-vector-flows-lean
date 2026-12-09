module
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSpectralReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmShiftFrame

/-! The original coercive gap gives the signed ODE test in the actual
stationary continuation normalization. The numerical gap stays in its
original spectral norm; the new model comparison is constant. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface NativeInterface.V2 StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

local notation "Width" => Icc (0 : ℝ) 1
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- At the original stationary physical chord, a normalization whose
physical image is the already selected constant end frame yields all
signed tests in the *same* original admissible interval. -/
theorem transverse_actualStationaryEnd_of_retainedGap
    (lower upper : BraneData I M) (g : Chord A L₀ L₁) {gap : ℝ}
    (hSpec : EndSpectralRealization A lower upper (fun _ x ↦ x) g gap)
    (e : E ≃L[ℝ] TangentSpace I (g.val chordStart))
    (F : ∀ t : ℝ, E ≃L[ℝ] TangentSpace I (g.val (chordParameter t)))
    (hF : ∀ t ∈ Width, ∀ v : E, F t v =
      tangentSpaceCast I (g.val chordStart) (g.val (chordParameter t)) (e v))
    (J : ℝ → AlmostComplexStructure E)
    (hJ : ∀ t ∈ Width, ∀ v, F t (J t v) =
      A.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (F t v))
    (hSmooth : ∀ a, Continuous (shiftGenerator J a))
    (P₀ P₁ : Submodule ℝ E)
    (hP₀ : ∀ v ∈ P₀, lower.TangentAt (g.val (chordParameter 0)) (F 0 v))
    (hP₁ : ∀ v ∈ P₁, upper.TangentAt (g.val (chordParameter 1)) (F 1 v)) :
    ∀ a, |a| < gap → TransverseChordPlanes (shiftGenerator J a) P₀ P₁ := by
  have hFlowFrame (t : ℝ) (ht : t ∈ Width) (v : E) : F t v =
      tangentSpaceCast I (g.val chordStart) (g.val (chordParameter t))
        (mfderiv I I (id : M → M) (g.val chordStart) (e v)) := by
    rw [mfderiv_id]
    exact hF t ht v
  obtain ⟨Jref,U,Q₀,Q₁,hU,h₀,h₁,hGap⟩ :=
    exists_constSpectralComparison_of_hamiltonianFrame lower upper g hSpec
      e F hFlowFrame J hJ P₀ P₁ hP₀ hP₁
  intro a ha
  exact transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv J a
    (hSmooth a) Jref U hU h₀ h₁ hGap ha

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.transverse_actualStationaryEnd_of_retainedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transverse_actualStationaryEnd_of_retainedGap

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
