module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHNormalized
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenPrincipalGauge
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! Read the normalized ACS in the identical constant physical tangent
coordinates used by the frozen moving taper to cancel its potential. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData Unconditional.ContinuationWeight
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => ℝ × ℝ

theorem zeroHFrozenReadout_principal_intertwine
    (P : StripData form) (D : ContinuationData form) (x₀ : M) (s₀ : ℝ) (a : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (e : E ≃L[ℝ] TangentSpace I x₀)
    (q : X × E → A) (clock : X → Point) (χ : ℝ → X) (G : ℝ → E ≃L[ℝ] E)
    (hCentre : ∀ t ∈ Width, q (χ t,(0 : E)) = i x₀) (hClock : ∀ t ∈ Width, clock (χ t) = (s₀,t))
    (hIn : ∀ t ∈ Width, Injective (vertical q (χ t,(0 : E))))
    (hGauge : ∀ t ∈ Width, ∀ v, vertical q (χ t,(0 : E)) (G t v) = mfderiv I 𝓘(ℝ,A) i x₀ (e v))
    (hExact : ∀ t y, D.complexStructure.tangentEndomorphism ((s₀,t),y) =
      P.complexStructure.tangentEndomorphism (t,y)) :
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let N := zeroHEndNormalizedACS P x₀ e
    ∀ t ∈ Width, ∀ v, principal q clock J (a,frozenFeatureJet χ t,(0 : E)) (G t v) = G t (N t v) := by
  let J := continuationSpatialAmbientStructure i normalize D.complexStructure
  let N := zeroHEndNormalizedACS P x₀ e
  let B : E →L[ℝ] A := (mfderiv I 𝓘(ℝ,A) i x₀).comp e.toContinuousLinearMap
  dsimp only
  intro t ht
  have hB (v : E) : J (clock (χ t), q (χ t,(0 : E))) (B v) = B (N t v) := by
    rw [hCentre t ht,hClock t ht]
    change continuationSpatialAmbientStructure i normalize D.complexStructure ((s₀,t),i x₀)
      (mfderiv I 𝓘(ℝ,A) i x₀ (e v)) =
        mfderiv I 𝓘(ℝ,A) i x₀ (e (e.symm (P.complexStructure.tangentEndomorphism (t,x₀) (e v))))
    rw [continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure
      hU i.contMDiff hN hiU hleft,hExact,e.apply_symm_apply]
  exact frozenReadout_principal_intertwine q clock J a χ t (G t).toContinuousLinearMap
    (N t).toLinearMap.toContinuousLinearMap B (hIn t ht) (hGauge t ht) hB

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
