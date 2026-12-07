module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactSpectral
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFlowFrame
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum

/-! Identify the principal intertwining on the retained physical
limiting feature. The same variational gauge used to cancel the
potential reads the actual Hamiltonian-normalized spectral ACS. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

variable {V A X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => (ℝ × ℝ)

theorem frozenReadout_principal_intertwine
    (q : X × V → A) (clock : X → Point) (J : Point × A → A →L[ℝ] A)
    (a : HilbertParameters) (χ : ℝ → X) (t : ℝ)
    (G : V →L[ℝ] V) (Jnorm : V →L[ℝ] V) (B : V →L[ℝ] A)
    (hIn : Injective (vertical q (χ t,(0 : V))))
    (hB : ∀ v, vertical q (χ t,(0 : V)) (G v) = B v)
    (hJ : ∀ v, J (clock (χ t),q (χ t, (0 : V))) (B v) = B (Jnorm v)) :
    ∀ v, principal q clock J (a,frozenFeatureJet χ t,(0 : V)) (G v) = G (Jnorm v) := by
  let F := vertical q (χ t,(0 : V))
  intro v
  change cobordismFixedBoundary_smoothLeftInverse F (J (clock (χ t),q (χ t,(0 : V))) (F (G v))) = _
  rw [hB v,hJ v,← hB (Jnorm v)]
  exact cobordismFixedBoundary_smoothLeftInverse_left F hIn _

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1

/-- At the true compact chord the original end ACS and the same ambient
variational columns agree under the actual pulled spectral structure. -/
theorem compactFrozenReadout_principal_intertwine
    (P : StripData form) (hω : form.IsNondegenerate) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) (a : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (D : ContinuationData form) (s₀ : ℝ)
    (hExact : ∀ t y, D.complexStructure.tangentEndomorphism ((s₀,t),y) =
      P.complexStructure.tangentEndomorphism (t,y))
    (q : X × E → A) (clock : X → Point) (χ : ℝ → X)
    (G : ℝ → E ≃L[ℝ] E)
    (hCentre : ∀ t ∈ Width, q (χ t,(0 : E)) = i (g.val (chordParameter t)))
    (hClock : ∀ t ∈ Width, clock (χ t) = (s₀,t))
    (hIn : ∀ t ∈ Width, Injective (vertical q (χ t, (0 : E))))
    (hGauge : ∀ t ∈ Width, ∀ v, vertical q (χ t,(0 : E)) (G t v) =
      chartFibreFDeriv (compactHamiltonianChordDisplacement P i
        (compactChordDisplacementInitial ψ (g.val chordStart))) t 0 v) :
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let Jnorm := compactEndNormalizedACS P hω (g.val chordStart) (partialChartFrame ψ (g.val chordStart) hx).symm
    ∀ t ∈ Width, ∀ v : E,
      principal q clock J (a,frozenFeatureJet χ t,(0 : E)) (G t v) = G t (Jnorm t v) := by
  let J := continuationSpatialAmbientStructure i normalize D.complexStructure
  let x := g.val chordStart
  let e := (partialChartFrame ψ x hx).symm
  let Jnorm := compactEndNormalizedACS P hω x e
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ x)
  obtain ⟨_,hB⟩ := compactHamiltonianChordDisplacement_actualChord P hω g i i.contMDiff ψ hx
  dsimp only
  intro t ht
  let y := g.val (chordParameter t)
  let Ftransport (t : ℝ) := chordFlowTangentTransport P hω x t
  let B := chartFibreFDeriv Y t 0
  let di := mfderiv I 𝓘(ℝ, A) i y
  have he (v : E) : B v = di (Ftransport t (e v)) := (hB t ht).1 v
  have hφ : chordFlow P 0 t x = y := by
    have H := chord_eq_flow P hω g (chordParameter t)
    have ht' : (chordParameter t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    simpa only [ht'] using H
  have hEq (v : E) : Ftransport t (e (Jnorm t v)) = P.complexStructure.tangentEndomorphism (t,y) (Ftransport t (e v)) := by
    let Jp (y : M) (w : E) : E := P.complexStructure.tangentEndomorphism (t,y) w
    have h := congrArg (fun y : M ↦ Jp y (show E from Ftransport t (e v))) hφ
    change (Ftransport t (e (e.symm ((Ftransport t).symm (Jp (chordFlow P 0 t x) (Ftransport t (e v)))))) : E) =
      Jp y (Ftransport t (e v))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact h
  have hJB (v : E) : J (clock (χ t), q (χ t,(0 : E))) (B v) = B (Jnorm t v) := by
    rw [hCentre t ht,hClock t ht,he v,he (Jnorm t v)]
    change continuationSpatialAmbientStructure i normalize D.complexStructure
      ((s₀,t), i y) (di (Ftransport t (e v))) = di (Ftransport t (e (Jnorm t v)))
    rw [continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure
      hU i.contMDiff hN hiU hleft, hExact, hEq]
  exact frozenReadout_principal_intertwine q clock J a χ t (G t).toContinuousLinearMap
    (Jnorm t).toLinearMap.toContinuousLinearMap B (hIn t ht) (hGauge t ht) hJB

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
