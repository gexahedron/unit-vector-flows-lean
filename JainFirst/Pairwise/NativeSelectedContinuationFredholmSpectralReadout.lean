module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips

/-! Connect the retained end spectral realization to an actual physical
Hamiltonian-transported frame. The comparison is constant across the whole
chord; the numeric bound is evaluated only in its original spectral norm. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

local notation "Width" => Icc (0 : ℝ) 1

/-- Two frames transported by one and the same true linearized Hamiltonian
flow differ by a *fixed* linear equivalence. Endpoint traces and the complete
time-varying complex structure are read simultaneously. -/
theorem exists_constSpectralComparison_of_hamiltonianFrame
    (lower upper : BraneData I M) {φ : ℝ → M → M}
    (c : Chord A L₀ L₁) {gap : ℝ}
    (hSpec : EndSpectralRealization A lower upper φ c gap)
    (e : E ≃L[ℝ] TangentSpace I (c.val chordStart))
    (F : ∀ t : ℝ, E ≃L[ℝ] TangentSpace I (c.val (chordParameter t)))
    (hF : ∀ t ∈ Width, ∀ v : E,
      F t v = (tangentSpaceCast I (φ t (c.val chordStart)) (c.val (chordParameter t)))
        (mfderiv I I (φ t) (c.val chordStart) (e v)))
    (J : ℝ → AlmostComplexStructure E)
    (hJ : ∀ t ∈ Width, ∀ v, F t (J t v) =
      A.complexStructure.tangentEndomorphism (t, c.val (chordParameter t)) (F t v))
    (P₀ P₁ : Submodule ℝ E)
    (hP₀ : ∀ v, v ∈ P₀ → lower.TangentAt (c.val (chordParameter 0)) (F 0 v))
    (hP₁ : ∀ v, v ∈ P₁ → upper.TangentAt (c.val (chordParameter 1)) (F 1 v)) :
    ∃ (Jref : ℝ → AlmostComplexStructure E) (U : E ≃L[ℝ] E) (Q₀ Q₁ : Submodule ℝ E),
      (∀ t ∈ Width, ∀ v, U (J t v) = Jref t (U v)) ∧
      MapsTo U P₀ Q₀ ∧ MapsTo U P₁ Q₁ ∧
      SpectralGapRealization (TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0)) Q₀ Q₁ gap := by
  obtain ⟨_, G, Jref, Q₀, Q₁, hG, hJref, hQ₀, hQ₁, hGap⟩ := hSpec
  have ht₀ : (0 : ℝ) ∈ Width := ⟨le_rfl, zero_le_one⟩
  have ht₁ : (1 : ℝ) ∈ Width := ⟨zero_le_one, le_rfl⟩
  let U := (F 0).trans (G 0)
  have he (t : ℝ) (ht : t ∈ Width) (v : E) : U v = G t (F t v) := by
    change G 0 (F 0 v) = _
    rw [hF 0 ht₀ v, hF t ht v, hG 0 ht₀ (e v), hG t ht (e v)]
  refine ⟨Jref, U, Q₀, Q₁, ?_, ?_, ?_, hGap⟩
  · intro t ht v
    rw [he t ht (J t v), he t ht v, hJ t ht v, hJref t ht (F t v)]
  · intro v hv
    rw [he 0 ht₀ v]
    exact (hQ₀ (F 0 v)).2 (hP₀ v hv)
  · intro v hv
    rw [he 1 ht₁ v]
    exact (hQ₁ (F 1 v)).2 (hP₁ v hv)

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_constSpectralComparison_of_hamiltonianFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_constSpectralComparison_of_hamiltonianFrame

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
