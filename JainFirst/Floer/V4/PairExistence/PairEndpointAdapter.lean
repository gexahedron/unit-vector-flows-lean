module

public import JainFirst.Floer.V4.Cards.Generators2Tangents
public import JainFirst.NativeInterface.V2.Ends
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.Generators2Tangents
import all JainFirst.NativeInterface.V2.Ends
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# From endpoint differences to the native nondegenerate pair predicate

Both representations use the same time-one Hamiltonian flow. The transported
tangent images are exactly the two ranges in the endpoint-difference criterion.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsNondegenerate)

include hform

/-- The actual chord flow satisfies the native smooth Hamiltonian flow predicate. -/
theorem hamiltonianFlow_chordFlow :
    NativeInterface.V2.HamiltonianFlow P (chordFlow P 0) := by
  have hs : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ chordFlow P 0 p.1 p.2) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨hs, chordFlow_self P 0, ?_⟩
  intro t _ x
  have h := DFunLike.congr_fun (chordFlow_hasMFDerivAt P hform 0 t x).mfderiv (1 : ℝ)
  change mfderiv 𝓘(ℝ) I (fun u ↦ chordFlow P 0 u x) t (1 : ℝ) =
    ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • chordVectorField P t (chordFlow P 0 t x) at h
  have hone : (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) = 1 := rfl
  rw [hone, one_smul] at h
  exact h

variable {E₀ E₁ H₀ H₁ A B : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₀] [TopologicalSpace H₁]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace A] [ChartedSpace H₀ A] [TopologicalSpace B] [ChartedSpace H₁ B]

/-- The zero kernel of the actual chart difference gives V2 native nondegeneracy
for the same strip on complementary embedded Lagrangians. -/
theorem nondegeneratePair_chordFlow
    (i₀ : A → M) (i₁ : B → M)
    (h₀ : hform.IsLagrangianEmbedding I₀ i₀) (h₁ : hform.IsLagrangianEmbedding I₁ i₁)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E₀ + Module.finrank ℝ E₁)
    (hnd : NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁) :
    NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform i₀ i₁ (chordFlow P 0) := by
  have htrans := (nondegenerateChordEndpoints_iff_isCompl P hform i₀ i₁
    (h₀.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₁.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₀.isImmersion.mfderiv_injective (by simp))
    (h₁.isImmersion.mfderiv_injective (by simp)) hdim).mp hnd
  refine ⟨h₀, h₁, hamiltonianFlow_chordFlow P hform, fun a b hab ↦ ?_⟩
  have hc := htrans (a, b) (show (a, b) ∈ chordEndpointPairs P i₀ i₁ from hab)
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  exact hc

end JainFirst.Floer.V4
