module

public import JainFirst.TiltedTorusEmbeddings
import all JainFirst.TiltedTorusEmbeddings

/-!
# Reusable facts about the original torus embedding

These wrappers expose the existing embedding facts to the second-torus adapter
without unfolding their private proofs in that adapter.
-/

@[expose] public noncomputable section

open Function Module TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus

/-- The original tilted circle-product parametrization is smooth. -/
theorem contMDiff_firstParam {E : Type} [Fintype E] (s : Dart E → ℝ) :
    ContMDiff (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) ∞ (tiltedParam s) :=
  tiltedParam_smooth s

/-- The original torus parametrization has injective actual differential. -/
theorem firstParam_derivative_injective {E : Type} [Fintype E]
    (s : Dart E → ℝ) (p : Dart E → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (tiltedParam s) p) :=
  tiltedParam_injective_derivative s p

/-- The actual torus tangent image lies in the defining-map kernel. -/
theorem firstParam_range_le_kernel {E : Type} [Fintype E]
    (s : Dart E → ℝ) (p : Dart E → Circle) :
    (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (tiltedParam s) p).range ≤
      (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) (tiltedParam s p)).ker :=
  tiltedParam_range_le_kernel s p

/-- Complementary tangent images of the correct dimensions span the actual target. -/
theorem coprod_surjective_of_injective_of_disjoint
    {A B C : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] C) (hf : Injective f) (hg : Injective g)
    (hd : finrank ℝ A + finrank ℝ B = finrank ℝ C)
    (hdis : Disjoint f.range g.range) : Surjective (f.coprod g) :=
  coprod_surjective_of_disjoint f g hf hg hd hdis

/-- Differentiating a vanishing defining map bounds the actual tangent image. -/
theorem range_le_kernel_of_zero_comp
    {A HA X B HB M C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace HA] {IA : ModelWithCorners ℝ A HA}
    [TopologicalSpace X] [ChartedSpace HA X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ B HB} [TopologicalSpace M] [ChartedSpace HB M]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : X → M) (F : M → C) (p : X) (hf : MDifferentiableAt IA IB f p)
    (hF : MDifferentiableAt IB 𝓘(ℝ, C) F (f p)) (hzero : F ∘ f = fun _ ↦ 0) :
    (mfderiv IA IB f p).range ≤ (mvfderiv IB F (f p)).ker :=
  range_le_kernel_of_comp_zero f F p hf hF hzero

end JainFirst.TorusLune
