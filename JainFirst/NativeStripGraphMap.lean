module

public import JainFirst.NativeStripGraphWithin

/-!
# The compact strip graph on the interior source

The ordinary differential and area are the whole-space cases of the
closed-source identities. This keeps the same actual time-dependent family
in both interior and boundary fillings.
-/

public noncomputable section

open Complex Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {u : ℂ → M} {z : ℂ}

/-- A finite graph with extended time equal to strip time solves the compact
product equation exactly when its actual vertical map solves the native one. -/
theorem nativeStripGraph_equation_iff [FiniteDimensional ℝ E]
    (D : StripData form) (τ : C^∞⟮Iℂ, S²; 𝓘(ℝ), ℝ⟯)
    (hτ : τ (z : S²) = z.im) (hu : MDifferentiableAt Iℂ I u z) :
    mfderiv Iℂ ((Iℂ).prod I) (fun q : ℂ ↦ ((q : S²), u q)) z Complex.I =
      nativeStripTimeGraphStructure D τ ((z : S²), u z)
        (mfderiv Iℂ ((Iℂ).prod I) (fun q : ℂ ↦ ((q : S²), u q)) z (1 : ℂ)) ↔
      mfderiv Iℂ I u z Complex.I =
        D.complexStructure.freezeSmooth z.im (u z) (mfderiv Iℂ I u z (1 : ℂ)) := by
  simpa only [mfderivWithin_univ] using
    nativeStripGraphWithin_equation_iff D τ hτ uniqueDiffWithinAt_univ hu.mdifferentiableWithinAt

/-- The graph's area splits into the horizontal area and the original area. -/
theorem nativeStripGraph_areaDensity (hu : MDifferentiableAt Iℂ I u z) :
    boundaryAreaDensity (OnePoint.fubiniStudyForm.prod form)
        (fun q : ℂ ↦ ((q : S²), u q)) univ z =
      boundaryAreaDensity OnePoint.fubiniStudyForm ((↑) : ℂ → S²) univ z +
        boundaryAreaDensity form u univ z :=
  nativeStripGraphWithin_areaDensity uniqueDiffWithinAt_univ hu.mdifferentiableWithinAt

end JainFirst.Floer
