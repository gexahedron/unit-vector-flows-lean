module

public import JainFirst.Pairwise.MixedStageSelectedEnergyDegree
public import JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# Energy degree for the one already existing joint prescribed-reference selector

The existing compact-stage/outgoing-end selector is invoked exactly once.
Its same height, original equations, full outgoing nondegeneracy and finite
chord certificates and common spectral weight are all retained. The false
member is its actual ordinary compact stage, so the derived energy theorem
applies to those original native strips without a second height choice.

A chosen edge is explicit for this joint outgoing selector. The separate
parameterized energy core continues to allow an empty edge type.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- One use of the existing joint selector discharges the ordinary-stage
nondegeneracy needed for physical energy degree, while preserving all of its
same-height outgoing and prescribed-complex-structure certificates. -/
theorem exists_nativeTraceEnds_prescribedReferences_energyDegree {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (reference : Finset E × Bool → StripData σ) :
    ∃ a : D → Vec3, let P := fun i ↦ sphereHeightStripData (reference i) a
      (∀ i : Finset E × Bool, NondegeneratePair
        (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
        (P i) (hσ).isNondegenerate (B₀).embedding
        (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow (P i) 0)) ∧
      (∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i)) ∧
      (∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
          nativeTraceEndFamilyChord G hR hsmall e (P i) i → ℝ,
        ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
          EndSpectralRealization (P i) B₀ (nativeTraceEndStageBrane hR hsmall e i)
            (chordFlow (P i) 0) g (gap i g)) ∧
      (∀ i, (P i).complexStructure = (reference i).complexStructure) ∧
      (∀ i j t₀ t₁ x, chordFlow (P i) t₀ t₁ x = chordFlow (P j) t₀ t₁ x) ∧
      ∀ (s : Finset E) {input output : mixedStageChord G (P (s, false)) s}
        (u v : Strip (P (s, false)) input output),
        u.energy - v.energy = (2 * Real.pi) *
          ((∑ f : E, polygonDegrees G φ
            (mixedStagePairClassMap G s (u.polygonClass - v.polygonClass)) f : ℤ) : ℝ) := by
  obtain ⟨a, hnd, hFinite, hSpectral⟩ :=
    exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences G φ hR hsmall e reference
  let P := fun i ↦ sphereHeightStripData (reference i) a
  refine ⟨a, hnd, hFinite, hSpectral, ?_, ?_, ?_⟩
  · intro i
    exact sphereHeightStripData_complexStructure (reference i) a
  · intro i j t₀ t₁ x
    exact nativeTraceEnds_heightFlow_reference_eq (reference i) (reference j) a t₀ t₁ x
  · intro s input output u v
    have hs := hnd (s, false)
    change NondegeneratePair
      (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel s) (P (s, false)) (hσ).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam s) (chordFlow (P (s, false)) 0) at hs
    exact SelectedEnergyDegree.mixedStage_energy_sub_eq_two_pi_mul_graphDegree G φ hs u v

end JainFirst.Pairwise
