module

public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphPlaneProperties
public import JainFirst.Native.StripAnalysis.TransverseModel
import all JainFirst.Native.StripAnalysis.TransverseModel

/-!
# Literal constant end models for all the selected height chords

The same normalized chart contains both actual boundary supports. Its
centered principal matrix and its actual two trace planes give the end
model on the original weighted completion.
-/

public noncomputable section

open Manifold Set TauCeti
open JainFirst.Floer JainFirst.Native.StripAnalysis
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (P X Y) (L X) (L Y))
local notation "hσ" => sphereProductForm_isSymplectic D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- All selected graph chords furnish actual constant end models invertible
on one common interval in their literal native growing jet norm. -/
theorem exists_roundGraphHeight_uniform_normalizedEndModels :
    ∃ ε > (0 : ℝ), ∀ (X Y : Option V2.Label) (g : C X Y),
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞)
        (hx : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
        ψ (g.val chordStart) = 0 ∧
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
        (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
        ∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible := by
  obtain ⟨ε, hε, hInv⟩ := exists_roundGraphHeight_uniform_smallWeight_principal_isInvertible G φ
  refine ⟨ε, hε, fun X Y g ↦ ?_⟩
  obtain ⟨ψ, hx, Q₀, Q₁, hzero, hF, hQ₀, hQ₁⟩ :=
    exists_normalized_roundGraphHeightChordChart G φ X Y g
  obtain ⟨hCompl, hL₀, hL₁, hJ⟩ :=
    roundGraphHeight_normalizedChart_complementaryLagrangians G φ X Y g ψ hx hF hQ₀ hQ₁
  let c : StripTransverseModel Fibre :=
    { form := ((hσ).isNondegenerate.symplecticFormAt (g.val chordStart)).transport
        (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv
      complexStructure := roundGraphHeight_stationaryStructure G φ X Y g
      lowerPlane := Q₀
      upperPlane := Q₁
      compatible := hJ
      lowerLagrangian := hL₀
      upperLagrangian := hL₁
      transverse := hCompl.disjoint }
  refine ⟨ψ, hx, c, hzero, hF, hQ₀, hQ₁, ?_, ?_⟩
  · exact roundGraphHeight_normalizedChart_structure_zero G φ X Y g ψ hx hzero hF
  · intro δ hδ
    exact hInv X Y g ψ hx hF hQ₀ hQ₁ δ hδ

end JainFirst.Floer.V4
