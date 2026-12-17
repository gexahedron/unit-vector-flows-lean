module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightDecayAcceptance
public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphPlaneProperties
public import JainFirst.Floer.V4.PairExistence.StationaryDecayWeight
import all JainFirst.NativeInterface.Sobolev

/-!
# A common native graph weight for decay and stationary inversion

The selected finite chord family can use one smaller positive weight for the
actual spectral and decay acceptance and for stationary principal inversion.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (P X Y) (L X) (L Y))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One positive weight simultaneously gives the actual end acceptance and
stationary constant-principal invertibility on the selected graph family. -/
theorem exists_roundGraphHeight_commonWeight_decay_principalInverse :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ X Y : Option V2.Label, C X Y → ℝ,
      (∀ X Y (g : C X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
        EndSpectralRealization (P X Y) (B X) (B Y) (chordFlow (P X Y) 0) g (gap X Y g)) ∧
      (∀ X Y (input output : C X Y),
        ChordDecayAcceptance (P X Y) input output δ (min (gap X Y input) (gap X Y output))) ∧
      ∀ (X Y : Option V2.Label) (g : C X Y)
        (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
        (hx : g.val chordStart ∈ ψ.source),
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) →
        ∀ {Q₀ Q₁ : Submodule ℝ Eₛ},
          ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀ →
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁ →
          (Native.Slice.Block.stripConstantPrincipal
            (roundGraphHeight_stationaryStructure G φ X Y g).toLinearMap.toContinuousLinearMap
            δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  obtain ⟨δ₀, hδ₀, gap, hend, hdecay⟩ := exists_roundGraphHeightPairData_chordDecayAcceptance G φ
  obtain ⟨ε, hε, hinv⟩ := exists_roundGraphHeight_uniform_smallWeight_principal_isInvertible G φ
  let δ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hd : δ ≤ δ₀ := min_le_left _ _
  have hdε : |δ| < ε := by rw [abs_of_pos hδ]; exact (min_le_right δ₀ (ε / 2)).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ, gap, ?_, ?_, ?_⟩
  · intro X Y g
    exact ⟨⟨hδ, hd.trans_lt (hend X Y g).1.2⟩, (hend X Y g).2⟩
  · intro X Y input output
    exact (hdecay X Y input output).of_weight_le hδ hd
  · intro X Y g ψ hx hf Q₀ Q₁ hQ₀ hQ₁
    exact hinv X Y g ψ hx hf hQ₀ hQ₁ δ hdε

end JainFirst.Floer.V4
