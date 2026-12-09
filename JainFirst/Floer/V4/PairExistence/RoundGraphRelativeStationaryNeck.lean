module

import all JainFirst.Floer.V4.Cards.GeneratorsFlow

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePreglueTails
public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphPlaneProperties
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice

/-! The actual normalized common chord chart supplies the central
comparison operator for exactly the weight already selected on the pair. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X => V2.decoratedLabels G X
local notation "J₀" => potentialProductStructure D
local notation "σ" => sphereProductForm D
local notation "A₀" => roundGraphHeightPairData G φ
local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The interval is independent of both the chosen relative structures and
the component strips. The neck operator retains the full scalar transition. -/
theorem exists_roundGraphRelativePair_uniform_stationaryNeck_isInvertible :
    ∃ ε > (0 : ℝ), ∀ (A : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ),
      (∀ X Y : Option V2.Label, (A X Y).hamiltonian = (A₀ X Y).hamiltonian) →
      ∀ (X Y : Option V2.Label) (g : HamiltonianChord (A X Y) (L X) (L Y))
        (ψ : Chart) (hx : g.val chordStart ∈ ψ.source),
      ψ (g.val chordStart) = 0 →
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) →
      ∀ (B : Bool → Submodule ℝ Fibre), ψ.toOpenPartialHomeomorph.IsImage (L X) (B false) →
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (A X Y) 0 1 ⁻¹' L Y) (B true) →
      ∀ δ : ℝ, |δ| < ε →
        (stripJetOperator 0 (fun side _ ↦ B side) 4
          (stripSmoothWeightSpliceSymbol (constantStripJetSymbol
            ((J₀).chartPushforward ψ.toOpenPartialHomeomorph 0)) δ)).IsInvertible := by
  obtain ⟨ε,hε,hInv⟩ := exists_roundGraphHeight_uniform_smallWeight_principal_isInvertible G φ
  refine ⟨ε,hε,fun A hH X Y g ψ hx hz hFr B h₀ h₁ δ hδ ↦ ?_⟩
  let g₀ : HamiltonianChord (A₀ X Y) (L X) (L Y) :=
    ⟨g.val,by
      obtain ⟨h₀',h₁',hs,hv⟩ := g.property
      exact ⟨h₀',h₁',hs,fun t ht ↦ by simpa only [hH X Y] using hv t ht⟩⟩
  have hE : chordFlow (A X Y) = chordFlow (A₀ X Y) := by
    funext s t w
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hI := hInv X Y g₀ ψ hx hFr h₀ (hE ▸ h₁) δ hδ
  have hB : (fun (side : Bool) (_ : ℝ) ↦ if side then B true else B false) =
      (fun (side : Bool) (_ : ℝ) ↦ B side) := by funext side s; cases side <;> rfl
  rw [hB] at hI
  apply stationary_smoothWeightSplice_isInvertible B 4 _ δ
  rw [roundGraphHeight_normalizedChart_structure_zero G φ X Y g₀ ψ hx hz hFr]
  exact hI

end JainFirst.Floer.V4
