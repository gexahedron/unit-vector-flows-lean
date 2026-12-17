module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeGenericQuotientCharts
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeStationaryRegularity
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Actual native regularity acceptance for the graph pair family

One selected family and one common growing weight satisfy every pair
regularity clause, including genuine stationary full-state sections and
covering nonstationary translation-quotient charts. Chord index parity
is a separate obligation.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Λ" => HilbertParameters

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected relative-height family has full native pair regularity
on the literal weighted completions, at an arbitrarily small common
positive weight. It retains the actual collars and common parameter. -/
theorem exists_roundGraphRelative_pairRegularityAcceptance {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ collars : Label → Label → Set Mₛ,
        (∀ X Y (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)),
          g.val chordStart ∈ interior (collars X Y)) ∧
        ∃ family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y),
          (∀ a : Λ, RoundGraphChordGraphNeighborhoods G (fun X Y ↦ (family X Y).data a)) ∧
          ∃ a : Λ, let pair := fun X Y ↦ (family X Y).data a
            ∃ gap : ∀ X Y : Label, HamiltonianChord (pair X Y) (L X) (L Y) → ℝ,
              ∀ X Y : Label, PairRegularityAcceptance (pair X Y)
                (L₀ := L X) (L₁ := L Y)
                (sphereProductForm_isSymplectic D).isNondegenerate
                (B X) (B Y) 4 δ (chordFlow (pair X Y) 0) (gap X Y) := by
  obtain ⟨εS, hεS, hStationary⟩ :=
    exists_roundGraphRelativePair_uniform_stationaryRegularity G φ
  obtain ⟨δ, hδ, hSmall, collars, hInterior, family, hFamily, a, hRound,
      ⟨gap, hGap, hDecay⟩, hCharts⟩ :=
    exists_roundGraphRelative_genericStripCharts G φ (lt_min hε hεS)
  refine ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), collars, hInterior, family,
    hFamily, a, gap, ?_⟩
  intro X Y
  let pair (X Y : Label) := (family X Y).data a
  have hH (X Y : Label) : (pair X Y).hamiltonian =
      (roundGraphHeightPairData G φ X Y).hamiltonian := (family X Y).sameHamiltonian a
  refine ⟨?_, hδ, graphBranes_valid G φ (V2.decoration X),
    graphBranes_valid G φ (V2.decoration Y),
    NativeInterface.V2.graphBranes_support G φ (V2.decoration X),
    NativeInterface.V2.graphBranes_support G φ (V2.decoration Y),
    roundGraphRelativePair_nativeNondegeneracy G φ pair hH X Y,
    hGap X Y, hDecay X Y, hCharts X Y, ?_⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · intro input output u hu
    exact hStationary pair hH hRound X Y input output u hu δ hδ
      (hSmall.trans_le (min_le_right _ _))

end JainFirst.Floer.V4
