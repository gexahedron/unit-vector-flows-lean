module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePairAcceptance
public import JainFirst.Floer.ConsecutiveBlockCoherentData
import all JainFirst.Native.SliceBlockGeometry

/-!
# One coherent graph geometry with regular ordered pairs

The actual common-weight regular pairs are installed in the same harmonic
polygon geometry. The construction works with any prescribed chord degrees;
their analytic index comparison and polygon regularity remain separate.
-/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "J₀" => potentialProductStructure D
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One selection has genuine native pair regularity and full geometric
coherence on the realized harmonic atlas, with the identical pair data. -/
theorem exists_roundGraphRelative_regularCoherentData {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ pair : Label → Label → StripData (I := Iₛ) F,
        (∀ X Y, (pair X Y).hamiltonian =
          (roundGraphHeightPairData G φ X Y).hamiltonian) ∧
        ∃ gap : ∀ X Y, HamiltonianChord (pair X Y) (L X) (L Y) → ℝ,
          (∀ X Y, PairRegularityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y)
            (sphereProductForm_isSymplectic D).isNondegenerate
            (B X) (B Y) 4 δ (chordFlow (pair X Y) 0) (gap X Y)) ∧
          ∀ degree : ∀ X Y, HamiltonianChord (pair X Y) (L X) (L Y) → ZMod 2,
            NativeInterface.V2.Coherent
              (blockFloerGeometry pair J₀ (Native.Slice.Block.productStructure_compatible D) degree)
              (affineNormalizedCenteredAtlas Label)
              (affineNormalizedCenteredCornerTransition Label) (fun _ ↦ J₀) := by
  obtain ⟨δ, hδ, hδε, collars, _, family, _, a, gap, hPair⟩ :=
    exists_roundGraphRelative_pairRegularityAcceptance G φ hε
  refine ⟨δ, hδ, hδε, fun X Y ↦ (family X Y).data a,
    fun X Y ↦ (family X Y).sameHamiltonian a, gap, hPair, ?_⟩
  intro degree
  exact blockFloerGeometry_realizedCoherent (fun X Y ↦ (family X Y).data a)
    J₀ (Native.Slice.Block.productStructure_compatible D) degree
    (fun X Y x ↦ (family X Y).endTime_round G φ a (Or.inl rfl) x)
    (fun X Y x ↦ (family X Y).endTime_round G φ a (Or.inr rfl) x)

end JainFirst.Floer.V4
