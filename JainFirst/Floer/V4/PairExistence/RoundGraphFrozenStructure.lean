module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! Roundness on a fixed moving closed region implies the open chord premises. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ

/-- If each reference chord center is interior to a frozen moving-frame
region, keeping the round structure on its time-transport supplies the
actual open chord graph neighbourhoods for every same-H pair. -/
theorem roundGraphChordGraphNeighborhoods_of_roundOnMovingCollars
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian)
    (U : Option V2.Label → Option V2.Label → Set Mₛ)
    (hInterior : ∀ (X Y : Option V2.Label) (g : HamiltonianChord (R X Y) (L X) (L Y)),
      g.val chordStart ∈ interior (U X Y))
    (hRound : ∀ (X Y : Option V2.Label) (q : ℝ × Mₛ),
      chordFlow (pair X Y) q.1 0 q.2 ∈ U X Y →
      (pair X Y).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2) :
    RoundGraphChordGraphNeighborhoods G pair := by
  intro X Y g
  let g₀ : HamiltonianChord (R X Y) (L X) (L Y) := by
    refine ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ ?_⟩
    rw [← hH X Y]
    exact g.property.2.2.2 t ht
  let f (q : ℝ × Mₛ) := chordFlow (pair X Y) q.1 0 q.2
  have hf : Continuous f :=
    (chordFlow_contMDiff (pair X Y) (hσ).isNondegenerate).continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨f ⁻¹' interior (U X Y), isOpen_interior.preimage hf, ?_, ?_⟩
  · intro t ht
    change chordFlow (pair X Y) t 0 (g.val (chordParameter t)) ∈ interior (U X Y)
    rw [← chord_eq_flow (pair X Y) (hσ).isNondegenerate g (chordParameter t),
      show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht),
      chordFlow_trans (pair X Y) (hσ).isNondegenerate, chordFlow_self]
    exact hInterior X Y g₀
  · intro q hq
    exact hRound X Y q (interior_subset hq)

end JainFirst.Floer.V4
