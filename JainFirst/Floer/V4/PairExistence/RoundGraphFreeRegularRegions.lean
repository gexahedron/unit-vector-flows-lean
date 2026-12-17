module

public import JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
public import JainFirst.Floer.V4.PairExistence.RoundGraphFrozenStructure
public import JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenStructure
import all JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip

/-! One fixed family of chord collars leaves a free regular region on every strip. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "v" u:max => stripMap (chordFlowStraightenedMap
  (SmoothTwoForm.IsSymplectic.isNondegenerate hσ) u)

/-- Fixed closed chord collars preserve the exact round reference near every
actual chord, and every nonstationary strip of each allowed pair has a free
open region of regular injective points in the actual moving coordinates. -/
theorem exists_roundGraphFreeRegularRegions :
    ∃ U : Option V2.Label → Option V2.Label → Set Mₛ,
      (∀ X Y, IsClosed (U X Y)) ∧
      (∀ X Y (g : C R X Y), g.val chordStart ∈ interior (U X Y)) ∧
      ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
        (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
        (∀ (X Y : Option V2.Label) (q : ℝ × Mₛ),
          chordFlow (pair X Y) q.1 0 q.2 ∈ U X Y →
          (pair X Y).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2) →
        RoundGraphChordGraphNeighborhoods G pair ∧
          ∀ (X Y : Option V2.Label) (input output : C pair X Y)
            (u : Strip (pair X Y) input output), u.Nonstationary →
            ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧
              ∀ z ∈ W, z ∈ openStrip ∧ (v u) z ∉ U X Y ∧
                mfderiv 𝓘(ℝ, ℝ × ℝ) Iₛ (v u) z (0, 1) ≠ 0 ∧
                (𝓝 (z.2, (v u) z)).comap (fun w ↦ (w.2, (v u) w)) ≤ 𝓝 z := by
  obtain ⟨U, hc, hi, he⟩ := exists_roundGraph_frozenCornerCollars G φ
  refine ⟨U, hc, hi, fun pair hH hFrozen ↦ ?_⟩
  have hOpen := roundGraphChordGraphNeighborhoods_of_roundOnMovingCollars G φ pair hH U hi hFrozen
  refine ⟨hOpen, fun X Y input output u hu ↦ ?_⟩
  exact exists_chordFlowStraightened_freeRegularRegion (Dart E) u hu (hc X Y)
    (he pair hH hOpen X Y input output u hu)

end JainFirst.Floer.V4
