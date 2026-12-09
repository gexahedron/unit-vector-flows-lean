module

public import JainFirst.Floer.V4.PairExistence.RoundGraphEndWeights
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.NativeInterface.Ends

/-!
# Stationary decay with the common weight on the actual graph chord bases

The two actual gaps give the exact minimum stipulated in the native pair
condition. The same weight and gap assignments also realize all end
operators of the chosen ordered pairs.
-/

public noncomputable section

open TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "B" => NativeInterface.V2.graphBranes G φ
local notation "C" => (fun X Y : Option V2.Label ↦
  HamiltonianChord (roundGraphPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))

/-- One positive weight and the end realizations on the actual finite chord bases
satisfy the stationary part of the native decay quantifier for every ordered pair. -/
theorem exists_roundGraphPairData_uniform_stationary_decay :
    ∃ δ : ℝ, 0 < δ ∧ ∃ gap : ∀ X Y, (C) X Y → ℝ,
      (∀ X Y (g : (C) X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
          NativeInterface.V2.EndSpectralRealization (roundGraphPairData G φ X Y)
            (B (V2.decoration X)) (B (V2.decoration Y))
            (chordFlow (roundGraphPairData G φ X Y) 0) g (gap X Y g)) ∧
      ∀ X Y (input output : (C) X Y),
        NativeInterface.AdmissibleWeight δ (min (gap X Y input) (gap X Y output)) ∧
        ∀ rate, δ < rate → rate < min (gap X Y input) (gap X Y output) →
          ∀ u : Strip (roundGraphPairData G φ X Y) input output, ¬ u.Nonstationary →
            NativeInterface.ExponentialChordAsymptotics (roundGraphPairData G φ X Y) u rate := by
  obtain ⟨δ, hδ, gap, hgap⟩ := exists_roundGraphPairData_uniform_endWeights G φ
  refine ⟨δ, hδ, gap, hgap, fun X Y input output ↦ ⟨⟨hδ, ?_⟩, ?_⟩⟩
  · exact lt_min (hgap X Y input).1.2 (hgap X Y output).1.2
  · intro rate _ _ u hu
    exact u.exponentialChordAsymptotics_of_not_nonstationary hu rate

end JainFirst.Floer.V4
