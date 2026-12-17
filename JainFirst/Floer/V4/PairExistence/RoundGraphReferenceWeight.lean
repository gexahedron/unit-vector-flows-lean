module

public import JainFirst.Floer.V4.PairExistence.RoundGraphReferenceAsymptotics
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightDecayAcceptance
import all JainFirst.Floer.V4.PairExistence.RoundGraphReferenceAsymptotics
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightDecayAcceptance
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! The analytic strip weight is fixed before the relative pair parameter. -/

public noncomputable section

open Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)

private theorem roundGraphRelative_endSpectral_of_reference
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label) (g : C pair X Y) (gap : ℝ)
    (hgap : NativeInterface.V2.EndSpectralRealization (R X Y) (B X) (B Y)
      (chordFlow (R X Y) 0) (referenceChord G φ pair hH X Y g) gap) :
    NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
      (chordFlow (pair X Y) 0) g gap := by
  rw [reference_flow G φ pair hH X Y]
  obtain ⟨hpath, frame, J, F₀, F₁, hframe, hJ, h₀, h₁, hs⟩ := hgap
  obtain ⟨U, _, hg, hround⟩ := hRound X Y g
  refine ⟨hpath, frame, J, F₀, F₁, hframe, ?_, h₀, h₁, hs⟩
  intro t ht w
  rw [hround (t, g.val (chordParameter t)) (hg t ht),
    ← roundGraphHeightPairData_complexStructure G φ X Y t (g.val (chordParameter t))]
  exact hJ t ht w

/-- One positive weight below any prescribed inverse-theorem threshold
works for every smooth relative compatible family having the exact height
Hamiltonians and round chord neighbourhoods. The finite spectral choices
are transported from the fixed reference chords. -/
theorem exists_roundGraphReferencePair_uniformDecayWeight {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
        (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
        RoundGraphChordGraphNeighborhoods G pair →
        ∃ gap : ∀ X Y : Option V2.Label, C pair X Y → ℝ,
          (∀ X Y (g : C pair X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
            NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
              (chordFlow (pair X Y) 0) g (gap X Y g)) ∧
          ∀ X Y (input output : C pair X Y),
            NativeInterface.V2.ChordDecayAcceptance (pair X Y) input output δ
              (min (gap X Y input) (gap X Y output)) := by
  classical
  obtain ⟨γ, hγ, hdecay⟩ := exists_roundGraphReferencePair_uniformChordAsymptotics G φ
  choose q hq using exists_roundGraphHeight_endSpectral G φ
  let gap₀ (X Y : Option V2.Label) (g : C R X Y) := min (q X Y g) γ
  have hspectral (X Y : Option V2.Label) (g : C R X Y) :
      0 < gap₀ X Y g ∧ NativeInterface.V2.EndSpectralRealization (R X Y) (B X) (B Y)
          (chordFlow (R X Y) 0) g (gap₀ X Y g) := by
    obtain ⟨hpath, frame, J, F₀, F₁, hframe, hJ, h₀, h₁, hs⟩ := hq X Y g
    have hb : 0 < gap₀ X Y g := lt_min hs.1 hγ
    refine ⟨hb, hpath, frame, J, F₀, F₁, hframe, hJ, h₀, h₁, hb, ?_⟩
    intro a ha hL₀ hL₁
    refine (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc
      (fun t _ ↦ sq_nonneg ‖a t‖))).trans (hs.2 a ha hL₀ hL₁)
    exact pow_le_pow_left₀ hb.le (min_le_left _ _) 2
  let : ∀ X Y : Option V2.Label, Fintype (C R X Y) := roundGraphHeightPairGenerators G φ
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, C R X Y
  let : Fintype Q := inferInstance
  let rates (a : Q) := gap₀ a.1 a.2.1 a.2.2
  obtain ⟨δ, hδ, hδε, hlt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ (X Y : Option V2.Label) (g : C R X Y), δ < gap₀ X Y g := by
    by_cases h : (Finset.univ : Finset Q).Nonempty
    · let a := Finset.univ.inf' h rates
      have ha : 0 < a := (Finset.lt_inf'_iff h).2 fun z _ ↦ (hspectral z.1 z.2.1 z.2.2).1
      have hm := lt_min hε ha
      refine ⟨min ε a / 2, half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _), ?_⟩
      intro X Y g
      exact (half_lt_self hm).trans_le ((min_le_right _ _).trans
        (Finset.inf'_le rates (Finset.mem_univ (⟨X, Y, g⟩ : Q))))
    · refine ⟨ε / 2, half_pos hε, half_lt_self hε, fun X Y g ↦ ?_⟩
      exact (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim
  refine ⟨δ, hδ, hδε, fun pair hH hRound ↦ ?_⟩
  let gap (X Y : Option V2.Label) (g : C pair X Y) :=
    gap₀ X Y (referenceChord G φ pair hH X Y g)
  have hbound (X Y : Option V2.Label) (g : C pair X Y) : δ < gap X Y g :=
    hlt X Y (referenceChord G φ pair hH X Y g)
  refine ⟨gap, fun X Y g ↦ ⟨⟨hδ, hbound X Y g⟩, ?_⟩, ?_⟩
  · exact roundGraphRelative_endSpectral_of_reference G φ pair hH hRound X Y g (gap X Y g)
      (hspectral X Y (referenceChord G φ pair hH X Y g)).2
  · intro X Y i o
    refine ⟨⟨hδ, lt_min (hbound X Y i) (hbound X Y o)⟩, fun rate hlo hhi u ↦ ?_⟩
    apply hdecay pair hH hRound X Y i o u rate (hδ.trans hlo)
    exact hhi.trans_le ((min_le_left _ _).trans (min_le_right (q X Y
      (referenceChord G φ pair hH X Y i)) γ))

end JainFirst.Floer.V4
