module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# One admissible end weight for the selected actual graph chords

All end gaps are realized on the native operators of the same selected pairs.
The finite chord bases give a single positive weight for every ordered pair.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "B" => NativeInterface.V2.graphBranes G φ
local notation "C" => (fun X Y : Option V2.Label ↦
  HamiltonianChord (roundGraphPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))

/-- Every selected actual decorated chord has the literal native end spectral realization. -/
theorem roundGraphPairData_endSpectral (X Y : Option V2.Label) (g : (C) X Y) :
    ∃ gap, NativeInterface.V2.EndSpectralRealization (roundGraphPairData G φ X Y)
      (B (V2.decoration X)) (B (V2.decoration Y)) (chordFlow (roundGraphPairData G φ X Y) 0)
      g gap :=
  exists_endSpectralRealization_chordFlow (roundGraphPairData G φ X Y)
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (B (V2.decoration X)) (B (V2.decoration Y))
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration X))
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration Y))
    (roundGraphPairData_nativeNondegenerate G φ X Y) g

/-- A single positive weight works simultaneously on the actual finite chord bases
of every selected decorated pair. -/
theorem exists_roundGraphPairData_uniform_endWeights :
    ∃ δ : ℝ, 0 < δ ∧ ∃ gap : ∀ X Y, (C) X Y → ℝ,
      ∀ X Y (g : (C) X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
        NativeInterface.V2.EndSpectralRealization (roundGraphPairData G φ X Y)
          (B (V2.decoration X)) (B (V2.decoration Y)) (chordFlow (roundGraphPairData G φ X Y) 0)
          g (gap X Y g) := by
  classical
  choose gap hreal using roundGraphPairData_endSpectral G φ
  have hpos X Y (g : (C) X Y) : 0 < gap X Y g := by
    obtain ⟨-, _, _, _, _, -, -, -, -, h⟩ := hreal X Y g
    exact h.1
  let : ∀ X Y, Fintype ((C) X Y) := roundGraphPairGenerators G φ
  let Chords := Σ X : Option V2.Label, Σ Y : Option V2.Label, (C) X Y
  let : Fintype Chords := inferInstance
  let gaps (a : Chords) := gap a.1 a.2.1 a.2.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gaps
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun a _ ↦ hpos a.1 a.2.1 a.2.2
    refine ⟨m / 2, half_pos hm, gap, fun X Y g ↦ ⟨⟨half_pos hm, ?_⟩, hreal X Y g⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le gaps (Finset.mem_univ (⟨X, Y, g⟩ : Chords)))
  · refine ⟨1, by norm_num, gap, fun X Y g ↦ ?_⟩
    exact (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Floer.V4
