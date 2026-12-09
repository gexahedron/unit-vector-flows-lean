module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightAsymptotics
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# A common native asymptotic weight on the selected graph height family

Every native coercive end gap may be reduced to the proven uniform decay
interval. One positive weight then serves all selected actual chords.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "D" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (D X Y) (L X) (L Y))

private theorem exists_roundGraphHeight_endSpectral (X Y : Option V2.Label) (g : C X Y) :
    ∃ gap, NativeInterface.V2.EndSpectralRealization (D X Y) (B X) (B Y)
      (chordFlow (D X Y) 0) g gap :=
  exists_endSpectralRealization_chordFlow (D X Y)
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (B X) (B Y)
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration X))
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration Y))
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y) g

/-- A single positive weight and actual end gaps give literal native chord decay
for every strip of the selected graph height family. -/
theorem exists_roundGraphHeightPairData_chordDecayAcceptance :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ X Y : Option V2.Label, C X Y → ℝ,
      (∀ X Y (g : C X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
        NativeInterface.V2.EndSpectralRealization (D X Y) (B X) (B Y)
          (chordFlow (D X Y) 0) g (gap X Y g)) ∧
      ∀ X Y (input output : C X Y),
        NativeInterface.V2.ChordDecayAcceptance (D X Y) input output δ
          (min (gap X Y input) (gap X Y output)) := by
  classical
  obtain ⟨γ, hγ, hdec⟩ := exists_roundGraphHeightPairData_uniformChordAsymptotics G φ
  choose q hq using exists_roundGraphHeight_endSpectral G φ
  let gap (X Y : Option V2.Label) (g : C X Y) := min (q X Y g) γ
  have hreal X Y (g : C X Y) : 0 < gap X Y g ∧
      NativeInterface.V2.EndSpectralRealization (D X Y) (B X) (B Y)
        (chordFlow (D X Y) 0) g (gap X Y g) := by
    obtain ⟨h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, h₅⟩ := hq X Y g
    have hpos : 0 < gap X Y g := lt_min h₅.1 hγ
    refine ⟨hpos, h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, hpos, ?_⟩
    intro a ha hL₀ hL₁
    refine (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc
      (fun t _ ↦ sq_nonneg ‖a t‖))).trans (h₅.2 a ha hL₀ hL₁)
    exact pow_le_pow_left₀ hpos.le (min_le_left _ _) 2
  let : ∀ X Y : Option V2.Label, Fintype (C X Y) := roundGraphHeightPairGenerators G φ
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, C X Y
  let : Fintype Q := inferInstance
  let rates (w : Q) := gap w.1 w.2.1 w.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · let m := Finset.univ.inf' h rates
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun w _ ↦ (hreal w.1 w.2.1 w.2.2).1
    have hb X Y (g : C X Y) : m / 2 < gap X Y g :=
      (half_lt_self hm).trans_le (Finset.inf'_le rates (Finset.mem_univ (⟨X, Y, g⟩ : Q)))
    refine ⟨m / 2, half_pos hm, gap, (fun X Y g ↦ ⟨⟨half_pos hm, hb X Y g⟩, (hreal X Y g).2⟩), ?_⟩
    intro X Y i o
    refine ⟨⟨half_pos hm, lt_min (hb X Y i) (hb X Y o)⟩, fun rate hlo hhi u ↦ ?_⟩
    apply hdec X Y i o u rate ((half_pos hm).trans hlo)
    exact hhi.trans_le ((min_le_left _ _).trans (min_le_right (q X Y i) γ))
  · refine ⟨1, one_pos, gap, (fun X Y g ↦ (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim), ?_⟩
    exact fun X Y g ↦ (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Floer.V4
