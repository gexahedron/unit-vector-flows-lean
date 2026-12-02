module

public import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceRecap
import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-! Smooth real extensions of the actual oriented Hamiltonian chords. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : V5.Native.HamiltonianSeedParameters}
  {n : ℕ} {X : Fin (n + 1) → Option V2.Label}

local notation "Iₛ" => sphereProductModel (Dart E)
set_option quotPrecheck false in
local notation "hω" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

variable (x : ∀ i : Fin n, (Polygon.selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
  (z : (Polygon.selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))

/-- Extend the chord using its global Hamiltonian flow, reading the output backwards. -/
@[expose] def selectedOrientedChord (i : Fin (n + 1)) (t : ℝ) : Dart E → UnitSphere :=
  chordFlow ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i) 0 (if i = 0 then 1 - t else t)
    ((Polygon.selectedGeometry G φ a).endPaths X x z i chordStart)

theorem contMDiff_selectedOrientedChord (i : Fin (n + 1)) :
    ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ (selectedOrientedChord x z i) := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ ↦ if i = 0 then 1 - t else t) := by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using (contDiff_const.sub contDiff_id :
        ContDiff ℝ ∞ fun t : ℝ ↦ 1 - t)
    · rw [show (fun t : ℝ ↦ if i = 0 then 1 - t else t) = id from
        funext (fun t ↦ ite_eq_right hi)]
      exact contDiff_id
  exact (chordFlow_contMDiff ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i) hω).comp
    ((contMDiff_const.prodMk ht.contMDiff).prodMk contMDiff_const)

theorem selectedOrientedChord_eq_path (i : Fin (n + 1)) (t : ChordInterval) :
    selectedOrientedChord x z i t =
      (Polygon.selectedGeometry G φ a).endPaths X x z i (if i = 0 then chordParameter (1 - (t : ℝ)) else t) := by
  obtain ⟨g, hg⟩ := Polygon.Recover.exists_endPaths_chord G φ a X x z i
  unfold selectedOrientedChord
  rw [hg]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
    have he := chord_eq_flow ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i) hω g (chordParameter (1 - (t : ℝ)))
    change chordFlow ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i) 0 (projIcc 0 1 zero_le_one (1 - (t : ℝ)))
      (g.val chordStart) = _ at he
    rw [projIcc_of_mem zero_le_one ht] at he
    exact he
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact chord_eq_flow ((Polygon.selectedGeometry G φ a).stripDataAtEnd X i) hω g t

theorem selectedOrientedChord_sourceEndTime (i : Fin (n + 1))
    {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    selectedOrientedChord x z i (sourceEndTime i q) =
      (Polygon.selectedGeometry G φ a).endPaths X x z i (chordParameter q.2) := by
  let t : ChordInterval := ⟨sourceEndTime i q, sourceEndTime_mem i hq⟩
  change selectedOrientedChord x z i t = _
  rw [selectedOrientedChord_eq_path]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    apply congrArg ((Polygon.selectedGeometry G φ a).endPaths X x z i)
    congr 1
    change 1 - sourceEndTime i q = q.2
    rw [sourceEndTime, ite_eq_left hi]
    ring
  · rw [ite_eq_right hi]
    apply congrArg ((Polygon.selectedGeometry G φ a).endPaths X x z i)
    apply Subtype.ext
    change sourceEndTime i q = (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ)
    rw [sourceEndTime, ite_eq_right hi, projIcc_of_mem zero_le_one hq]

end JainFirst.Unconditional.Extraction.EnergyArea
