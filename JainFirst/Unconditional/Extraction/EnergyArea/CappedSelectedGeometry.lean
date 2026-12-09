module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonCoordinates
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
public import JainFirst.Floer.HarmonicEndSideLabels
public import JainFirst.Floer.UnaryStripSides
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-! The selected end charts with their actual cyclic boundary side labels. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option Floer.V2.Label
local notation "D" => Polygon.selectedGeometry G φ

/-- Every selected expanded source reads the explicit positive polar expansion. -/
theorem selectedPolygonExpansion_embed (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (d : PolygonDomain n) (w : d.surface) :
    (((D a).expand n X d).embed w : ℂ) = DiscBoundaryExpansion.expandPoint d w := by
  by_cases hs : 2 ≤ n
  · exact Polygon.Orbit.selectedGeometry_expand_embed G φ a hs X d w
  · unfold Polygon.selectedGeometry blockSeedParameterGeometry blockSeedFamilyFloerGeometry
    dsimp only
    split
    · contradiction
    · refine (congrArg (fun f : C(d.surface, closedDisc) ↦ (f w : ℂ))
        (Polygon.Orbit.polygonExpansion_embed_eq_of_heq
          (D₂ := (Polygon.selectedBlockGeometry G φ).polygonData n X d) ?_
          (Polygon.Orbit.eq_mpr_heq' _ _))).trans ?_
      · simp only [hs, ↓reduceIte]
      · exact explicitPolygonExpansion_embed ((Polygon.selectedBlockGeometry G φ).polygonData n X d) w

/-- The two edges of the original closed strip meet the declared labels in positive boundary order. -/
theorem selectedPolygonPositiveEndSides (a : Λ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → Label) (d : PolygonDomain n) (i : Fin (n + 1)) (s : ℝ) (hs : 0 ≤ s) :
    let e := ((D a).polygonData n X d).endChart i
    e.positivePoint s 0 ∈ d.side i ∧ e.positivePoint s 1 ∈ d.side (finRotate (n + 1) i) := by
  by_cases hu : n = 1
  · subst n
    dsimp only
    rw [selectedPolygonData_unary G φ a X d]
    change (UnaryStrip.unaryEndChart d i).positivePoint s 0 ∈ d.side i ∧
      (UnaryStrip.unaryEndChart d i).positivePoint s 1 ∈ d.side (finRotate 2 i)
    have h (t : ChordInterval) :
        (UnaryStrip.unaryEndChart d i).positivePoint s t =
          UnaryStrip.unaryFullStripChart d
            ((if i = 0 then -s else s) + UnaryStrip.endOffset i,
              if i = 0 then 1 - (t : ℝ) else (t : ℝ)) := by
      rw [StripLikeEnd.positivePoint, UnaryStrip.unaryEndChart_apply, UnaryStrip.canonicalEndChart_apply]
      rfl
    rw [h, h]
    fin_cases i
    · have hside := UnaryStrip.unaryFullStripChart_sides d (-s + UnaryStrip.endOffset 0)
      exact ⟨by simpa using hside.2, by simpa using hside.1⟩
    · have hside := UnaryStrip.unaryFullStripChart_sides d (s + UnaryStrip.endOffset 1)
      exact ⟨by simpa using hside.1, by simpa using hside.2⟩
  · have hs' : 2 ≤ n := by omega
    let s' := if i = 0 then -s else s
    have hm : (s', (0 : ℝ)) ∈ endHalfStrip (decide (i = 0)) := by
      by_cases hi : i = 0 <;> simp [s', hi, endHalfStrip, hs]
    have h := blockSeedParameterGeometry_chart_boundarySides (Polygon.selectedPair G φ)
      (potentialProductStructure (Dart E))
      (Native.Slice.Block.productStructure_compatible (Dart E)) (Polygon.selectedDegree G φ) hs' X d
      (Polygon.selectedSeed E) (Polygon.selectedSeed_smooth E) a i hm
    rw [← Polygon.selectedGeometry_eq G φ a] at h
    by_cases hi : i = 0
    · simpa [StripLikeEnd.positivePoint, s', hi] using And.intro h.2 h.1
    · simpa [StripLikeEnd.positivePoint, s', hi] using h

open NativeInterface.PolygonEndLocalization (signedEndLength)

theorem selectedPolygonEnd_edgeSides (a : Λ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → Label) (d : PolygonDomain n) (i : Fin (n + 1)) (s : ℝ)
    (hs : 0 ≤ signedEndLength i (s, 0)) :
    let e := ((D a).polygonData n X d).endChart i
    e.toFun (s, 0) ∈ d.side (if i = 0 then finRotate (n + 1) i else i) ∧
      e.toFun (s, 1) ∈ d.side (if i = 0 then i else finRotate (n + 1) i) := by
  by_cases hi : i = 0
  · have hh := selectedPolygonPositiveEndSides G φ a hn X d i (-s)
      (by simpa [signedEndLength, hi] using hs)
    exact ⟨by simpa [StripLikeEnd.positivePoint, hi] using hh.2,
      by simpa [StripLikeEnd.positivePoint, hi] using hh.1⟩
  · have hh := selectedPolygonPositiveEndSides G φ a hn X d i s
      (by simpa [signedEndLength, hi] using hs)
    simpa [StripLikeEnd.positivePoint, hi] using hh

end JainFirst.Unconditional.Extraction.EnergyArea
