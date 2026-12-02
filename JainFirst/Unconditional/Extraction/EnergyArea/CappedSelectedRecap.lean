module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedBoundaryAngles
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceAngleTime
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceSides
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassAngular
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassArea
public import JainFirst.Unconditional.Extraction.EnergyArea.SmoothCappedArea
import all JainFirst.Unconditional.Extraction.EnergyArea.SelectedArea
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
import all JainFirst.Unconditional.Extraction.EnergyArea.SmoothCappedAngular
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Area after smoothly filling exact chord ends

The original end coordinates furnish a smooth closed-source map with the same area.
Its coned class differs from the expanded class by time changes along the actual chords.
The time changes have zero area, and the complementary side arcs extend smoothly
in the selected label atlases.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2 Unconditional.Polygon.Index
open NativeInterface.PolygonEndLocalization (signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "Brane" => Option Floer.V2.Label
local notation "CI" => ChordInterval

private theorem selectedSide_smoothExtension (X : Brane)
    (S : C(CI, Floer.V2.decoratedLabels G X)) (a : ℝ → Mₛ)
    {W : Set ℝ} (hW : IsOpen W) (hI : Icc (0 : ℝ) 1 ⊆ W)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ) Iₛ ∞ a W) (hS : MapsTo a W (Floer.V2.decoratedLabels G X))
    (hRead : ∀ t : CI, a t = (S t : Mₛ)) :
    SelectedSideHasSmoothExtension G φ X S := by
  classical
  let B := labelBrane G φ X
  let := labelCharts G φ X
  have hvalid := Floer.V4.graphBranes_valid G φ (Floer.V2.decoration X)
  have := hvalid.1
  have := labelCharts_isManifold G φ X
  have hι : IsImmersion B.model Iₛ ∞ (Subtype.val : Floer.V2.decoratedLabels G X → Mₛ) := by
    rw [← supportDiffeomorph_val B (labelBrane_range G φ X) (labelBrane_isEmbedding G φ X)]
    exact isImmersion_comp_isLocalDiffeomorph
      (supportDiffeomorph B (labelBrane_range G φ X) (labelBrane_isEmbedding G φ X)).isLocalDiffeomorph
      hvalid.2.1.isSmoothEmbedding.isImmersion
  let lift (t : ℝ) : Floer.V2.decoratedLabels G X :=
    if ht : t ∈ W then ⟨a t, hS ht⟩ else S 0
  have hLift : EqOn ((Subtype.val : Floer.V2.decoratedLabels G X → Mₛ) ∘ lift) a W := by
    intro t ht
    simp only [Function.comp_apply, lift, dite_eq_left ht]
  refine ⟨lift, W, hW, hI, ?_, fun t ↦ Subtype.ext ((hLift (hI t.property)).trans (hRead t))⟩
  intro t ht
  have htW := hW.mem_nhds ht
  have hcomp := ((ha t ht).contMDiffAt htW).congr_of_eventuallyEq (hLift.eventuallyEq_of_mem htW)
  have hcont : ContinuousAt lift t :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 hcomp.continuousAt
  exact ((ContMDiffAt.iff_comp_isImmersionAt (hι.isImmersionAt (lift t))).2
    ⟨hcont, hcomp⟩).contMDiffWithinAt

/-- For a cut-off polygon that is its exact physical chord on each deep end,
the selected area of the actual expanded class is the punctured-disc integral. -/
theorem selectedArea_conedClass_eq_integral_of_exactChordEnds {n : ℕ} {d : PolygonDomain n}
    (D : PolygonData d Fₛ) (P : PolygonExpansion D) (hn : 0 < n)
    (coord : ∀ i, ClosedEndCoordinates (D.endChart i))
    (hPolar : ∀ w : d.surface, (P.embed w : ℂ) = DiscBoundaryExpansion.expandPoint d w)
    (hBefore : ∀ i (s : ℝ), 0 ≤ s → (D.endChart i).positivePoint s 0 ∈ d.side i)
    (hAfter : ∀ i (s : ℝ), 0 ≤ s →
      (D.endChart i).positivePoint s 1 ∈ d.side (finRotate (n + 1) i))
    (label : Fin (n + 1) → Brane)
    (v : ℂ → Mₛ) (hv : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ v d.surface)
    (hvSide : ∀ i, MapsTo v (d.side i) (Floer.V2.decoratedLabels G (label i)))
    (F : C(closedDisc, Mₛ)) (hFembed : ∀ w : d.surface, F (P.embed w) = v w)
    (γ : Fin (n + 1) → ℝ → Mₛ) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ (γ i))
    (hFchord : ∀ i (t : CI), F (P.endBoundary i t) = γ i t)
    (T : ∀ i, C(CI, Floer.V2.decoratedLabels G (label i)))
    (hT : ∀ i t, (T i t : Mₛ) = F (boundaryInclusion (P.sideArc i t)))
    {A : ℝ} (hA : 0 ≤ A)
    (hexact : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) → A < signedEndLength i q →
      v ((D.endChart i).toFun q) = γ i (sourceEndTime i q)) :
    selectedArea G φ (P.conedClass (Floer.V2.decoratedLabels G) label F T) =
      ∫ w in openDisc, NativeCompactness.areaDensity Fₛ v w := by
  classical
  obtain ⟨K, hKs, b, hb, _, hCover, hCollapse⟩ := exists_recapSourceCollapse D P hPolar A
  have hsmall : ∀ᶠ L : ℝ in atTop, ∀ i, Real.exp (-L) < b i :=
    eventually_all.2 fun i ↦
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds (hb i).1)
  obtain ⟨L, hAL, hL⟩ := ((eventually_gt_atTop A).and hsmall).exists
  have hLp : 0 < L := hA.trans_lt hAL
  obtain ⟨f, _, hCore, hCollar, _, _⟩ := hCollapse L hL
  let cut : CI := ⟨Real.exp (-L), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hcut : 0 < cut := Real.exp_pos _
  have hcut1 : (cut : ℝ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨C⟩ := exists_cappedBoundaryAngles D hn cut hcut hBefore hAfter
  have hSideArc (i : Fin (n + 1)) :
      angularSideArc C.beginAngle C.endAngle i = C.sideArc i := by
    rw [angularSideArc, angularSideInitialAngle, C.sideInitialAngle_eq, CappedBoundaryAngles.sideArc]
  have hCapArc (i : Fin (n + 1)) :
      angularEndArc C.beginAngle C.endAngle i = C.capArc i := by rfl
  have hSide (i : Fin (n + 1)) (t : CI) : f (C.sideArc i t) ∈ P.sideSet i := by
    apply recapCollapse_mapsTo_sideSet P i (C.sideArc i) (C.sideArc_mem_side i) hKs hCover
      b (fun j ↦ (hb j).2.1) L hL f hCore hCollar
    intro s hs j r q hr
    exact (C.sideArc_ne_cap_interior hn hcut1 i j s hs hr q).symm
  have hTime (i : Fin (n + 1)) :
      ∃ ρ : C(CI, CI), ρ 0 = 0 ∧ ρ 1 = 1 ∧
        (∀ t, f (C.capArc i t) = P.endBoundary i (ρ t)) ∧
        ∃ W : Set ℝ, IsOpen W ∧ Icc 0 1 ⊆ W ∧
          ContDiffOn ℝ ∞ (sourceRecapReadTime D coord L i ∘ C.capCurve i) W ∧
          ∀ t : CI, (sourceRecapReadTime D coord L i ∘ C.capCurve i) t = (ρ t : ℝ) := by
    obtain ⟨p, hp0, hp1, hp⟩ := C.exists_capArc_parameter i
    have hCap (t : CI) : ∃ r s : CI, (r : ℝ) ≤ Real.exp (-L) ∧
        C.capArc i t = originalEndCollar (D.endChart i) (r, s) := by
      rcases le_total (p t : ℝ) (1 / 2) with ht | ht
      · exact ⟨CappedBoundaryAngles.capBeforeRadius cut (p t), 0,
          CappedBoundaryAngles.capBeforeRadius_le cut (p t), (hp t).1 ht⟩
      · exact ⟨CappedBoundaryAngles.capAfterRadius cut (p t), 1,
          CappedBoundaryAngles.capAfterRadius_le cut (p t), (hp t).2 ht⟩
    have hStart : C.capArc i 0 = originalEndCollar (D.endChart i) (cut, 0) := by
      have h := (hp 0).1 (by rw [hp0]; norm_num)
      rwa [hp0, CappedBoundaryAngles.capBeforeRadius_zero] at h
    have hEnd : C.capArc i 1 = originalEndCollar (D.endChart i) (cut, 1) := by
      have h := (hp 1).2 (by rw [hp1]; norm_num)
      rwa [hp1, CappedBoundaryAngles.capAfterRadius_one] at h
    apply recapCollapse_cap_parameter D coord L i P f (C.capArc i) ?_ hCap
      (c := cut) rfl hStart hEnd (C.capCurve i)
      (C.contDiff_capCurve i) (C.capCurve_mem_closedDisc i) (C.capCurve_eq_capArc i)
    intro r t hr
    rw [hCollar, collapsedCollarRadius_eq_zero (Real.exp_pos _).le (hL i) hr, P.endCollar_zero]
  choose ρ hρ₀ hρ₁ hρCap W hW hI hρSmooth hρRead using hTime
  let R := F.comp f
  let u := recapSourceMap D coord A L γ v
  have hRu (w : closedDisc) : R w = u w :=
    (recapSourceMap_eq_expanded_comp D coord hA γ v P F hFembed hFchord hexact hKs hCover
      b (fun i ↦ (hb i).2.2) hL f hCore hCollar w).symm
  have hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u closedDisc :=
    contMDiffOn_recapSourceMap D coord hA hexact (fun i ↦ (hγ i).contMDiffOn) hAL hv
  have hRS (i : Fin (n + 1)) (t : CI) : R (C.sideArc i t) ∈ Floer.V2.decoratedLabels G (label i) := by
    obtain ⟨s, hs⟩ := hSide i t
    change boundaryInclusion (P.sideArc i s) = f (C.sideArc i t) at hs
    change F (f (C.sideArc i t)) ∈ Floer.V2.decoratedLabels G (label i)
    rw [← hs, ← hT i s]
    exact (T i s).property
  let S (i : Fin (n + 1)) : C(CI, Floer.V2.decoratedLabels G (label i)) :=
    ⟨fun t ↦ ⟨R (C.sideArc i t), hRS i t⟩, (R.continuous.comp (C.sideArc i).continuous).subtype_mk _⟩
  have hSmooth (i : Fin (n + 1)) : SelectedSideHasSmoothExtension G φ (label i) (S i) := by
    let c : CI := ⟨Real.exp (-(L + 1)), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩
    have hc : 0 < c := Real.exp_pos _
    have hcCut : c < cut := Real.exp_lt_exp.mpr (by linarith : -(L + 1) < -L)
    obtain ⟨U, hU, hIU, hOutside⟩ := C.exists_sideCurve_extension hn i hc hcCut
    let a := v ∘ C.sideCurve i
    have ha : ContMDiffOn 𝓘(ℝ, ℝ) Iₛ ∞ a U :=
      hv.comp (C.contDiff_sideCurve i).contMDiff.contMDiffOn
        (fun _ ht ↦ d.side_subset_surface i (hOutside _ ht).1)
    refine selectedSide_smoothExtension G φ (label i) (S i) a hU hIU ha
      (fun _ ht ↦ hvSide i (hOutside _ ht).1) (fun t ↦ ?_)
    have ht := hOutside t (hIU t.property)
    have hEq := recapSourceMap_eq_original_of_no_shortCollar coord hA hLp γ v hexact
      (d.side_subset_surface i ht.1) (fun j r s hr ↦ (ht.2 j r s hr).symm)
    change v (C.sideCurve i t) = R (C.sideArc i t)
    rw [hRu, ← C.sideCurve_eq_sideArc]
    exact hEq.symm
  have hClass := angularConedClass_eq_expanded_add_capTimeCorrection C.beginAngle C.endAngle P
    (Floer.V2.decoratedLabels G) label F T hT f (fun i t ↦ by rw [hSideArc]; exact hSide i t)
    ρ hρ₀ hρ₁ (fun i t ↦ by rw [hCapArc]; exact hρCap i t) R S rfl
    (fun i t ↦ by rw [hSideArc]; rfl)
  have hCorr (i : Fin (n + 1)) :
      selectedArea G φ (capTimeCorrectionClass (Floer.V2.decoratedLabels G) (F.comp (P.endBoundary i)) (ρ i)) = 0 :=
    capTimeCorrectionClass_area_eq_zero (Floer.V2.decoratedLabels G) Fₛ (selectedArea G φ)
      (selectedArea_ambient G φ) (F.comp (P.endBoundary i)) (γ i) (hγ i)
      (fun t ↦ (hFchord i t).symm) (ρ i) _ (W i) (hW i) (hI i) (hρSmooth i) (hρRead i)
  have hArea := congrArg (selectedArea G φ) hClass
  simp only [map_add, map_sum, hCorr, Finset.sum_const_zero, add_zero] at hArea
  rw [← hArea, selectedArea_angularConedClass_eq_integral_openDisc G φ
    C.beginAngle C.endAngle label R S u hRu hu hSmooth]
  exact integral_areaDensity_recapSourceMap D coord hA hexact (fun i ↦ (hγ i).contMDiffOn) hAL

end JainFirst.Unconditional.Extraction.EnergyArea
