module

public import JainFirst.Unconditional.Extraction.EnergyArea.EndEnergyInterface
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedRecap
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedPatch
import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassArea
import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.GeometricCounts

/-! The area of the actual selected polygon and its normalized integral class. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4
open NativeInterface.PolygonEndLocalization (signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fₛ" => sphereProductForm (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "D" => Polygon.selectedGeometry G φ
local notation "L" => Floer.V2.decoratedLabels G

/-- Every literal selected filled polygon has its raw symplectic area on the signed cone.
The proof uses the same labelled class along a smooth exhaustion of the actual ends. -/
theorem selectedArea_polygonClass_eq_integral (a : Λ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (x : ∀ i : Fin n, (D a).Generators (X i.castSucc) (X i.succ))
    (z : (D a).Generators (X 0) (X (Fin.last n)))
    (u : FilledPolygon ((D a).expand n X d) (L ∘ FloerGeometry.sideLabels X) ((D a).endPaths X x z)) :
    (∫ w in openDisc, NativeCompactness.areaDensity Fₛ u.solution.toFun w) =
      selectedArea G φ (u.polygonClassWithLabels L (FloerGeometry.sideLabels X)) := by
  classical
  let Q := (D a).polygonData n X d
  let P := (D a).expand n X d
  let S := FloerGeometry.sideLabels X
  let coord := selectedClosedEndCoordinates G φ a hn X d
  let K (i : Fin (n + 1)) :=
    Classical.choice (nonempty_selectedEndTruncation G φ a X d x z hn u.solution i)
  let A := ∑ i, (K i).start
  have hA (i : Fin (n + 1)) : (K i).start ≤ A :=
    Finset.single_le_sum (f := fun j ↦ (K j).start) (fun j _ ↦ (K j).start_nonneg) (Finset.mem_univ i)
  let v (R : ℝ) (b : ChordInterval) :=
    patchPolygon Q coord u.solution.toFun A (fun i ↦ (K i).map R) b
  let γ := selectedOrientedChord x z
  have hArc (i : Fin (n + 1)) (t : ChordInterval) : u.map (P.endBoundary i t) = γ i t := by
    change u.map (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) = γ i t
    exact (u.map_end i t).trans (selectedOrientedChord_eq_path x z i t).symm
  have hConv := selected_patch_area_tendsto u.solution coord K hA
  have hConst :
      (fun R : ℝ ↦ ∫ w in openDisc, NativeCompactness.areaDensity Fₛ (v R 1) w) =ᶠ[atTop]
        fun _ ↦ selectedArea G φ (u.polygonClassWithLabels L S) := by
    filter_upwards [eventually_ge_atTop (A + 1)] with R hR
    let f : C(ChordInterval × d.surface, Mₛ) :=
      ⟨fun p ↦ v R p.1 p.2, selected_patch_continuous u.solution coord K hA hR⟩
    have hSide (j : Fin (n + 1)) (b : ChordInterval) : MapsTo (v R b) (d.side j) (L (S j)) :=
      selected_patch_side u.solution coord K hA (R := R) hn b j
    obtain ⟨F, T, hF, hEnd, hT, hClass⟩ := exists_cutoff_filling L S u f
      (fun w ↦ (selected_patch_at_zero u.solution coord K hA (R := R) w).trans (u.map_eq w).symm)
      (fun b i w hw ↦ hSide i b hw) (by
        intro i ε hε
        obtain ⟨B, hB⟩ := selected_patch_uniform_chord u.solution coord K hA (R := R) i ε hε
        refine ⟨B, fun b p hp hDeep ↦ ?_⟩
        change dist (v R b _) (u.map (P.endBoundary i p.2)) < ε
        rw [hArc i p.2]
        exact hB b p hp hDeep)
    have hR₀ : 0 ≤ R + 1 := by linarith [((K 0).start_nonneg.trans (hA 0))]
    have hE := selectedArea_conedClass_eq_integral_of_exactChordEnds G φ Q P hn coord
      (selectedPolygonExpansion_embed G φ a X d)
      (fun i s hs ↦ (selectedPolygonPositiveEndSides G φ a hn X d i s hs).1)
      (fun i s hs ↦ (selectedPolygonPositiveEndSides G φ a hn X d i s hs).2)
      S (v R 1) (selected_patch_smooth u.solution coord K hA hR 1) (fun i ↦ hSide i 1)
      F hF γ (contMDiff_selectedOrientedChord x z)
      (fun i t ↦ (hEnd i t).trans (hArc i t)) T hT hR₀
      (fun i q hq hdepth ↦ selected_patch_chord u.solution coord K hA hR i q hq hdepth.le)
    rw [hClass] at hE
    exact hE.symm
  exact tendsto_nhds_unique (hConv.congr' hConst) tendsto_const_nhds

/-- The literal normalized class gives the area of every selected polygon configuration.
The output reversal chain factors through its chord and has zero area. -/
theorem selectedArea_configurationClass_eq_integral (a : Λ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, (D a).Generators (X i.castSucc) (X i.succ))
    (z : (D a).Generators (X 0) (X (Fin.last n))) (u : (D a).Configurations X x z) :
    (∫ w in openDisc, NativeCompactness.areaDensity Fₛ u.val.2.solution.toFun w) =
      selectedArea G φ ((D a).configurationClass X x z u) := by
  let pair := (D a).pairData (X 0) (X (Fin.last n))
  let g (t : ℝ) := chordFlow pair 0 t (z.val chordStart)
  let hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hg : ContMDiff 𝓘(ℝ, ℝ) (sphereProductModel (Dart E)) ∞ g :=
    (chordFlow_contMDiff pair hω).comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  have hZero : selectedArea G φ (outputReversalClass L z.val) = 0 :=
    outputReversalClass_area_eq_zero L Fₛ (selectedArea G φ) (selectedArea_ambient G φ)
      z.val g hg (chord_eq_flow pair hω z)
  change (∫ w in openDisc, NativeCompactness.areaDensity Fₛ u.val.2.solution.toFun w) =
    selectedArea G φ (u.val.2.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels X))
  have hz : (D a).endPaths X x z 0 = z.val := rfl
  rw [selectedArea_polygonClass_eq_integral G φ a hn X u.val.1 x z u.val.2,
    u.val.2.polygonClassWithLabels_eq_normalized_add L (FloerGeometry.sideLabels X),
    hz, map_add, hZero, add_zero]

/-- The exact capped-area package holds on the actual selected geometry in all positive arities. -/
theorem selectedGeometry_classAreaIdentity (a : Λ) :
    ClassAreaIdentity (D a) (selectedArea G φ) := by
  intro n hn X x z
  refine ⟨0, fun u ↦ ?_⟩
  rw [add_zero]
  exact selectedArea_configurationClass_eq_integral G φ a hn X x z u

end JainFirst.Unconditional.Extraction.EnergyArea
