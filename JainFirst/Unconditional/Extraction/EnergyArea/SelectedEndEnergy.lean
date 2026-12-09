module

public import JainFirst.Unconditional.Extraction.EnergyArea.PolygonEndEnergy
public import JainFirst.Unconditional.Extraction.EnergyArea.EndEnergyInterface
public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedCurvatureCost
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedPatch
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
import all JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedPatch
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.Data

/-! The integrated energy identity on the selected family, in every positive arity. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "D" => Polygon.selectedGeometry G φ
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "L" => V2.decoratedLabels G

/-- The literal area density is integrable on every selected polygon. Its
finitely many actual ends have the already established integrable area tails. -/
theorem selectedPolygon_area_integrable (a : Λ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (x : ∀ i : Fin n, (D a).Generators (X i.castSucc) (X i.succ))
    (z : (D a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((D a).polygonData n X d) (L ∘ FloerGeometry.sideLabels X) ((D a).endPaths X x z)) :
    IntegrableOn (NativeCompactness.areaDensity Fₛ u.toFun) openDisc := by
  classical
  let coord := selectedClosedEndCoordinates G φ a hn X d
  let K (i : Fin (n + 1)) := Classical.choice (nonempty_selectedEndTruncation G φ a X d x z hn u i)
  let A := ∑ i, (K i).start
  have hA (i : Fin (n + 1)) : (K i).start ≤ A :=
    Finset.single_le_sum (f := fun j ↦ (K j).start)
      (fun j _ ↦ (K j).start_nonneg) (Finset.mem_univ i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (K i).start_nonneg
  apply integrableOn_areaDensity_of_endTails ((D a).polygonData n X d) coord hA0 u.smooth
  intro i
  exact cappedEndInterior_eq_openEndTail i A ▸ (K i).original_integrable A (hA i)

private theorem endIntegral_eq_chordAction {M : Type} [MetricSpace M]
    (Hf : ℝ × M → ℝ) (γ : C(ChordInterval, M)) :
    (∫ t in Ioo (0 : ℝ) 1, Hf (t, γ (chordParameter t))) = chordAction Hf γ := by
  rw [chordAction, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem selected_endActions_eq_chordTerm (a : Λ) {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, (D a).Generators (X i.castSucc) (X i.succ))
    (z : (D a).Generators (X 0) (X (Fin.last n))) :
    (∑ i, endOrientation i * ∫ t in Ioo (0 : ℝ) 1,
      ((D a).stripDataAtEnd X i).hamiltonian (t, (D a).endPaths X x z i (chordParameter t))) =
      chordTerm (D a) X x z := by
  simp_rw [endIntegral_eq_chordAction]
  rw [Fin.sum_univ_succ]
  simp only [endOrientation, ↓reduceIte, Fin.succ_ne_zero, one_mul, neg_one_mul,
    FloerGeometry.endPaths, Fin.cases_zero, Fin.cases_succ, chordTerm]
  ring

/-- **EA-2.** Every selected configuration of positive arity satisfies the
integrated energy identity with all prescribed input and output Hamiltonian
actions. The area and signed curvature are integrable on the original source. -/
theorem selectedGeometry_endEnergyIdentity (a : Λ) : EndEnergyIdentity (D a) := by
  intro n hn X x z u
  let Q := (D a).polygonData n X u.val.1
  let v := u.val.2.solution
  let coord := selectedClosedEndCoordinates G φ a hn X u.val.1
  have hArea := selectedPolygon_area_integrable G φ a hn X u.val.1 x z v
  obtain ⟨C, hC⟩ := selectedGeometry_uniformCurvatureCost G φ a n hn X
  obtain ⟨g, hg, -, hgb⟩ := hC u.val.1
  have hEnds (i : Fin (n + 1)) (q : ℝ × ℝ)
      (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) (b : ℝ × ℝ) :
      Q.hamiltonianForm ((Q.endChart i).toFun q) (v.toFun ((Q.endChart i).toFun q))
          (fderiv ℝ (Q.endChart i).toFun q b) =
        b.2 * ((D a).stripDataAtEnd X i).hamiltonian (q.2, v.toFun ((Q.endChart i).toFun q)) := by
    have h := (Polygon.selectedGeometry_nativeCoherent G φ a).matchesEnds n X u.val.1 i q
      (interior_subset hq) (v.toFun ((Q.endChart i).toFun q))
    simpa only [Q, PolygonData.hamiltonianForm_apply,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq)] using h.1 b
  have hBoundary (w : ℂ) (hw : w ∈ u.val.1.surface) (hb : w ∈ discBoundary) :
      Q.hamiltonianForm w (v.toFun w) (Complex.I * w) = 0 := by
    have hs : w ∈ ⋃ i, u.val.1.side i := by
      rw [DiscBoundaryExpansion.originalSides_partition]
      exact ⟨hw, hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    simpa only [Q, PolygonData.hamiltonianForm_apply] using
      (Polygon.selectedGeometry_nativeCoherent G φ a).2.1 n X u.val.1 i w hi (v.toFun w)
  obtain ⟨hR, hE⟩ := polygon_energy_identity_with_ends Q coord v
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate ((D a).stripDataAtEnd X)
    hEnds hBoundary hArea ⟨g, hg, fun w hw ↦ hgb w hw (v.toFun w)⟩
  refine ⟨hR, hArea, ?_⟩
  rw [selected_endActions_eq_chordTerm G φ a X x z] at hE
  exact hE

end JainFirst.Unconditional.Extraction.EnergyArea
