module

public import JainFirst.Floer.NormalizedPolygonClass
import all JainFirst.Floer.PolygonFilling
import all JainFirst.RelativeEvaluation

/-! Express the coned and normalized boundaries by the actual chord paths,
with each endpoint in its own labelled summand. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}
  {D : PolygonData d form} {P : PolygonExpansion D}
  {L : O → Set M} {label : Fin (n + 1) → O}
  {chord : Fin (n + 1) → C(ChordInterval, M)}
  (u : FilledPolygon P (L ∘ label) chord)

local notation "Ambient" => TopCat.of M
local notation "incl" => labelledInclusion Ambient L
local notation "next" => finRotate (n + 1)

/-- The actual path on an expanded end interval, read along the disc boundary. -/
def FilledPolygon.orientedEndPath (i : Fin (n + 1)) : C(ChordInterval, M) :=
  u.map.comp (boundaryInclusion.comp (boundaryArc (P.beginAngle i) (P.endAngle i)))

theorem FilledPolygon.orientedEndPath_output :
    u.orientedEndPath 0 = reverseChord (chord 0) := by
  ext t
  change u.map (boundaryInclusion (boundaryArc (P.beginAngle 0) (P.endAngle 0) t)) =
    reverseChord (chord 0) t
  rw [u.map_end, ite_eq_left rfl, reverseChord_apply]
  congr 1
  exact projIcc_of_mem zero_le_one (unitInterval.symm t).property

theorem FilledPolygon.orientedEndPath_input (i : Fin n) :
    u.orientedEndPath i.succ = chord i.succ := by
  ext t
  change u.map (boundaryInclusion (boundaryArc (P.beginAngle i.succ) (P.endAngle i.succ) t)) =
    chord i.succ t
  rw [u.map_end, ite_eq_right (Fin.succ_ne_zero i)]

private theorem FilledPolygon.sideMap_end_eq_orientedEndPath_start (i : Fin (n + 1)) :
    (u.sideMap i 1 : M) = u.orientedEndPath i 0 := by
  change u.map (boundaryInclusion (P.sideArc i 1)) = _
  rw [P.sideArc_one]
  rfl

private theorem FilledPolygon.sideMap_start_eq_orientedEndPath_end (i : Fin (n + 1)) :
    (u.sideMap (next i) 0 : M) = u.orientedEndPath i 1 := by
  change u.map (boundaryInclusion (P.sideArc (next i) 0)) = _
  rw [P.sideArc_zero, Equiv.symm_apply_apply]
  rfl

theorem FilledPolygon.orientedEndPath_start_mem (i : Fin (n + 1)) :
    u.orientedEndPath i 0 ∈ L (label i) :=
  u.sideMap_end_eq_orientedEndPath_start i ▸ (u.sideMap i 1).property

theorem FilledPolygon.orientedEndPath_finish_mem (i : Fin (n + 1)) :
    u.orientedEndPath i 1 ∈ L (label (next i)) :=
  u.sideMap_start_eq_orientedEndPath_end i ▸ (u.sideMap (next i) 0).property

include u in
theorem FilledPolygon.inputChord_start_mem (i : Fin n) :
    chord i.succ 0 ∈ L (label i.succ) :=
  u.orientedEndPath_input i ▸ u.orientedEndPath_start_mem i.succ

include u in
theorem FilledPolygon.inputChord_finish_mem (i : Fin n) :
    chord i.succ 1 ∈ L (label (next i.succ)) :=
  u.orientedEndPath_input i ▸ u.orientedEndPath_finish_mem i.succ

include u in
theorem FilledPolygon.outputChord_start_mem : chord 0 0 ∈ L (label (next 0)) := by
  have h := u.orientedEndPath_finish_mem 0
  rw [u.orientedEndPath_output, reverseChord_finish] at h
  exact h

include u in
theorem FilledPolygon.outputChord_finish_mem : chord 0 1 ∈ L (label 0) := by
  have h := u.orientedEndPath_start_mem 0
  rw [u.orientedEndPath_output, reverseChord_start] at h
  exact h

/-- The raw class contributes one charge for each actual oriented end arc. -/
theorem FilledPolygon.polygonClassWithLabels_boundary_orientedEnds :
    PolygonClass.boundary (X := Ambient) L (u.polygonClassWithLabels L label) =
      ∑ i, labelledChordEndChain L (label i) (label (next i)) (u.orientedEndPath i)
        (u.orientedEndPath_start_mem i) (u.orientedEndPath_finish_mem i) := by
  rw [u.polygonClassWithLabels_eq_conedClass L label,
    P.boundary_conedClass L label u.map u.sideMap (fun _ _ ↦ rfl)]
  have hPath (i : Fin (n + 1)) :
      u.map.comp (boundaryInclusion.comp
        ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge)) =
      (u.orientedEndPath i).comp orientedEdge := by
    ext t
    rfl
  simp only [hPath]
  let point (i : Fin (n + 1)) (t : ChordInterval) :=
    PolygonClass.side (X := Ambient) L (label i) 0
      (simplexChain (ContinuousMap.const _ (u.sideMap i t)))
  have hCharge (i : Fin (n + 1)) :
      labelledChordEndChain L (label i) (label (next i)) (u.orientedEndPath i)
        (u.orientedEndPath_start_mem i) (u.orientedEndPath_finish_mem i) =
      inrX incl 1 (simplexChain ((u.orientedEndPath i).comp orientedEdge)) +
        inlX incl 0 1 rfl (point i 1 - point (next i) 0) := by
    have hA : (⟨u.orientedEndPath i 0, u.orientedEndPath_start_mem i⟩ : L (label i)) =
        u.sideMap i 1 := Subtype.ext (u.sideMap_end_eq_orientedEndPath_start i).symm
    have hB : (⟨u.orientedEndPath i 1, u.orientedEndPath_finish_mem i⟩ : L (label (next i))) =
        u.sideMap (next i) 0 := Subtype.ext (u.sideMap_start_eq_orientedEndPath_end i).symm
    simp only [labelledChordEndChain, hA, hB, point]
  simp only [hCharge, Finset.sum_add_distrib]
  rw [← map_sum (inrX incl 1).hom (fun i : Fin (n + 1) ↦
      simplexChain ((u.orientedEndPath i).comp orientedEdge)) Finset.univ,
    ← map_sum (inlX incl 0 1 rfl).hom (fun i ↦ point i 1 - point (next i) 0) Finset.univ]
  congr 1
  apply congrArg (inlX incl 0 1 rfl)
  simp only [map_sub]
  change (∑ i, (point i 1 - point i 0)) = (∑ i, (point i 1 - point (next i) 0))
  simp only [Finset.sum_sub_distrib, Equiv.sum_comp next (fun i ↦ point i 0)]

private theorem labelledChordEndChain_congr_path (a b : O) {γ η : C(ChordInterval, M)}
    (h : γ = η) (hγ₀ : γ 0 ∈ L a) (hγ₁ : γ 1 ∈ L b)
    (hη₀ : η 0 ∈ L a) (hη₁ : η 1 ∈ L b) :
    labelledChordEndChain L a b γ hγ₀ hγ₁ = labelledChordEndChain L a b η hη₀ hη₁ := by
  subst η
  rfl

/-- The normalized boundary is the sum of the forward input charges minus
the forward output charge, with ordered endpoints kept in their own labels. -/
theorem FilledPolygon.normalizedPolygonClassWithLabels_boundary_endCharges :
    PolygonClass.boundary (X := Ambient) L (u.normalizedPolygonClassWithLabels L label) =
      (∑ i : Fin n, labelledChordEndChain L (label i.succ) (label (next i.succ)) (chord i.succ)
        (u.inputChord_start_mem i) (u.inputChord_finish_mem i)) -
      labelledChordEndChain L (label (next 0)) (label 0) (chord 0)
        u.outputChord_start_mem u.outputChord_finish_mem := by
  rw [FilledPolygon.normalizedPolygonClassWithLabels, map_sub,
    u.polygonClassWithLabels_boundary_orientedEnds, Fin.sum_univ_succ]
  let outputCharge := labelledChordEndChain L (label (next 0)) (label 0) (chord 0)
    u.outputChord_start_mem u.outputChord_finish_mem
  have hOut : labelledChordEndChain L (label 0) (label (next 0)) (u.orientedEndPath 0)
      (u.orientedEndPath_start_mem 0) (u.orientedEndPath_finish_mem 0) + outputCharge =
      PolygonClass.boundary (X := Ambient) L (outputReversalClass L (chord 0)) := by
    rw [labelledChordEndChain_congr_path (label 0) (label (next 0)) u.orientedEndPath_output
      (u.orientedEndPath_start_mem 0) (u.orientedEndPath_finish_mem 0)
      (by simpa using u.outputChord_finish_mem) (by simpa using u.outputChord_start_mem)]
    exact labelledChordEndChain_reverse_add L (label (next 0)) (label 0) (chord 0)
      u.outputChord_start_mem u.outputChord_finish_mem
  have hIn (i : Fin n) :
      labelledChordEndChain L (label i.succ) (label (next i.succ)) (u.orientedEndPath i.succ)
        (u.orientedEndPath_start_mem i.succ) (u.orientedEndPath_finish_mem i.succ) =
      labelledChordEndChain L (label i.succ) (label (next i.succ)) (chord i.succ)
        (u.inputChord_start_mem i) (u.inputChord_finish_mem i) := by
    exact labelledChordEndChain_congr_path (label i.succ) (label (next i.succ))
      (u.orientedEndPath_input i) _ _ _ _
  simp only [hIn, ← hOut]
  change _ = _ - outputCharge
  abel

end JainFirst.Floer
