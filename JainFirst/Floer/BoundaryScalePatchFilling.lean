module

public import JainFirst.Floer.BoundaryScaleLens
public import JainFirst.Floer.BoundaryScaleContinuousDiscClass
public import JainFirst.Floer.BoundaryScaleTargetContraction
import all JainFirst.Floer.BoundaryScaleDiscCap

/-!
# Fill a literal finite normalized patch on the closed disc

The physical patch is unchanged on the inner lens. Only the genuine
finite annular window is deformed by the local target contraction, and
the entire exterior is the limiting node. Both seam equalities are
proved, as is exact boundary-label preservation. This is a continuous
relative map and is not asserted to solve the Floer equation.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

private def capFillTime {r R : ℝ} (hrR : r < R) : C(closedDisc, ChordInterval) := by
  have h (w : closedDisc) : 1 - boundaryScaleCutoff r R w.val ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (boundaryScaleCutoff_mem hrR w.val).2, sub_le_self _ (boundaryScaleCutoff_mem hrR w.val).1⟩
  exact ⟨fun w ↦ ⟨1 - boundaryScaleCutoff r R w.val, h w⟩,
    (continuous_const.sub ((continuous_boundaryScaleCutoff hrR).comp continuous_subtype_val)).subtype_mk h⟩

private theorem capFillTime_inside {r R : ℝ} (hrR : r < R) {w : closedDisc}
    (hw : w ∈ boundaryScaleLens r) : capFillTime hrR w = 0 := by
  apply Subtype.ext
  change 1 - boundaryScaleCutoff r R w.val = 0
  rw [boundaryScaleCutoff_eq_one hrR hw, sub_self]

private theorem capFillTime_outside {r R : ℝ} (hrR : r < R) {w : closedDisc}
    (hw : w ∈ boundaryScaleExterior R) : capFillTime hrR w = 1 := by
  apply Subtype.ext
  change 1 - boundaryScaleCutoff r R w.val = 1
  rw [boundaryScaleCutoff_eq_zero hw, sub_zero]

/-- Cut off an actual patch, using its values up to the physical real
boundary. The added annulus remains close to the given node and carries
exactly the same retained boundary label as the physical patch. -/
theorem exists_labelledBoundaryScaleFill {M : Type} [MetricSpace M] {L : Set M}
    {q : M} (hq : q ∈ L) {δ η : ℝ} (hη : 0 < η) {r R : ℝ} (hrR : r < R)
    (p : C(boundaryScaleLens R, M))
    (hLabel : ∀ w : boundaryScaleLens R, w.val.val ∈ discBoundary → p w ∈ L)
    (hNear : ∀ w : boundaryScaleLens R, w.val ∈ boundaryScaleExterior r → p w ∈ ball q δ)
    (T : C(ChordInterval × ball q δ, M))
    (hT₀ : ∀ x, T (0, x) = x.val) (hT₁ : ∀ x, T (1, x) = q)
    (hTL : ∀ τ x, x.val ∈ L → T (τ, x) ∈ L)
    (hTnear : ∀ x, dist (T x) q < η) :
    ∃ f : LabelledContinuousDisc L,
      (∀ w : boundaryScaleLens r,
        f.map w.val = p ⟨w.val, boundaryScaleLens_mono hrR.le w.property⟩) ∧
      (∀ w ∈ boundaryScaleExterior R, f.map w = q) ∧
      ∀ w ∈ boundaryScaleExterior r, dist (f.map w) q < η := by
  classical
  let inside := boundaryScaleLens r
  let middle := boundaryScaleLens R ∩ boundaryScaleExterior r
  let outside := boundaryScaleExterior R
  have hNotI {w : closedDisc} (h : w ∉ inside) : w ∈ boundaryScaleExterior r := by
    change ¬ ‖1 + w.val‖ ≤ r * ‖1 - w.val‖ at h
    change r * ‖1 - w.val‖ ≤ ‖1 + w.val‖
    exact le_of_not_ge h
  have hNotO {w : closedDisc} (h : w ∉ outside) : w ∈ boundaryScaleLens R := by
    change ¬ R * ‖1 - w.val‖ ≤ ‖1 + w.val‖ at h
    change ‖1 + w.val‖ ≤ R * ‖1 - w.val‖
    exact le_of_not_ge h
  let qInner (w : inside) : boundaryScaleLens R :=
    ⟨w.val, boundaryScaleLens_mono hrR.le w.property⟩
  let qMidRaw (w : middle) : boundaryScaleLens R := ⟨w.val, w.property.1⟩
  let qMid (w : middle) : ball q δ := ⟨p (qMidRaw w), hNear (qMidRaw w) w.property.2⟩
  let B (w : middle) : M := T (capFillTime hrR w.val, qMid w)
  let G (w : closedDisc) : M :=
    if ho : w ∈ outside then q
    else if hi : w ∈ inside then p (qInner ⟨w, hi⟩)
    else
      have hm : w ∈ middle := ⟨hNotO ho, hNotI hi⟩
      B ⟨w, hm⟩
  have hI (w : inside) : G w.val = p (qInner w) := by
    have hNo : w.val ∉ outside := fun h ↦
      Set.disjoint_left.mp (disjoint_boundaryScaleLens_exterior hrR) w.property h
    simp only [G, dite_eq_right hNo, dite_eq_left w.property]
  have hO (w : closedDisc) (hw : w ∈ outside) : G w = q := by
    simp only [G, dite_eq_left hw]
  have hM (w : middle) : G w.val = B w := by
    by_cases ho : w.val ∈ outside
    · simpa only [B, capFillTime_outside hrR ho, hT₁] using hO w.val ho
    by_cases hi : w.val ∈ inside
    · simpa only [B, capFillTime_inside hrR hi, hT₀] using hI ⟨w.val, hi⟩
    · simp only [G, dite_eq_right ho, dite_eq_right hi]
  have hIcont : ContinuousOn G inside := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact (p.continuous.comp (continuous_subtype_val.subtype_mk _)).congr (fun w ↦ (hI w).symm)
  have hMcont : ContinuousOn G middle := by
    have hQ : Continuous qMid :=
      (p.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    have hB : Continuous B := T.continuous.comp
      (((capFillTime hrR).continuous.comp continuous_subtype_val).prodMk hQ)
    exact continuousOn_iff_continuous_domRestrict.2 (hB.congr fun w ↦ (hM w).symm)
  have hOcont : ContinuousOn G outside := by
    exact continuousOn_const.congr (fun w hw ↦ hO w hw)
  have hIclosed : IsClosed inside := isClosed_boundaryScaleLens r
  have hMclosed : IsClosed middle := (isClosed_boundaryScaleLens R).inter (isClosed_boundaryScaleExterior r)
  have hOclosed : IsClosed outside := isClosed_boundaryScaleExterior R
  have hcover : (inside ∪ middle ∪ outside) = univ := by
    ext w
    simp only [mem_union, mem_univ, iff_true]
    by_cases ho : w ∈ outside
    · exact Or.inr ho
    by_cases hi : w ∈ inside
    · exact Or.inl (Or.inl hi)
    exact Or.inl (Or.inr ⟨hNotO ho, hNotI hi⟩)
  have hGcont : Continuous G := continuousOn_univ.1 (hcover ▸
    (hIcont.union_of_isClosed hMcont hIclosed hMclosed).union_of_isClosed hOcont (hIclosed.union hMclosed) hOclosed)
  have hGlabel (w : closedDisc) (hw : w.val ∈ discBoundary) : G w ∈ L := by
    by_cases ho : w ∈ outside
    · rw [hO w ho]
      exact hq
    by_cases hi : w ∈ inside
    · rw [hI ⟨w, hi⟩]
      exact hLabel _ hw
    let z : middle := ⟨w, hNotO ho, hNotI hi⟩
    rw [hM z]
    exact hTL _ _ (hLabel (qMidRaw z) hw)
  refine ⟨⟨⟨G, hGcont⟩, hGlabel⟩, hI, hO, ?_⟩
  intro w hw
  change dist (G w) q < η
  by_cases ho : w ∈ outside
  · rwa [hO w ho, dist_self]
  let z : middle := ⟨w, hNotO ho, hw⟩
  rw [hM z]
  exact hTnear _

end JainFirst.Floer
