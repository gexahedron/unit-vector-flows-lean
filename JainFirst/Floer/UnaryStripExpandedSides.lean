module

public import JainFirst.Floer.UnaryStripExpandedEnds
public import JainFirst.Floer.UnaryStripSides
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import all JainFirst.Floer.PolygonFilling

/-! The full horizontal edges give the original labelled expanded sides. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

open Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

section Expansion

variable {d : PolygonDomain 1} {Q : PolygonData d form} (P : PolygonExpansion Q)
  (i : Fin 2)

private def lowerSideAngle : ℝ :=
  if i.val = 0 then P.endAngle (Fin.last 1) - 2 * Real.pi
  else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem embed_mem_sideSet (z : d.surface) (hz : z.val ∈ d.side i) :
    P.embed z ∈ P.sideSet i := by
  let l := lowerSideAngle P i
  have hSide : (fun w : d.surface ↦ (P.embed w : ℂ)) '' {w | w.val ∈ d.side i} =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) '' Ioo l (P.beginAngle i) :=
    P.side_embed i
  have h : (P.embed z : ℂ) ∈ (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ''
      Ioo l (P.beginAngle i) := by
    rw [← hSide]
    exact ⟨z, hz, rfl⟩
  obtain ⟨a, ha, hEq⟩ := h
  have hWidth : 0 < P.beginAngle i - l := sub_pos.mpr (P.sideArc_angleBounds i).1
  let v : ChordInterval := ⟨(a - l) / (P.beginAngle i - l),
    (div_pos (sub_pos.mpr ha.1) hWidth).le,
    (div_le_one hWidth).mpr (sub_le_sub_right ha.2.le _)⟩
  refine ⟨v, Subtype.ext ?_⟩
  change Complex.exp ((((l + (P.beginAngle i - l) * (v : ℝ)) : ℝ) : ℂ) * Complex.I) = _
  have hv : l + (P.beginAngle i - l) * (v : ℝ) = a := by
    dsimp only [v]
    field_simp [hWidth.ne']
    ring
  rw [hv]
  exact hEq

/-- Every interior point of an expanded side is the original embedding of a
point on its literal punctured-disc side. -/
theorem exists_embed_eq_of_sideArc_open (v : ChordInterval) (hv : (v : ℝ) ∈ Ioo 0 1) :
    ∃ z : d.surface, z.val ∈ d.side i ∧
      P.embed z = boundaryInclusion (P.sideArc i v) := by
  let l := lowerSideAngle P i
  have hWidth : 0 < P.beginAngle i - l := sub_pos.mpr (P.sideArc_angleBounds i).1
  let a := l + (P.beginAngle i - l) * (v : ℝ)
  have ha : a ∈ Ioo l (P.beginAngle i) := by
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hWidth hv.1)
    · change l + _ < _
      nlinarith [mul_pos hWidth (sub_pos.mpr hv.2)]
  have hm : ((boundaryInclusion (P.sideArc i v) : closedDisc) : ℂ) ∈
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) '' Ioo l (P.beginAngle i) :=
    ⟨a, ha, rfl⟩
  have hSide : (fun w : d.surface ↦ (P.embed w : ℂ)) '' {w | w.val ∈ d.side i} =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) '' Ioo l (P.beginAngle i) :=
    P.side_embed i
  rw [← hSide] at hm
  obtain ⟨z, hz, he⟩ := hm
  exact ⟨z, hz, Subtype.ext he⟩

end Expansion

variable (D : StripData form) (d : PolygonDomain 1)

local notation "P" => explicitPolygonExpansion (polygonData D d)

private theorem sideSet_isClosed (i : Fin 2) : IsClosed ((P).sideSet i) :=
  (isCompact_range (boundaryInclusion.continuous.comp ((P).sideArc i).continuous)).isClosed

private theorem expandedUnaryStripSlice_side_of_finite (i : Fin 2) (t : ChordInterval)
    (ht : ∀ s : ℝ, unaryFullStripChart d (s, t) ∈ d.side i) (r : ChordInterval) :
    expandedUnaryStripSlice d (r,t) ∈ (P).sideSet i := by
  let f : ChordInterval → closedDisc := fun s ↦ expandedUnaryStripSlice d (s,t)
  have hf : Continuous f := (expandedUnaryStripSlice d).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hh : IsClosed (f ⁻¹' (P).sideSet i) := (sideSet_isClosed D d i).preimage hf
  apply closure_minimal _ hh (denseRange_stripParameter r)
  rintro _ ⟨s,rfl⟩
  change expandedUnaryStripSlice d (stripParameter s, t) ∈ (P).sideSet i
  rw [expandedUnaryStripSlice_finite D d]
  exact embed_mem_sideSet (P) i _ (ht s)

/-- The two complete horizontal edges have their actual labelled source sides. -/
theorem expandedUnaryStripSlice_sides (s : ChordInterval) :
    expandedUnaryStripSlice d (s,chordStart) ∈ (P).sideSet 1 ∧
      expandedUnaryStripSlice d (s,chordFinish) ∈ (P).sideSet 0 :=
  ⟨expandedUnaryStripSlice_side_of_finite D d 1 chordStart
      (fun r ↦ (unaryFullStripChart_sides d r).1) s,
    expandedUnaryStripSlice_side_of_finite D d 0 chordFinish
      (fun r ↦ (unaryFullStripChart_sides d r).2) s⟩

end JainFirst.Floer.UnaryStrip
