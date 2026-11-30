module

public import JainFirst.Floer.UnaryStripExpandedEnds
import all JainFirst.Floer.UnaryStripExpandedEnds
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import Mathlib.Topology.Homeomorph.Lemmas

/-! The actual expanded unary disc and compactified strip are homeomorphic. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

open NativeInterface.V2 (stripEndHomeomorph stripEndHomeomorph_coe
  stripEndHomeomorph_bot stripEndHomeomorph_top)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local notation "Square" => ChordInterval × ChordInterval

private theorem expandedUnaryStripSlice_cases (q : Square) :
    (∃ s : ℝ, q = (stripParameter s, q.2)) ∨ ∃ i t, q = (endAxis i, endTime i t) := by
  obtain ⟨r, hr⟩ := stripEndHomeomorph.surjective q.1
  induction r using EReal.rec
  · exact Or.inr ⟨0, reflectedChordParameter q.2, Prod.ext
      (by simpa [endAxis, stripEndHomeomorph_bot] using hr.symm)
      (by simp [endTime])⟩
  · exact Or.inl ⟨_, Prod.ext (hr.symm.trans (stripEndHomeomorph_coe _)) rfl⟩
  · exact Or.inr ⟨1, q.2, Prod.ext
      (by simpa [endAxis, stripEndHomeomorph_top] using hr.symm) (by simp [endTime])⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (d : PolygonDomain 1)

local notation "P" => explicitPolygonExpansion (polygonData D d)

include D in
private theorem expandedUnaryStripSlice_injective : Injective (expandedUnaryStripSlice d) := by
  intro p q hpq
  rcases expandedUnaryStripSlice_cases p with ⟨s, hp⟩ | ⟨i,t,hp⟩ <;>
    rcases expandedUnaryStripSlice_cases q with ⟨r, hq⟩ | ⟨j,u,hq⟩
  · have h : (P).embed ⟨unaryFullStripChart d (s, p.2),
        (unaryFullStripChart_bijOn d).mapsTo p.2.property⟩ =
      (P).embed ⟨unaryFullStripChart d (r, q.2),
        (unaryFullStripChart_bijOn d).mapsTo q.2.property⟩ := by
      rw [← expandedUnaryStripSlice_finite D d, ← expandedUnaryStripSlice_finite D d,
        ← hp, ← hq]
      exact hpq
    have he := (unaryFullStripChart_bijOn d).injOn p.2.property q.2.property
      (congrArg Subtype.val ((P).isEmbedding.injective h))
    exact hp.trans ((congrArg₂ Prod.mk (congrArg (stripParameter ∘ Prod.fst) he)
        (Subtype.ext (congrArg Prod.snd he))).trans hq.symm)
  · have he := hpq
    rw [hq, expandedUnaryStripSlice_end D d, endTime_endTime, hp,
      expandedUnaryStripSlice_finite D d] at he
    exact ((P).endBoundary_not_mem_range j u ⟨_,he⟩).elim
  · have he := hpq
    rw [hp, expandedUnaryStripSlice_end D d, endTime_endTime, hq,
      expandedUnaryStripSlice_finite D d] at he
    exact ((P).endBoundary_not_mem_range i t ⟨_,he.symm⟩).elim
  · have he : (P).endBoundary i t = (P).endBoundary j u := by
      simpa only [hp, hq, expandedUnaryStripSlice_end D d, endTime_endTime] using hpq
    have hij := (P).endBoundary_injective (a₁ := (i,t)) (a₂ := (j,u)) he
    exact hp.trans ((congrArg (fun p : Fin 2 × ChordInterval ↦
      (endAxis p.1, endTime p.1 p.2)) hij).trans hq.symm)

include D in
private theorem expandedUnaryStripSlice_surjective : Surjective (expandedUnaryStripSlice d) := by
  intro z
  by_cases h : z ∈ range (P).embed
  · obtain ⟨w,rfl⟩ := h
    obtain ⟨⟨s,t⟩, ht, hst⟩ := (unaryFullStripChart_bijOn d).surjOn w.property
    refine ⟨(stripParameter s, ⟨t, ht⟩), ?_⟩
    rw [expandedUnaryStripSlice_finite D d]
    exact congrArg (P).embed (Subtype.ext hst)
  · rw [(P).range_embed, mem_compl_iff, not_not] at h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp h
    refine ⟨(endAxis i, endTime i t), ?_⟩
    rw [expandedUnaryStripSlice_end D d, endTime_endTime]
    rfl

include D d in
/-- The actual unary expansion and actual native compactified square are
homeomorphic. The forward map is jointly continuous in the marks. -/
def expandedUnaryStripHomeomorph : Square ≃ₜ closedDisc := by
  let f := Equiv.ofBijective (expandedUnaryStripSlice d)
    ⟨expandedUnaryStripSlice_injective D d, expandedUnaryStripSlice_surjective D d⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := f) (expandedUnaryStripSlice d).continuous

@[simp] theorem expandedUnaryStripHomeomorph_apply (q : Square) :
    expandedUnaryStripHomeomorph D d q = expandedUnaryStripSlice d q := by
  unfold expandedUnaryStripHomeomorph
  rfl

end JainFirst.Floer.UnaryStrip
