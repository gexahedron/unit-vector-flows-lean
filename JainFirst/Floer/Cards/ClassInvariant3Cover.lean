module

public import JainFirst.Floer.Cards.ClassInvariant3Collars
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A compact core and closed end collars

The actual end neighborhoods leave a compact core in the punctured disc. Its expanded
image and the closed square collars cover the compactified disc. Distinct limiting end
intervals have distinct points, including their endpoints.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

/-- An actual polygon datum has a compact core, and every remaining source point lies
in one of its closed end charts. -/
theorem PolygonData.exists_compact_core (D : PolygonData d form) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧
      ∀ z : d.surface, (z : ℂ) ∈ K ∨ ∃ i, ∃ w : ℝ × ℝ,
        w ∈ endHalfStrip (decide (i = 0)) ∧ (D.endChart i).toFun w = z := by
  choose ε hε hsub using fun i ↦
    Metric.mem_nhdsWithin_iff.mp (D.endChart i).neighborhood
  let K : Set ℂ := closedDisc \ ⋃ i, ball (d.puncture i) (ε i)
  have hclosed : IsClosed K := isClosed_closedBall.sdiff (isOpen_iUnion fun _ ↦ isOpen_ball)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed sdiff_subset
  have hsurface : K ⊆ d.surface := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hz.2 (mem_iUnion.mpr ⟨i, mem_ball_self (hε i)⟩)
  refine ⟨K, hK, hsurface, ?_⟩
  intro z
  by_cases hz : (z : ℂ) ∈ K
  · exact Or.inl hz
  · right
    have hb : (z : ℂ) ∈ ⋃ i, ball (d.puncture i) (ε i) := by
      by_contra hn
      exact hz ⟨z.property.1, hn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨w, hw, heq⟩ := hsub i ⟨hi, z.property⟩
    exact ⟨i, w, hw, heq⟩

namespace PolygonExpansion

/-- All labelled end intervals are jointly injectively parametrized. -/
theorem endBoundary_injective (P : PolygonExpansion D) :
    Injective (fun p : Fin (n + 1) × ChordInterval ↦ P.endBoundary p.1 p.2) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ heq
  let α := P.beginAngle i + (P.endAngle i - P.beginAngle i) * (t : ℝ)
  let β := P.beginAngle j + (P.endAngle j - P.beginAngle j) * (u : ℝ)
  have hα : α ∈ Icc (P.beginAngle i) (P.endAngle i) := by
    constructor <;> dsimp [α] <;> nlinarith [(P.angleRange i).2.1,
      t.property.1, t.property.2]
  have hβ : β ∈ Icc (P.beginAngle j) (P.endAngle j) := by
    constructor <;> dsimp [β] <;> nlinarith [(P.angleRange j).2.1,
      u.property.1, u.property.2]
  have hexp : Circle.exp α = Circle.exp β := by
    apply Subtype.ext
    exact congrArg (fun z : closedDisc ↦ (z : ℂ)) heq
  have hab := Circle.exp_injOn_Ico (a := (0 : ℝ)) (b := 2 * Real.pi) (by simp)
    ⟨(P.angleRange i).1.trans hα.1, hα.2.trans_lt (P.angleRange i).2.2⟩
    ⟨(P.angleRange j).1.trans hβ.1, hβ.2.trans_lt (P.angleRange j).2.2⟩ hexp
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hh := P.ordered i j h
      linarith [hα.2, hβ.1]
    · exact h
    · have hh := P.ordered j i h
      linarith [hβ.2, hα.1]
  subst j
  apply Prod.ext
  · rfl
  apply Subtype.ext
  dsimp [α, β] at hab
  nlinarith [(P.angleRange i).2.1]

/-- No limiting end point, including either endpoint, belongs to the embedded source. -/
theorem endBoundary_not_mem_range (P : PolygonExpansion D) (i : Fin (n + 1))
    (t : ChordInterval) : P.endBoundary i t ∉ range P.embed := by
  rw [P.range_embed]
  exact fun h ↦ h (mem_iUnion.mpr ⟨i, ⟨t, rfl⟩⟩)

/-- Every actual closed end-chart point is represented in the corresponding square collar. -/
theorem mem_range_endCollar_of_mem_endHalfStrip (P : PolygonExpansion D)
    (i : Fin (n + 1)) {w : ℝ × ℝ} (hw : w ∈ endHalfStrip (decide (i = 0))) :
    P.embed ⟨(D.endChart i).toFun w, (D.endChart i).mapsTo_surface hw⟩ ∈
      range (P.endCollar i) := by
  let s : ℝ := if i = 0 then -w.1 else w.1
  have hs : 0 ≤ s := by
    by_cases hi : i = 0
    · simpa [s, endHalfStrip, hi] using hw.1
    · simpa [s, endHalfStrip, hi] using hw.1
  let t : ChordInterval := if i = 0 then reflectedChordParameter ⟨w.2, hw.2⟩
    else ⟨w.2, hw.2⟩
  let x : ChordInterval := ⟨Real.exp (-s), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  have hx : x ≠ 0 := fun h ↦ Real.exp_ne_zero (-s) (congrArg Subtype.val h)
  refine ⟨(x, t), ?_⟩
  rw [P.endCollar_of_ne i hx t]
  congr 1
  apply Subtype.ext
  simp only [x, Real.log_exp, neg_neg]
  by_cases hi : i = 0
  · dsimp [StripLikeEnd.positivePoint, s, t, reflectedChordParameter]
    simp only [hi, ↓reduceIte, neg_neg]
    congr 1
    apply Prod.ext
    · rfl
    · ring
  · simp [StripLikeEnd.positivePoint, s, t, hi]

end PolygonExpansion

end JainFirst.Floer
