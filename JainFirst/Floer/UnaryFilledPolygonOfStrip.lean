module

public import JainFirst.Floer.UnaryStripOfFilledPolygon
public import JainFirst.Floer.UnaryStripExpandedHomeomorph
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripOfFilledPolygon
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling

/-! A genuine native strip fills the actual expanded marked unary disc. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

variable (d : PolygonDomain 1) (v : Strip D input output)

local notation "P" => explicitPolygonExpansion (polygonData D d)
local notation "Q" => expandedUnaryStripHomeomorph D d

/-- The genuine native strip values on the original expanded unary disc. -/
def filledPolygonMapOfStrip : C(closedDisc, M) :=
  v.map.comp ⟨(Q).symm, (Q).symm.continuous⟩

private theorem strictChordInterval_dense :
    Dense {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1} := by
  intro t
  rw [closure_subtype]
  have hImage : Subtype.val '' {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1} = Ioo (0 : ℝ) 1 := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hs
      exact ⟨⟨s,Ioo_subset_Icc_self hs⟩,hs,rfl⟩
  rw [hImage, closure_Ioo zero_ne_one]
  exact t.property

/-- The filled map reads exactly the physical inverse chart on the punctured source. -/
theorem filledPolygonMapOfStrip_embed (w : d.surface) :
    filledPolygonMapOfStrip d v ((P).embed w) = unaryPolygonMap d v w := by
  obtain ⟨⟨s,t⟩, ht, he⟩ := (unaryFullStripChart_bijOn d).surjOn w.property
  let t' : ChordInterval := ⟨t,ht⟩
  have hΦ : (Q) (stripParameter s,t') = (P).embed w := by
    rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_finite D d]
    exact congrArg (P).embed (Subtype.ext he)
  rw [filledPolygonMapOfStrip, ContinuousMap.comp_apply, ← hΦ]
  change v.map ((Q).symm ((Q) (stripParameter s,t'))) = _
  rw [Homeomorph.symm_apply_apply]
  change v.map (stripParameter s,t') = stripMap v.map (unaryStripCoordinate d w)
  rw [← he, unaryStripCoordinate_chart d ht, stripMap,
    show chordParameter t = t' from projIcc_of_mem zero_le_one ht]

variable (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)

/-- The native filled unary polygon, using the supplied actual marked data
and its actual explicit expansion. -/
def filledPolygonOfStrip : FilledPolygon P (unarySideSets L₀ L₁) (unaryEndPaths input output) where
  solution := polygonOfStrip d v
  map := filledPolygonMapOfStrip d v
  map_eq := filledPolygonMapOfStrip_embed d v
  map_side := by
    intro i t
    let f : C(ChordInterval,M) :=
      (filledPolygonMapOfStrip d v).comp (boundaryInclusion.comp ((P).sideArc i))
    have hC : IsClosed (unarySideSets L₀ L₁ i) := by
      fin_cases i
      · exact hL₁
      · exact hL₀
    apply closure_minimal (s := {t : ChordInterval | (t : ℝ) ∈ Ioo 0 1}) _
      (hC.preimage f.continuous) (strictChordInterval_dense t)
    intro r hr
    obtain ⟨z,hz,he⟩ := exists_embed_eq_of_sideArc_open (P) i r hr
    change f r ∈ unarySideSets L₀ L₁ i
    dsimp only [f, ContinuousMap.comp_apply]
    rw [← he, filledPolygonMapOfStrip_embed d v]
    exact (polygonOfStrip d v).onSide i hz
  map_end := by
    intro i t
    change filledPolygonMapOfStrip d v ((P).endBoundary i t) =
      unaryEndPaths input output i (if i = 0 then chordParameter (1 - (t : ℝ)) else t)
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left (show (0 : Fin 2) = 0 from rfl)]
      have hx : (Q) (chordStart, reflectedChordParameter t) = (P).endBoundary 0 t := by
        rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_output D d,
          reflectedChordParameter_involutive]
      rw [← hx, filledPolygonMapOfStrip, ContinuousMap.comp_apply]
      change v.map ((Q).symm ((Q) (chordStart, reflectedChordParameter t))) = _
      rw [Homeomorph.symm_apply_apply]
      have hRef : chordParameter (1 - (t : ℝ)) = reflectedChordParameter t :=
        projIcc_of_mem zero_le_one (reflectedChordParameter t).property
      rw [hRef]
      exact v.atOutput (reflectedChordParameter t)
    · rw [Fin.eq_one_of_ne_zero i hi, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      have hx : (Q) (chordFinish, t) = (P).endBoundary 1 t := by
        rw [expandedUnaryStripHomeomorph_apply, expandedUnaryStripSlice_input D d]
      rw [← hx, filledPolygonMapOfStrip, ContinuousMap.comp_apply]
      change v.map ((Q).symm ((Q) (chordFinish, t))) = _
      rw [Homeomorph.symm_apply_apply]
      exact v.atInput t

/-- Going around the actual filled-source conversion returns the original
compactified native strip pointwise. -/
theorem stripOfFilledPolygon_filledPolygonOfStrip_map :
    (stripOfFilledPolygon (filledPolygonOfStrip d v hL₀ hL₁)).map = v.map := by
  apply ContinuousMap.ext
  intro p
  change v.map ((Q).symm (expandedUnaryStripSlice d p)) = v.map p
  rw [← expandedUnaryStripHomeomorph_apply D d, Homeomorph.symm_apply_apply]

end JainFirst.Floer.UnaryStrip
