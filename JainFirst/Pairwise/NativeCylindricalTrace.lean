module

public import JainFirst.Pairwise.NativeCylindricalTracePolar
public import JainFirst.Pairwise.NativeCircleReduction
public import JainFirst.Pairwise.NativePolarOverlap

/-! The closed carrier of the global cylindrical trace and its two genuine open pieces. -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "A" => (ℂ × (UnitSphere × UnitSphere))
local notation "B" => (heightDomain × Circle)
local notation "Γ" => (fun R => horizontalPlanarArc R 1 horizontalTraceRotation)

/-- The latitude of the second actual sphere, including at the poles. -/
def cylindricalTraceHeight (p : A) : ℝ := (p.2.2 : Vec3) 2

theorem continuous_cylindricalTraceHeight : Continuous cylindricalTraceHeight := by
  unfold cylindricalTraceHeight
  fun_prop

/-- The entire embedded reduced handle, with its independent circular fibre. -/
def nonpolarCylindricalTraceMap {R : ℝ} (hR : 0 < R) : planeHandle hR × Circle → A :=
  nativeSurfaceLift (Subtype.val : planeHandle hR → ℂ × B)

def nonpolarCylindricalTrace {R : ℝ} (hR : 0 < R) : Set A :=
  range (nonpolarCylindricalTraceMap hR)

/-- Both polar regions are ordinary sphere products, attached on a nonempty open overlap. -/
def cylindricalTrace {R : ℝ} (hR : 0 < R) : Set A :=
  nonpolarCylindricalTrace hR ∪
    (range (polarArc (Γ R)) ∩ {p | 1 / 2 < |cylindricalTraceHeight p|})

def cylindricalNonpolarAmbient : Opens A :=
  ⟨{p | |cylindricalTraceHeight p| < 1},
    isOpen_lt continuous_cylindricalTraceHeight.abs continuous_const⟩

theorem nonpolarCylindricalTraceMap_height {R : ℝ} (hR : 0 < R)
    (p : planeHandle hR × Circle) :
    cylindricalTraceHeight (nonpolarCylindricalTraceMap hR p) = -(p.1.val.2.1 : ℝ) := rfl

theorem nonpolarCylindricalTraceMap_nonpolar {R : ℝ} (hR : 0 < R)
    (p : planeHandle hR × Circle) :
    |cylindricalTraceHeight (nonpolarCylindricalTraceMap hR p)| < 1 := by
  rw [nonpolarCylindricalTraceMap_height, abs_neg]
  exact abs_lt.mpr p.1.val.2.1.property

private def nonpolarLiftInAmbient
    (p : ℂ × (B × Circle)) : cylindricalNonpolarAmbient :=
  ⟨nativeWholeLift p, by
    change |-(p.2.1.1 : ℝ)| < 1
    rw [abs_neg]
    exact abs_lt.mpr p.2.1.1.property⟩

private theorem nonpolarLiftInAmbient_isClosedEmbedding :
    IsClosedEmbedding nonpolarLiftInAmbient := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp nativeWholeLift_isSmoothEmbedding.isEmbedding, ?_⟩
  have hr : range nonpolarLiftInAmbient =
      {p : cylindricalNonpolarAmbient | (p.val.2.1 : Vec3) 2 + (p.val.2.2 : Vec3) 2 = 0} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      change (q.2.1.1 : ℝ) + -(q.2.1.1 : ℝ) = 0
      ring
    · intro hp
      change (p.val.2.1 : Vec3) 2 + (p.val.2.2 : Vec3) 2 = 0 at hp
      have hnp : |cylindricalTraceHeight p.val| < 1 := p.property
      have hh := abs_lt.mp hnp
      have hz : p.val.2 ∈ zeroLevelSet := by
        refine ⟨?_, hp⟩
        change -1 < (p.val.2.1 : Vec3) 2 ∧ (p.val.2.1 : Vec3) 2 < 1
        change -1 < (p.val.2.2 : Vec3) 2 ∧ (p.val.2.2 : Vec3) 2 < 1 at hh
        constructor <;> linarith
      obtain ⟨q, hq⟩ := nativeCircleBundle_range.symm ▸ hz
      exact ⟨(p.val.1, q), Subtype.ext (Prod.ext rfl hq)⟩
  rw [hr]
  exact isClosed_eq (by fun_prop) continuous_const

private def nonpolarCylindricalTraceCoordinates {R : ℝ} (hR : 0 < R)
    (p : planeHandle hR × Circle) : ℂ × (B × Circle) :=
  (p.1.val.1, (p.1.val.2, p.2))

private theorem nonpolarCylindricalTraceCoordinates_isClosedEmbedding {R : ℝ}
    (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsClosedEmbedding (nonpolarCylindricalTraceCoordinates hR) :=
  (Homeomorph.prodAssoc ℂ B Circle).isClosedEmbedding.comp
    ((isClosed_planeHandle hR hsmall).isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id)

theorem nonpolarCylindricalTraceMap_isEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : IsEmbedding (nonpolarCylindricalTraceMap hR) :=
  nativeWholeLift_isSmoothEmbedding.isEmbedding.comp
    (nonpolarCylindricalTraceCoordinates_isClosedEmbedding hR hsmall).isEmbedding

theorem isClosed_nonpolarCylindricalTrace_in_ambient {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    IsClosed {p : cylindricalNonpolarAmbient | p.val ∈ nonpolarCylindricalTrace hR} := by
  have hc := nonpolarLiftInAmbient_isClosedEmbedding.comp
    (nonpolarCylindricalTraceCoordinates_isClosedEmbedding hR hsmall)
  convert hc.isClosed_range using 1
  ext p
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, Subtype.ext hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, congrArg Subtype.val hq⟩

theorem polarArc_horizontal_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (polarArc (Γ R)) :=
  (horizontalPlanarArc_isClosedEmbedding hR 1 horizontalTraceRotation_ne_zero).prodMap
    (polarAntidiagonal_isLagrangianEmbedding.isSmoothEmbedding.contMDiff.continuous.isClosedEmbedding
      (fun _a _b h => congrArg Prod.snd h))

theorem polarArc_mem_nonpolarCylindricalTrace {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (q : ℝ) (b : UnitSphere)
    (hb : |(b : Vec3) 2| < 1) (hlarge : 1 / 4 < |(b : Vec3) 2|) :
    polarArc (Γ R) (q, b) ∈ nonpolarCylindricalTrace hR := by
  let c : Nonpolar := ⟨b, abs_lt.mp hb⟩
  let h := negHeight (height c)
  let v := longitude c
  have hb' : point (negHeight h) v = b := by
    have hn : negHeight h = height c := by apply Subtype.ext; simp [h, negHeight]
    rw [hn]
    exact congrArg Subtype.val (pointNonpolar_height_longitude c)
  have hh : 1 / 4 < |(h : ℝ)| := by simpa [h, height, negHeight, c] using hlarge
  have hm : (Γ R q, (h, -1)) ∈ planeHandle hR :=
    (mem_planeHandle_iff_meridian_of_height_large hR hsmall _ hh).mpr ⟨(q, h), rfl⟩
  refine ⟨(⟨(Γ R q, (h, -1)), hm⟩, v), ?_⟩
  change (Γ R q, nativeCircleBundle ((h, -1), v)) = polarArc (Γ R) (q, b)
  rw [nativeCircleBundle_antidiagonal_overlap, hb']
  rfl

theorem mem_cylindricalTrace_nonpolar_iff {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (p : A) (hp : |cylindricalTraceHeight p| < 1) :
    p ∈ cylindricalTrace hR ↔ p ∈ nonpolarCylindricalTrace hR := by
  constructor
  · rintro (hn | ⟨⟨⟨q, b⟩, rfl⟩, hl⟩)
    · exact hn
    · change |(b : Vec3) 2| < 1 at hp
      change 1 / 2 < |(b : Vec3) 2| at hl
      exact polarArc_mem_nonpolarCylindricalTrace hR hsmall q b hp (by linarith)
  · exact Or.inl

theorem mem_cylindricalTrace_high_iff {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (p : A) (hp : 1 / 2 < |cylindricalTraceHeight p|) :
    p ∈ cylindricalTrace hR ↔ p ∈ range (polarArc (Γ R)) := by
  constructor
  · rintro (⟨⟨a, v⟩, rfl⟩ | ⟨hc, _⟩)
    · have hh : 1 / 4 < |(a.val.2.1 : ℝ)| := by
        rw [nonpolarCylindricalTraceMap_height, abs_neg] at hp
        linarith
      obtain ⟨⟨q, h⟩, he⟩ :=
        (mem_planeHandle_iff_meridian_of_height_large hR hsmall a.val hh).mp a.property
      refine ⟨(q, point (negHeight h) v), ?_⟩
      change polarArc (Γ R) (q, point (negHeight h) v) =
        (a.val.1, nativeCircleBundle (a.val.2, v))
      rw [← he]
      exact polarArc_nonpolar_overlap (Γ R) q h v
    · exact hc
  · exact fun hc => Or.inr ⟨hc, hp⟩

theorem isClosed_cylindricalTrace {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : IsClosed (cylindricalTrace hR) := by
  rw [← isOpen_compl_iff]
  have he : (cylindricalTrace hR)ᶜ =
      (Subtype.val : cylindricalNonpolarAmbient → A) ''
        {p | p.val ∉ nonpolarCylindricalTrace hR} ∪
      ({p | 1 / 2 < |cylindricalTraceHeight p|} \ range (polarArc (Γ R))) := by
    ext p
    constructor
    · intro hp
      by_cases hn : |cylindricalTraceHeight p| < 1
      · exact Or.inl ⟨⟨p, hn⟩, fun h => hp ((mem_cylindricalTrace_nonpolar_iff hR hsmall p hn).mpr h), rfl⟩
      · have hh : 1 / 2 < |cylindricalTraceHeight p| := by linarith [le_of_not_gt hn]
        exact Or.inr ⟨hh, fun h => hp ((mem_cylindricalTrace_high_iff hR hsmall p hh).mpr h)⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨hh, hc⟩) hp
      · exact hq ((mem_cylindricalTrace_nonpolar_iff hR hsmall q.val q.property).mp hp)
      · exact hc ((mem_cylindricalTrace_high_iff hR hsmall p hh).mp hp)
  rw [he]
  exact (cylindricalNonpolarAmbient.isOpenEmbedding'.isOpenMap _
    (isClosed_nonpolarCylindricalTrace_in_ambient hR hsmall).isOpen_compl).union
    ((isOpen_lt continuous_const continuous_cylindricalTraceHeight.abs).sdiff
      (polarArc_horizontal_isClosedEmbedding hR).isClosed_range)

def nonpolarCylindricalTracePiece {R : ℝ} (hR : 0 < R)
    (p : planeHandle hR × Circle) : cylindricalTrace hR :=
  ⟨nonpolarCylindricalTraceMap hR p, Or.inl (mem_range_self p)⟩

theorem nonpolarCylindricalTracePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : IsOpenEmbedding (nonpolarCylindricalTracePiece hR) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    (nonpolarCylindricalTraceMap_isEmbedding hR hsmall), ?_⟩
  have he : range (nonpolarCylindricalTracePiece hR) =
      {p : cylindricalTrace hR | |cylindricalTraceHeight p.val| < 1} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact nonpolarCylindricalTraceMap_nonpolar hR q
    · intro hp
      obtain ⟨q, hq⟩ := (mem_cylindricalTrace_nonpolar_iff hR hsmall p.val hp).mp p.property
      exact ⟨q, Subtype.ext hq⟩
  rw [he]
  exact isOpen_lt (continuous_cylindricalTraceHeight.comp continuous_subtype_val).abs continuous_const

def polarCylindricalTraceSource : Opens (ℝ × UnitSphere) :=
  ⟨{p | 1 / 2 < |(p.2 : Vec3) 2|}, isOpen_lt continuous_const (by fun_prop)⟩

def polarCylindricalTracePiece {R : ℝ} (hR : 0 < R)
    (p : polarCylindricalTraceSource) : cylindricalTrace hR :=
  ⟨polarArc (Γ R) p.val, Or.inr ⟨mem_range_self p.val, p.property⟩⟩

theorem polarCylindricalTracePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : IsOpenEmbedding (polarCylindricalTracePiece hR) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    ((polarArc_horizontal_isClosedEmbedding hR).isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  have he : range (polarCylindricalTracePiece hR) =
      {p : cylindricalTrace hR | 1 / 2 < |cylindricalTraceHeight p.val|} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hp
      obtain ⟨q, hq⟩ := (mem_cylindricalTrace_high_iff hR hsmall p.val hp).mp p.property
      refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
      change 1 / 2 < |cylindricalTraceHeight (polarArc (Γ R) q)|
      rwa [hq]
  rw [he]
  exact isOpen_lt continuous_const (continuous_cylindricalTraceHeight.comp continuous_subtype_val).abs

theorem cylindricalTrace_piece_cover {R : ℝ} (hR : 0 < R) (p : cylindricalTrace hR) :
    (∃ q, nonpolarCylindricalTracePiece hR q = p) ∨
      ∃ q, polarCylindricalTracePiece hR q = p := by
  rcases p.property with ⟨q, hq⟩ | ⟨⟨q, hq⟩, hp⟩
  · exact Or.inl ⟨q, Subtype.ext hq⟩
  · exact Or.inr ⟨⟨q, by change 1 / 2 < |cylindricalTraceHeight (polarArc (Γ R) q)|; rwa [hq]⟩,
      Subtype.ext hq⟩

end JainFirst.Pairwise.GraphTrace
