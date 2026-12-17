module

public import JainFirst.Pairwise.TrineGlobalWinding
public import JainFirst.Pairwise.NativeCircleIdentification
public import JainFirst.Pairwise.NativeCommonCircleCoefficients
public import JainFirst.Floer.Cards.PolygonRepeatedLabel
public import JainFirst.Floer.StripQuotientClass

/-! The four global strips factor through the boundaries of the actual common
circle caps. The source disk retains two separate boundary labels. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTrineWeights NativeTorusWeights NativeCircleIdentification

set_option backward.isDefEq.respectTransparency false
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- The actual boundary subset of the standard two-dimensional disk. -/
abbrev capDiskBoundary : Set (TopCat.disk.{0} 2) := Set.range (TopCat.diskBoundaryInclusion 2)

/-- The same boundary circle with the two original labels retained. -/
abbrev capDiskLabels (_ : Bool) : Set (TopCat.disk.{0} 2) := capDiskBoundary

/-- The common cap map associated to either clean intersection circle. -/
def globalCapDiskMap (other : Bool) : TopCat.disk.{0} 2 ⟶ TopCat.of TrineProduct :=
  TopPair.Hom.fst (commonCircleCapPairMap (!other))

/-- The common cap takes its boundary to each of the two native boundary spaces. -/
theorem globalCapDiskMap_labels (other b : Bool) :
    MapsTo (globalCapDiskMap other) (capDiskLabels b) (nativeLabels b) := by
  cases b
  · exact TopPair.mapsTo_range_map_of_hom (commonCircleCapPairMap (!other))
  · exact TopPair.mapsTo_range_map_of_hom (commonCircleTorusCapPairMap (!other))

/-- The common cap with either one of its native boundary labels. -/
def globalCapPairMap (other b : Bool) :
    TopPair.ofSubset capDiskBoundary ⟶ nativeLabelPair b :=
  TopPair.ofSubsetMap (globalCapDiskMap other) (globalCapDiskMap_labels other b)

/-- The original common cap, with either of its two boundary labels. -/
def originalGlobalCapPairMap (other : Bool) :
    (b : Bool) → (diskBoundaryPair.{0} 2 ⟶ nativeLabelPair b)
  | false => commonCircleCapPairMap (!other)
  | true => commonCircleTorusCapPairMap (!other)

/-- Its ordinary pair map is the original common-circle cap after identifying
the boundary sphere with its image in the disk. -/
theorem globalCapPairMap_eq (other b : Bool) :
    globalCapPairMap other b = (TopPair.isoOfSubsetRange (diskBoundaryPair.{0} 2)).inv ≫
      originalGlobalCapPairMap other b := by
  apply TopPair.hom_ext_of_fst
  rw [globalCapPairMap,TopPair.ofSubsetMap_fst,TopPair.Hom.fst_comp,
    TopPair.isoOfSubsetRange_inv_fst]
  erw [Category.id_comp]
  cases b <;> rfl

/-- The two relative coefficient classes pull back to one class on the same cap. -/
theorem globalCap_relativeBackground_eq {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (other : Bool) :
    TopPair.singularCohomologyMap (globalCapPairMap other false) 2
        (nativeRelativeBackground lambda false) =
      TopPair.singularCohomologyMap (globalCapPairMap other true) 2
        (nativeRelativeBackground lambda true) := by
  rw [globalCapPairMap_eq,globalCapPairMap_eq]
  simp only [TopPair.singularCohomologyMap_comp_apply,originalGlobalCapPairMap]
  exact congrArg
    (TopPair.singularCohomologyMap (TopPair.isoOfSubsetRange (diskBoundaryPair.{0} 2)).inv 2)
    (nativeCommonCircle_relativeBackground_eq lambda (!other))

/-- The actual inclusion of the oriented circle into the cap disk. -/
def capCircleInclusion : C(Circle,TopCat.disk.{0} 2) :=
  (TopCat.diskBoundaryInclusion 2).hom.comp sphereOneIsoCircleUnlifted.inv.hom

/-- The literal strip, pulled back to the boundary of the common cap. -/
def globalArcCapSource (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    C(ChordInterval × ChordInterval,TopCat.disk.{0} 2) :=
  capCircleInclusion.comp
    ⟨fun z ↦ Circle.exp (-(flatArc negative ε hε z).1),
      Circle.exp.continuous.comp (flatArc negative ε hε).continuous.fst.neg⟩

theorem globalArcCapSource_mem (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    globalArcCapSource negative ε hε z ∈ capDiskBoundary :=
  ⟨_,rfl⟩

/-- Each displayed global strip is exactly the image of its cap-source strip. -/
theorem globalArcCapSource_image (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (globalCapDiskMap other).hom.comp (globalArcCapSource negative ε hε) =
      globalArcMap other negative ε hε := by
  ext z : 1
  have h := commonCircleCapPairMap_boundary (!other)
    (sphereOneIsoCircleUnlifted.inv (Circle.exp (-(flatArc negative ε hε z).1)))
  have hv := congrArg Subtype.val h
  rw [TopCat.inv_hom_id_apply] at hv
  change (globalCapDiskMap other) (globalArcCapSource negative ε hε z)=_
  rw [show (globalCapDiskMap other) (globalArcCapSource negative ε hε z)=
    (commonCircleBoundary (!other) (Circle.exp (-(flatArc negative ε hε z).1))).val from hv]
  cases other
  · simp only [Bool.not_false]
    rw [commonCircleBoundary_true_eq_chart,neg_neg]
    rfl
  · simp only [Bool.not_true]
    rw [commonCircleBoundary_false_eq_other_chart,neg_neg]
    rfl

theorem globalArcCapSource_start (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (t : ChordInterval) :
    globalArcCapSource negative ε hε (0,t)=
      globalArcCapSource false ε hε (0,t) := by
  change capCircleInclusion (Circle.exp (-(flatArc negative ε hε (chordStart,t)).1))=
    capCircleInclusion (Circle.exp (-(flatArc false ε hε (chordStart,t)).1))
  rw [flatArc_start,flatArc_start]

private theorem circle_exp_neg_arcEnd (negative : Bool) :
    Circle.exp (-arcEnd negative)=Circle.exp (-Real.pi) := by
  cases negative
  · rfl
  · change Circle.exp (-(-Real.pi))=Circle.exp (-Real.pi)
    rw [neg_neg]
    have h := Circle.periodic_exp (-Real.pi)
    convert h using 1; congr 1; ring

theorem globalArcCapSource_finish (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (t : ChordInterval) :
    globalArcCapSource negative ε hε (1,t)=
      globalArcCapSource false ε hε (1,t) := by
  change capCircleInclusion (Circle.exp (-(flatArc negative ε hε (chordFinish,t)).1))=
    capCircleInclusion (Circle.exp (-(flatArc false ε hε (chordFinish,t)).1))
  rw [flatArc_finish,flatArc_finish]
  rw [circle_exp_neg_arcEnd,circle_exp_neg_arcEnd]

/-- The integral labelled class of the literal strip on the cap boundary. -/
def globalArcCapClass (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    PolygonClass (TopCat.disk.{0} 2) capDiskLabels :=
  signedSquareClass capDiskLabels false true (globalArcCapSource negative ε hε)
    (fun s ↦ globalArcCapSource_mem negative ε hε (s,0))
    (fun s ↦ globalArcCapSource_mem negative ε hε (s,1))

/-- Its pushforward is the actual labelled polygon class of the global Floer strip. -/
theorem globalArcCapClass_image (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    PolygonClass.map capDiskLabels nativeLabels (globalCapDiskMap other) id
      (globalCapDiskMap_labels other) (globalArcCapClass negative ε hε) =
        (labelledGlobalArcStrip other negative ε hε).polygonClass := by
  unfold globalArcCapClass
  erw [signedSquareClass_map,Strip.polygonClass_eq_signedSquareClass]
  congr 1
  exact globalArcCapSource_image other negative ε hε

end JainFirst.Pairwise.TrineAmbient
