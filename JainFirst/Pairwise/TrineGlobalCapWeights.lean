module

public import JainFirst.Pairwise.TrineGlobalCaps
public import JainFirst.Floer.SignedSquareRepeatedLabel

/-! Equality of the actual coefficients of the two literal strips on either
common circle, obtained from their common cap. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option autoImplicit false
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)

variable {K : Type} [Field K]

/-- Pull back the constructed native evaluation along the actual common cap. -/
def globalArcCapEvaluation (lambda : Fin 3 → Kˣ) (other : Bool) :
    PolygonClass (TopCat.disk.{0} 2) capDiskLabels →ₗ[ℤ] Additive Kˣ :=
  let F : PolygonClass (TopCat.disk.{0} 2) capDiskLabels ⟶
      PolygonClass (TopCat.of TrineProduct) nativeLabels :=
    PolygonClass.map (X := TopCat.disk.{0} 2) (Y := TopCat.of TrineProduct)
      capDiskLabels nativeLabels (globalCapDiskMap other) id (globalCapDiskMap_labels other)
  (nativePolygonEvaluation lambda).comp F.hom

/-- Its restriction to either labelled disk is the usual relative pullback. -/
theorem globalArcCapEvaluation_disc (lambda : Fin 3 → Kˣ) (other b : Bool)
    (z : ↥((TopPair.ofSubset capDiskBoundary).singularHomology Zₘ 2)) :
    globalArcCapEvaluation lambda other (PolygonClass.disc capDiskLabels b z)=
      ((TopPair.ofSubset capDiskBoundary).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (globalCapPairMap other b) 2
          (nativeRelativeBackground lambda b))).hom z := by
  have hd := ConcreteCategory.congr_hom (PolygonClass.map_disc capDiskLabels nativeLabels
    (globalCapDiskMap other) id (globalCapDiskMap_labels other) b) z
  change nativePolygonEvaluation lambda
    (PolygonClass.map capDiskLabels nativeLabels (globalCapDiskMap other) id
      (globalCapDiskMap_labels other) (PolygonClass.disc capDiskLabels b z))=_
  rw [← ModuleCat.comp_apply,hd,ModuleCat.comp_apply,nativePolygonEvaluation_disc]
  rw [TopPair.singularKronecker_naturality,nativeRelativeBackground_kronecker]
  rfl

/-- Both source labels restrict to the same actual relative coefficient class. -/
theorem globalArcCapEvaluation_disc_common (lambda : Fin 3 → Kˣ) (other b : Bool)
    (z : ↥((TopPair.ofSubset capDiskBoundary).singularHomology Zₘ 2)) :
    globalArcCapEvaluation lambda other (PolygonClass.disc capDiskLabels b z)=
      ((TopPair.ofSubset capDiskBoundary).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (globalCapPairMap other false) 2
          (nativeRelativeBackground lambda false))).hom z := by
  rw [globalArcCapEvaluation_disc]
  cases b
  · rfl
  · rw [globalCap_relativeBackground_eq]

/-- The two source strips have equal coefficient evaluations. Their difference
is closed, and the common ordinary relative cocycle vanishes on the cap boundary. -/
theorem globalArcCapEvaluation_eq (lambda : Fin 3 → Kˣ) (other : Bool)
    (ε : ℝ) (hε : 0<ε) :
    globalArcCapEvaluation lambda other (globalArcCapClass true ε hε)=
      globalArcCapEvaluation lambda other (globalArcCapClass false ε hε) := by
  exact signedSquare_evaluation_eq_of_common_relative_class
    capDiskBoundary
    (StripCompactness.exactAt_one_of_simplyConnected (X := TopCat.disk.{0} 2)
      (globalArcCapSource false ε hε (0,0)))
    (TopPair.singularCohomologyMap (globalCapPairMap other false) 2
      (nativeRelativeBackground lambda false))
    (globalArcCapEvaluation lambda other)
    (globalArcCapEvaluation_disc_common lambda other)
    (globalArcCapSource true ε hε) (globalArcCapSource false ε hε)
    (globalArcCapSource_mem true ε hε) (globalArcCapSource_mem false ε hε)
    (globalArcCapSource_start true ε hε) (globalArcCapSource_finish true ε hε)

/-- The two literal global Floer strips on either common circle have equal
actual native coefficients. No separate identification of an annulus class is required. -/
theorem globalArcWeight_pair_eq (lambda : Fin 3 → Kˣ) (other : Bool)
    (ε : ℝ) (hε : 0<ε) :
    globalArcWeight lambda other true ε hε=globalArcWeight lambda other false ε hε := by
  have h := globalArcCapEvaluation_eq lambda other ε hε
  change nativePolygonEvaluation lambda
    (PolygonClass.map capDiskLabels nativeLabels (globalCapDiskMap other) id
      (globalCapDiskMap_labels other) (globalArcCapClass true ε hε))=
      nativePolygonEvaluation lambda
        (PolygonClass.map capDiskLabels nativeLabels (globalCapDiskMap other) id
          (globalCapDiskMap_labels other) (globalArcCapClass false ε hε)) at h
  rw [globalArcCapClass_image,globalArcCapClass_image] at h
  exact congrArg Additive.toMul h

/-- The unmarked coefficient sum of the two displayed strips vanishes in characteristic two. -/
theorem globalArcWeight_pair_sum [CharP K 2] (lambda : Fin 3 → Kˣ) (other : Bool)
    (ε : ℝ) (hε : 0<ε) :
    (globalArcWeight lambda other false ε hε : K)+
      (globalArcWeight lambda other true ε hε : K)=0 := by
  rw [globalArcWeight_pair_eq]
  exact CharTwo.add_self_eq_zero _

/-- Winding selects precisely one of the two displayed strips, with its actual coefficient. -/
theorem globalArcWeight_marked_pair_sum (lambda : Fin 3 → Kˣ) (other : Bool)
    (ε : ℝ) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi))
      (BoundaryWindingParity.semicirclePoint (2*Real.pi) b)) :
    (if globalArcOddMark false ε hε reference then
        (globalArcWeight lambda other false ε hε : K) else 0)+
      (if globalArcOddMark true ε hε reference then
        (globalArcWeight lambda other true ε hε : K) else 0)=
          (globalArcWeight lambda other false ε hε : K) := by
  rw [globalArcWeight_pair_eq,globalArcOddMark_opposite]
  cases globalArcOddMark true ε hε reference <;> simp

end JainFirst.Pairwise.TrineAmbient
