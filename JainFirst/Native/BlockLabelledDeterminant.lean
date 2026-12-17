module

public import JainFirst.Native.BlockTangentDeterminant
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.Floer.PolygonWinding
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeLineWinding
import all TauCeti.Topology.VectorBundle.EulerClass

/-! Integral evaluation of the two native boundary sections in the common determinant line. -/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex MonoidalCategory Set TauCeti
open JainFirst.Floer JainFirst.TiltedTorus JainFirst.Unconditional.Polygon.Index

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "M" => (Fin 3 → UnitSphere)
local notation "A" => TopCat.of M
local notation "L[" t "]" => stripLabels (vertexTorus t) trine
local notation "K" => roundDeterminantCore (Fin 3)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "C" => TopPair.singularChainComplex blockDeterminantPair Zₘ

local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local instance : ∀ p : M, Module ℝ ((K).Fiber p) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance : ∀ p : M, IsScalarTower ℝ ℂ ((K).Fiber p) :=
  fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance : VectorBundle ℝ ℂ (K).Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The two labelled section maps use the same squared determinant bundle. -/
@[expose] def blockLabelDeterminant (t : ℝ) (j : Bool) :
    TopPair.ofSubset (X := A) (L[t] j) ⟶ blockDeterminantPair :=
  match j with
  | false => blockLowerDeterminantPairMap t
  | true => blockUpperDeterminantPairMap

@[simp] theorem blockLabelDeterminant_false (t : ℝ) :
    blockLabelDeterminant t false = blockLowerDeterminantPairMap t := rfl

@[simp] theorem blockLabelDeterminant_true (t : ℝ) :
    blockLabelDeterminant t true = blockUpperDeterminantPairMap := rfl

private theorem blockLabelDeterminant_proj (t : ℝ) (j : Bool) (x : M) :
    (TopPair.Hom.fst (blockLabelDeterminant t j) x).proj = x := by
  cases j
  · exact blockLowerDeterminantPairMap_proj t x
  · exact blockUpperDeterminantPairMap_proj x

private def blockLabelSectionValue (t : ℝ) (j : Bool) (x : M) : (K).Fiber x :=
  (TopPair.Hom.fst (blockLabelDeterminant t j) x).2

private theorem blockLabelDeterminant_eq_section (t : ℝ) (j : Bool) (x : M) :
    TopPair.Hom.fst (blockLabelDeterminant t j) x =
      (⟨x, blockLabelSectionValue t j x⟩ : (K).TotalSpace) :=
  TotalSpace.ext (blockLabelDeterminant_proj t j x) (heq_of_eq rfl)

private theorem continuous_blockLabelSection (t : ℝ) (j : Bool) :
    Continuous (fun x ↦ (⟨x, blockLabelSectionValue t j x⟩ : (K).TotalSpace)) :=
  (TopPair.Hom.fst (blockLabelDeterminant t j)).hom.continuous.congr
    (blockLabelDeterminant_eq_section t j)

private def blockDeterminantZero : A ⟶ blockDeterminantPair.fst := zeroSectionHom ℂ (K).Fiber

private def blockLabelHomotopy (t : ℝ) (j : Bool) :
    TopCat.Homotopy blockDeterminantZero (TopPair.Hom.fst (blockLabelDeterminant t j)) := by
  let e : A ⟶ blockDeterminantPair.fst :=
    TopCat.ofHom ⟨_, continuous_blockLabelSection t j⟩
  have he : e = TopPair.Hom.fst (blockLabelDeterminant t j) :=
    TopCat.ext fun x => (blockLabelDeterminant_eq_section t j x).symm
  rw [← he]
  exact zeroSectionHomotopy (continuous_blockLabelSection t j)

private def blockLabelBoundaryHomotopy (t : ℝ) (j : Bool) :
    TopCat.Homotopy
      (TopCat.ofHom (ContinuousMap.subtypeVal (L[t] j)) ≫ blockDeterminantZero)
      (TopPair.Hom.snd (blockLabelDeterminant t j) ≫ blockDeterminantPair.map) where
  toFun x := blockLabelHomotopy t j (x.1, x.2.val)
  continuous_toFun := (blockLabelHomotopy t j).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := (blockLabelHomotopy t j).apply_zero x.val
  map_one_left x := ((blockLabelHomotopy t j).apply_one x.val).trans
    (TopPair.Hom.w_apply (blockLabelDeterminant t j) x).symm

private theorem blockLabelBoundaryHomotopy_h (t : ℝ) (j : Bool) :
    (TopCat.ofHom (ContinuousMap.subtypeVal (L[t] j)) ▷ TopCat.I) ≫
        (blockLabelHomotopy t j).h = (blockLabelBoundaryHomotopy t j).h := by
  apply TopCat.ext
  intro x
  rfl

private abbrev blockWindingThomClass := complexLineWindingThomClass (E := (K).Fiber)

private def blockWindingCocycle : ((C).linearYonedaObj ℤ Zₘ).cycles 2 :=
  (((C).linearYonedaObj ℤ Zₘ).moduleCat_homologyπ_surjective 2 blockWindingThomClass).choose

private theorem blockWindingCocycle_class :
    ((C).linearYonedaObj ℤ Zₘ).homologyπ 2 blockWindingCocycle = blockWindingThomClass :=
  (((C).linearYonedaObj ℤ Zₘ).moduleCat_homologyπ_surjective 2 blockWindingThomClass).choose_spec

/-- The determinant winding of a native signed class uses both literal tangent sections. -/
def blockDeterminantMaslov (t : ℝ) : Native.BlockG.StripRelativeClass t →+ ℤ :=
  (polygonWindingOnClasses (X := A) (P := blockDeterminantPair) L[t] blockDeterminantZero
    (fun j ↦ TopPair.Hom.snd (blockLabelDeterminant t j))
    (blockLabelBoundaryHomotopy t) blockWindingCocycle).toAddMonoidHom

/-- On each ordinary relative summand, the signed evaluation is the winding pairing of the
corresponding native tangent determinant section. -/
theorem blockDeterminantMaslov_disc (t : ℝ) (j : Bool) (B : DiscClass (L[t] j)) :
    blockDeterminantMaslov t (PolygonClass.disc (X := A) L[t] j B) =
      complexLineSectionWinding (blockLabelDeterminant t j) B := by
  have h := polygonWindingOnClasses_disc (P := blockDeterminantPair) (X := A) L[t]
    blockDeterminantZero (fun k ↦ TopPair.Hom.snd (blockLabelDeterminant t k))
    (blockLabelBoundaryHomotopy t) blockWindingCocycle j (blockLabelDeterminant t j)
    (blockLabelHomotopy t j) (blockLabelBoundaryHomotopy_h t j) B
  change blockDeterminantMaslov t (PolygonClass.disc (X := A) L[t] j B) = _ at h
  rw [h, blockWindingCocycle_class, complexLineSectionWinding, ModuleCat.comp_apply,
    complexLineThomWinding]

end JainFirst.Native.Slice.Block
