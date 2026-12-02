module

public import JainFirst.PaperFaithful.ClassesGeometry
public import JainFirst.Pairwise.NativeGraphBackground
public import JainFirst.Floer.Cards.PolygonMapDisc
import JainFirst.Pairwise.GraphEndpoint
import JainFirst.Pairwise.NativeTrinePeriods
import JainFirst.EquatorTorusDisc
import all JainFirst.PaperFaithful.ClassesGeometry
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.AntidiagonalCounts
import all JainFirst.EquatorDisc

/-!
# One integral Maslov evaluation for the decorated graph labels

The sum of the native graph degrees, doubled, restricts to the prescribed
Maslov index on the vertex, edge and torus disc classes. Relabelling the two
torus copies retains their common disc evaluation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeTrineWeights JainFirst.Pairwise.NativeTorusWeights
open scoped BigOperators

namespace JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)

local notation "X₀" => TopCat.of (Ambient E)
local notation "L" => V2.decoratedLabels G

private def stageLabel : Option V2.Label → Option (Finset E)
  | some .vertex => none
  | some .edge => some Finset.univ
  | some .torus | none => some ∅

omit [Fintype V] in
private theorem stageLabel_support (a : Option V2.Label) :
    L a = labels G (stageLabel a) := by
  cases a with
  | none => exact (V4.potential_torus_support G).trans edgeStage_empty.symm
  | some a =>
    cases a with
    | vertex => exact PaperFaithful.sourceSupport G .vertex
    | edge => exact (PaperFaithful.sourceSupport G .edge).trans edgeStage_univ.symm
    | torus => exact (PaperFaithful.sourceSupport G .torus).trans edgeStage_empty.symm

omit [Fintype V] in
private theorem stageLabel_mapsTo (a : Option V2.Label) :
    MapsTo (𝟙 X₀) (L a) (labels G (stageLabel a)) :=
  fun _ h ↦ stageLabel_support G a ▸ h

/-- The common Maslov homomorphism on the signed polygon classes of the actual graph labels. -/
def graphPolygonMaslov : PolygonClass X₀ L →+ ℤ where
  toFun B := 2 * ∑ e, polygonDegrees G (PaperFaithful.incidentEnumeration G hc)
    (PolygonClass.map L (labels G) (𝟙 X₀) stageLabel (stageLabel_mapsTo G) B) e
  map_zero' := by simp
  map_add' B C := by simp [Finset.sum_add_distrib, mul_add]

omit [Fintype V] in
/-- The common evaluation is even on every signed class, including classes with open ends. -/
theorem graphPolygonMaslov_mod_two (B : PolygonClass X₀ L) :
    (graphPolygonMaslov G hc B : ZMod 2) = 0 := by
  unfold graphPolygonMaslov
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul, Int.cast_ofNat,
    show (2 : ZMod 2) = 0 from rfl, zero_mul]

private theorem vertexMaslov_eq_two_sum_degrees (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (B : DiscClass G.vertexConstraint) :
    V4.vertexMaslov G φ B = 2 * ∑ e, vertexDegrees G φ B e := by
  classical
  have hproj (v : V) : V4.vertexProjection G φ v = vertexPairProjection G φ v := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    rfl
  have hnumbered (v : V) (i : Fin 3) : vertexDartDegree G φ (φ v i).val B =
      nativeTrineDoubleDegrees (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i := by
    have key : ∀ (w : V) (_ : w = v) (hw : G.vertex (φ v i).val = w),
        nativeTrineDoubleDegrees
          (TopPair.singularHomologyMap (vertexPairProjection G φ w) Zₘ 2 B)
          ((φ w).symm ⟨(φ v i).val, hw⟩) =
        nativeTrineDoubleDegrees (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i := by
      intro w hwv hw
      subst w
      rw [show (⟨(φ v i).val, hw⟩ : G.Incident v) = φ v i from rfl, Equiv.symm_apply_apply]
    exact key _ (φ v i).property rfl
  have hsum : (∑ e, vertexDegrees G φ B e) =
      ∑ v, ∑ i : Fin 3, vertexDartDegree G φ (φ v i).val B := by
    change (∑ e, (vertexDartDegree G φ (e, false) B + vertexDartDegree G φ (e, true) B)) = _
    have hdarts : (∑ d : Dart E, vertexDartDegree G φ d B) =
        ∑ e, (vertexDartDegree G φ (e, false) B + vertexDartDegree G φ (e, true) B) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun e _ ↦ (Fintype.sum_bool _).trans (add_comm _ _)
    rw [← hdarts, ← (Equiv.sigmaFiberEquiv G.vertex).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun v _ ↦
      ((φ v).sum_comp (fun d : G.Incident v ↦ vertexDartDegree G φ d.val B)).symm
  unfold V4.vertexMaslov
  simp only [hsum, hnumbered, Finset.mul_sum, hproj]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum]
  exact maslov_eq_doubleDegree_sum _

private def supportMap {S T : Set (Ambient E)} (h : S = T) :
    TopPair.ofSubset (X := X₀) S ⟶ TopPair.ofSubset (X := X₀) T :=
  TopPair.ofSubsetMap (𝟙 X₀) (fun _ hx ↦ h ▸ hx)

private theorem edgeMaslov_eq_two_sum_degrees (B : DiscClass (Graph.edgeConstraint E)) :
    V4.edgeMaslov B = 2 * ∑ e, stageDegrees (Finset.univ : Finset E)
      (TopPair.singularHomologyMap (supportMap edgeStage_univ.symm) Zₘ 2 B) e := by
  classical
  unfold V4.edgeMaslov
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  let stage : Finset E := Finset.univ
  have hm : V4.edgeProjection e ≫ antidiagonalCoordinates ≫ antidiagonalPairToOffDiagonal =
      supportMap edgeStage_univ.symm ≫ stageDiagonalPairMap stage e (Finset.mem_univ e) := by
    apply TopPair.hom_ext_of_fst
    rfl
  change antidiagonalMaslov _ = 2 * (stageDegrees stage _ e)
  unfold antidiagonalMaslov
  rw [antidiagonalRelativeMaslov_eq_degree_mul, antidiagonalSecondHomologyIso_hom]
  have h := ConcreteCategory.congr_hom (congrArg (fun f ↦
    TopPair.singularHomologyMap f Zₘ 2 ≫ diagonalRelativeDegree) hm) B
  simp only [TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply] at h
  rw [ConcreteCategory.comp_apply, h]
  let C := TopPair.singularHomologyMap (supportMap edgeStage_univ.symm) Zₘ 2 B
  change _ = 2 * ((if he : e ∈ stage then (2 : ℤ) • (stageDiagonalDegree stage e he).hom else
    (stagePoleDegree stage e he false false).hom + (stagePoleDegree stage e he false true).hom +
    (stagePoleDegree stage e he true false).hom + (stagePoleDegree stage e he true true).hom) C)
  rw [dite_eq_left (Finset.mem_univ e), LinearMap.smul_apply, zsmul_eq_mul]
  change 4 * stageDiagonalDegree stage e (Finset.mem_univ e) C = _
  ring

private theorem torusMaslov_eq_two_sum_degrees (B : DiscClass (cliffordTorus (Dart E))) :
    V3.torusMaslov (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds B =
      2 * ∑ e, stageDegrees (∅ : Finset E)
        (TopPair.singularHomologyMap (supportMap edgeStage_empty.symm) Zₘ 2 B) e := by
  classical
  let stage : Finset E := ∅
  let f := supportMap (E := E) edgeStage_empty.symm
  let proj (d : Dart E) := V3.torusProjection PaperFaithful.torusCoordinates
    V3.TorusCoordinates_holds d
  have hdeg (e : E) (b k : Bool) :
      hemisphereDegree k (TopPair.singularHomologyMap (proj (e,b)) Zₘ 2 B) =
        stagePoleDegree stage e (Finset.notMem_empty e) b k (TopPair.singularHomologyMap f Zₘ 2 B) := by
    have hm : proj (e,b) ≫ hemisphereDiagonalMap k =
        f ≫ stagePolePairMap stage e (Finset.notMem_empty e) b k := by
      apply TopPair.hom_ext_of_fst
      apply TopCat.ext
      intro p
      apply Prod.ext
      · cases k <;> rfl
      · exact OnePoint.homeomorphSphere.apply_symm_apply (p (e,b))
    have h := ConcreteCategory.congr_hom (congrArg (fun g ↦
      TopPair.singularHomologyMap g Zₘ 2 ≫ diagonalRelativeDegree) hm) B
    simpa only [hemisphereDegree, stagePoleDegree, TopPair.singularHomologyMap_comp,
      ConcreteCategory.comp_apply] using h
  unfold V3.torusMaslov
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool, equatorRelativeMaslov_eq_hemisphereDegrees,
    equatorRelativeMaslov_eq_hemisphereDegrees]
  change 2 * (_ + _) + 2 * (_ + _) = 2 * (stageDegrees stage _ e)
  simp only [proj] at hdeg
  rw [hdeg, hdeg, hdeg, hdeg]
  let C := TopPair.singularHomologyMap f Zₘ 2 B
  change _ = 2 * ((if he : e ∈ stage then (2 : ℤ) • (stageDiagonalDegree stage e he).hom else
    (stagePoleDegree stage e he false false).hom + (stagePoleDegree stage e he false true).hom +
    (stagePoleDegree stage e he true false).hom + (stagePoleDegree stage e he true true).hom) C)
  rw [dite_eq_right (Finset.notMem_empty e)]
  simp only [LinearMap.add_apply]
  ring

/-- The common evaluation gives the existing Maslov function on the literal disc classes. -/
theorem graphPolygonMaslov_disc (a : Option V2.Label) (B : DiscClass (L a)) :
    graphPolygonMaslov G hc (PolygonClass.disc (X := X₀) L a B) =
      PaperFaithful.decoratedMaslov G hc a B := by
  have hmap := ConcreteCategory.congr_hom
    (PolygonClass.map_disc (X := X₀) (Y := X₀) L (labels G) (𝟙 X₀)
      stageLabel (stageLabel_mapsTo G) a) B
  simp only [ConcreteCategory.comp_apply] at hmap
  change 2 * ∑ e, polygonDegrees G (PaperFaithful.incidentEnumeration G hc)
    (PolygonClass.map L (labels G) (𝟙 X₀) stageLabel (stageLabel_mapsTo G)
      (PolygonClass.disc (X := X₀) L a B)) e = _
  rw [hmap, polygonDegrees_disc]
  cases a with
  | none => exact (torusMaslov_eq_two_sum_degrees B).symm
  | some a =>
    cases a with
    | vertex =>
      let f : vertexPair G ⟶ vertexPair G :=
        PolygonClass.labelPairMap L (labels G) (𝟙 X₀) stageLabel (stageLabel_mapsTo G) (some .vertex)
      change (2 * ∑ e, vertexDegrees G (PaperFaithful.incidentEnumeration G hc)
        ((TopPair.singularHomologyMap f Zₘ 2) B) e) = _
      have h : f = 𝟙 (vertexPair G) := by
        apply TopPair.hom_ext_of_fst
        rfl
      rw [h, TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      exact (vertexMaslov_eq_two_sum_degrees G (PaperFaithful.incidentEnumeration G hc) B).symm
    | edge => exact (edgeMaslov_eq_two_sum_degrees B).symm
    | torus => exact (torusMaslov_eq_two_sum_degrees B).symm

end JainFirst.Unconditional.Polygon.Index
