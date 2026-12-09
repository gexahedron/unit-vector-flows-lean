module

public import JainFirst.Pairwise.PlaneHandleIncomingHomology
public import JainFirst.Pairwise.EdgeTraceLift

/-! # The actual incoming torus and the lifted equatorial region

The open-cover comparison persists after taking a product with the orbit
circle. The explicit ambient lift then identifies that product with the
corresponding subset of the native sphere product. Thus the resulting
homology statement concerns the literal incoming torus map.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- A product with a restriction on its first coordinate. -/
def traceSubtypeProduct {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (S : Set X) : (S × Z) ≃ₜ {p : X × Z | p.1 ∈ S} where
  toFun p := ⟨(p.1.val, p.2), p.1.property⟩
  invFun p := (⟨p.val.1, p.property⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An equivalence on a subset gives the corresponding equivalence after
adjoining an unchanged circle coordinate. -/
def traceCircleProductEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (e : S ≃ₕ T) :
    {p : X × Circle | p.1 ∈ S} ≃ₕ {p : Y × Circle | p.1 ∈ T} :=
  (traceSubtypeProduct (Z := Circle) S).symm.toHomotopyEquiv.trans
    ((e.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans
      (traceSubtypeProduct (Z := Circle) T).toHomotopyEquiv)

/-- The incoming torus in the explicit circle-product coordinates. -/
def traceIncomingTorusMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    C(Circle × Circle, traceEquatorialRegion hR hsmall × Circle) where
  toFun p := (traceIncomingReducedMap hR hsmall hq p.1, p.2)
  continuous_toFun := by fun_prop

/-- The actual map from the incoming torus is a homology isomorphism before
attaching the two polar pieces. This uses product homotopy equivalences on
the open cover, without a Künneth theorem. -/
theorem traceIncomingTorusMap_isIso_homology {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (n : ℕ) :
    IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingTorusMap hR hsmall hq))) Zₘ n) := by
  let f : TopCat.of (Circle × Circle) ⟶
      TopCat.of (traceEquatorialRegion hR hsmall × Circle) :=
    TopCat.ofHom (traceIncomingTorusMap hR hsmall hq)
  let U : Set (Circle × Circle) := Prod.fst ⁻¹' traceIncomingLocalArc hR hsmall hq
  let E : Set (Circle × Circle) := Prod.fst ⁻¹' traceExteriorCircle
  let U' : Set (traceEquatorialRegion hR hsmall × Circle) :=
    Prod.fst ⁻¹' traceEquatorialLocal hR hsmall
  let E' : Set (traceEquatorialRegion hR hsmall × Circle) :=
    Prod.fst ⁻¹' traceEquatorialExterior hR hsmall
  have hfU : MapsTo f U U' := fun _ h => h
  have hfE : MapsTo f E E' :=
    fun p h => (traceIncomingCircle_mem_exterior_iff hR hsmall hq p.1).mpr h
  have hUE : U ∪ E = univ := by
    change Prod.fst ⁻¹' (traceIncomingLocalArc hR hsmall hq : Set Circle) ∪
      Prod.fst ⁻¹' (traceExteriorCircle : Set Circle) = univ
    rw [← preimage_union, traceIncomingCircle_cover hR hsmall hq, preimage_univ]
  have hUE' : U' ∪ E' = univ := by
    apply eq_univ_of_forall
    intro p
    exact p.1.property
  apply OpenCoverHomologyComparison.isIso_homologyMap_of_cover_homotopyEquivs
    ((traceIncomingLocalArc hR hsmall hq).isOpen.preimage continuous_fst)
    (traceExteriorCircle.isOpen.preimage continuous_fst) hUE
    (((traceCoverLocal_isOpen hR hsmall).preimage continuous_subtype_val).preimage continuous_fst)
    (((traceCoverEquator_isOpen hR).preimage continuous_subtype_val).preimage continuous_fst) hUE'
    f hfU hfE
    (traceCircleProductEquiv (traceIncomingEquatorialLocalEquiv hR hsmall hq))
    (traceCircleProductEquiv (traceIncomingEquatorialExteriorEquiv hR hsmall hq))
    (traceCircleProductEquiv (traceIncomingEquatorialOverlapEquiv hR hsmall hq)) ?_ ?_ ?_ n
  all_goals
    apply ContinuousMap.ext
    intro p
    rfl

/-- The native ambient lift of the equatorial region. -/
def traceEquatorialLiftMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceEquatorialRegion hR hsmall × Circle, ℂ × (UnitSphere × UnitSphere)) where
  toFun := EdgeCircleLift.traceLift (fun p : traceEquatorialRegion hR hsmall => p.val.val)
  continuous_toFun :=
    (EdgeCircleLift.isEmbedding_traceLift (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).continuous

theorem traceEquatorialLiftMap_isEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsEmbedding (traceEquatorialLiftMap hR hsmall) :=
  EdgeCircleLift.isEmbedding_traceLift (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

/-- The actual subset of the ambient product before the polar pieces are added. -/
def traceNativeEquatorialRegion {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (ℂ × (UnitSphere × UnitSphere)) := range (traceEquatorialLiftMap hR hsmall)

def traceEquatorialLiftHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (traceEquatorialRegion hR hsmall × Circle) ≃ₜ traceNativeEquatorialRegion hR hsmall :=
  (traceEquatorialLiftMap_isEmbedding hR hsmall).toHomeomorph

/-- The literal incoming torus mapped into the native equatorial region. -/
def traceIncomingNativeTorusMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : C(Circle × Circle, traceNativeEquatorialRegion hR hsmall) :=
  (traceEquatorialLiftHomeomorph hR hsmall).toHomotopyEquiv.toFun.comp
    (traceIncomingTorusMap hR hsmall hq)

@[simp] theorem traceIncomingNativeTorusMap_apply {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (p : Circle × Circle) :
    (traceIncomingNativeTorusMap hR hsmall hq p).val =
      (horizontalPlanarArc R (-1) horizontalTraceRotation q,
        (EdgeCircleLift.lift (surgeryEquator p.1) p.2 : UnitSphere × UnitSphere)) := rfl

/-- The incoming torus induces an isomorphism on the integral homology of
the actual native equatorial region. -/
theorem traceIncomingNativeTorusMap_isIso_homology {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (n : ℕ) :
    IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingNativeTorusMap hR hsmall hq))) Zₘ n) := by
  let := traceIncomingTorusMap_isIso_homology hR hsmall hq n
  let := (traceEquatorialLiftHomeomorph hR hsmall).toHomotopyEquiv.isIso_homologyMap Zₘ n
  have he : TopCat.ofHom (traceIncomingNativeTorusMap hR hsmall hq) =
      TopCat.ofHom (traceIncomingTorusMap hR hsmall hq) ≫
        TopCat.ofHom (traceEquatorialLiftHomeomorph hR hsmall).toHomotopyEquiv.toFun := rfl
  rw [he, Functor.map_comp, SSet.homologyMap_comp]
  infer_instance

theorem traceIncomingNativeTorusMap_homologyOne_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingNativeTorusMap hR hsmall hq))) Zₘ 1) := by
  let := traceIncomingNativeTorusMap_isIso_homology hR hsmall hq 1
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

end JainFirst.Pairwise.GraphTrace
