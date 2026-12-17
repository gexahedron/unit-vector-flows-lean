module

public import JainFirst.Pairwise.PlaneHandleIncomingTopology
public import JainFirst.Pairwise.OpenCoverHomologyComparison
public import TauCeti.Topology.Homotopy.Contractible

/-! # Homology of the actual incoming circle map

The literal incoming-circle map into the equatorial region induces an
isomorphism on integral singular homology. The open-cover comparison uses
its actual restrictions: one map between contractible spaces and two
constant-planar-parameter sections of explicit products.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Any given map between contractible spaces can be used as the forward
map of a homotopy equivalence. -/
def traceContractibleMapEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) : X ≃ₕ Y where
  toFun := f
  invFun := ContinuousMap.const Y (Classical.choice (inferInstance : Nonempty X))
  left_inv := ContinuousMap.homotopic_of_contractibleSpace _ _
  right_inv := ContinuousMap.homotopic_of_contractibleSpace _ _

/-- Passing between a subset and the same subset inside a larger subspace. -/
def traceSubsetHomeomorph {X : Type*} [TopologicalSpace X]
    (S T : Set X) (h : S ⊆ T) : S ≃ₜ {p : T | p.val ∈ S} where
  toFun p := ⟨⟨p.val, h p.property⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def traceEquatorialLocal {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (traceEquatorialRegion hR hsmall) :=
  {p | p.val ∈ traceCoverLocal hR hsmall}

def traceEquatorialExterior {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (traceEquatorialRegion hR hsmall) :=
  {p | p.val ∈ traceCoverEquator hR}

def traceIncomingLocalMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    C(traceIncomingLocalArc hR hsmall hq, traceCoverLocal hR hsmall) where
  toFun c := ⟨traceIncomingCircle hR hsmall hq c.val, c.property⟩
  continuous_toFun := ((traceIncomingCircle hR hsmall hq).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- The actual local restriction is a homotopy equivalence. -/
def traceIncomingLocalEquiv {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    traceIncomingLocalArc hR hsmall hq ≃ₕ traceCoverLocal hR hsmall := by
  let := traceIncomingLocalArc_contractible hR hsmall hq
  let := traceCoverLocal_contractible hR hsmall
  exact traceContractibleMapEquiv (traceIncomingLocalMap hR hsmall hq)

def traceIncomingEquatorialLocalEquiv {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    traceIncomingLocalArc hR hsmall hq ≃ₕ traceEquatorialLocal hR hsmall :=
  (traceIncomingLocalEquiv hR hsmall hq).trans
    (traceSubsetHomeomorph (traceCoverLocal hR hsmall) (traceEquatorialRegion hR hsmall)
      subset_union_left).toHomotopyEquiv

def traceIncomingEquatorialExteriorEquiv {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (_hq : 5 * R < q) :
    traceExteriorCircle ≃ₕ traceEquatorialExterior hR hsmall :=
  (traceEquatorExteriorSectionEquiv hR hsmall q).trans
    (traceSubsetHomeomorph (traceCoverEquator hR) (traceEquatorialRegion hR hsmall)
      subset_union_right).toHomotopyEquiv

def traceIncomingEquatorialOverlapEquiv {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    ↥((traceIncomingLocalArc hR hsmall hq : Set Circle) ∩ traceExteriorCircle) ≃ₕ
      ↥(traceEquatorialLocal hR hsmall ∩ traceEquatorialExterior hR hsmall) :=
  (traceIncomingOverlapHomeomorph hR hsmall hq).toHomotopyEquiv.trans
    ((traceEquatorOverlapSectionEquiv hR hsmall q).trans
      (traceSubsetHomeomorph (traceCoverLocal hR hsmall ∩ traceCoverEquator hR)
        (traceEquatorialRegion hR hsmall)
        (inter_subset_left.trans subset_union_left)).toHomotopyEquiv)

/-- The actual incoming map induces an isomorphism in every degree.
All geometric hypotheses have been discharged for the explicit surface. -/
theorem traceIncomingReducedMap_isIso_homology {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (n : ℕ) :
    IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingReducedMap hR hsmall hq))) Zₘ n) := by
  let f : TopCat.of Circle ⟶ TopCat.of (traceEquatorialRegion hR hsmall) :=
    TopCat.ofHom (traceIncomingReducedMap hR hsmall hq)
  have hfU : MapsTo f (traceIncomingLocalArc hR hsmall hq)
      (traceEquatorialLocal hR hsmall) := fun _ h => h
  have hfE : MapsTo f traceExteriorCircle (traceEquatorialExterior hR hsmall) :=
    fun c h => (traceIncomingCircle_mem_exterior_iff hR hsmall hq c).mpr h
  apply OpenCoverHomologyComparison.isIso_homologyMap_of_cover_homotopyEquivs
    (traceIncomingLocalArc hR hsmall hq).isOpen traceExteriorCircle.isOpen
    (traceIncomingCircle_cover hR hsmall hq)
    ((traceCoverLocal_isOpen hR hsmall).preimage continuous_subtype_val)
    ((traceCoverEquator_isOpen hR).preimage continuous_subtype_val)
    (show traceEquatorialLocal hR hsmall ∪ traceEquatorialExterior hR hsmall = univ from
      eq_univ_of_forall (fun p => p.property))
    f hfU hfE (traceIncomingEquatorialLocalEquiv hR hsmall hq)
    (traceIncomingEquatorialExteriorEquiv hR hsmall hq)
    (traceIncomingEquatorialOverlapEquiv hR hsmall hq) ?_ ?_ ?_ n
  all_goals
    apply ContinuousMap.ext
    intro c
    rfl

/-- In particular, every integral first-homology class in the equatorial
region comes from its actual incoming circle. -/
theorem traceIncomingReducedMap_homologyOne_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingReducedMap hR hsmall hq))) Zₘ 1) := by
  let := traceIncomingReducedMap_isIso_homology hR hsmall hq 1
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

end JainFirst.Pairwise.GraphTrace
