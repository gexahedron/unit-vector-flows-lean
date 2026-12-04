module

public import JainFirst.Pairwise.TrineHeightCriticalDiscClasses
public import JainFirst.HamiltonianBubbleTransport
import all JainFirst.Pairwise.TrineHeightCriticalDiscClasses
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Floer.Disc

/-!
# Original marked equator discs in the native height coordinates

The original nested target and the three-factor round target are related by
the existing triangle-coordinate diffeomorphism.  These maps act on the
entire actual holomorphic disc, retain every marked point, commute with the
same source automorphism, and therefore descend to the original marked
reparametrization quotients.  Their full integral class map is the existing
`trineNativeEquatorClassEquiv`.

No selection of hemisphere representatives replaces the original moduli.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTorus

open Floer Floer.V4 TrineAmbient Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 1

local notation "T₃" => cliffordTorus (Fin 3)
local notation "J₃" => potentialProductStructure (Fin 3)
local notation "J₀" => triangleProductStructure
local notation "φ" => Native.BlockG.triangleCoordinates

/-- The actual inverse coordinate map preserves every equator condition. -/
theorem mapsToRound : MapsTo (φ).symm globalEquators T₃ := by
  intro p hp i
  change (p.1 : Vec3) 2 = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0 at hp
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

/-- The forward coordinate map preserves those same three equator conditions. -/
theorem mapsToNested : MapsTo φ T₃ globalEquators := by
  intro p hp
  exact ⟨hp 0, hp 1, hp 2⟩

/-- The inverse physical coordinates intertwine the two prescribed round structures. -/
theorem pullbackRound :
    SmoothAlmostComplexStructure.pullback (φ).symm J₃ = J₀ := by
  rw [← Native.BlockG.pullback_triangleProductStructure,
    ← SmoothAlmostComplexStructure.pullback_trans,
    Diffeomorph.symm_trans_self, SmoothAlmostComplexStructure.pullback_refl]

/-- Read the identical physical point in the original three-factor torus. -/
def roundPoint (p : globalEquators) : T₃ :=
  ⟨(φ).symm p.val, mapsToRound p.property⟩

/-- Reassociate the original physical torus point into the nested target. -/
def nestedPoint (p : T₃) : globalEquators :=
  ⟨φ p.val, mapsToNested p.property⟩

/-- The boundary coordinate equivalence is the actual ambient diffeomorphism. -/
def boundaryEquiv : globalEquators ≃ T₃ where
  toFun := roundPoint
  invFun := nestedPoint
  left_inv p := Subtype.ext ((φ).apply_symm_apply p.val)
  right_inv p := Subtype.ext ((φ).symm_apply_apply p.val)

/-- Transport the entire original holomorphic disc by the actual inverse
coordinate diffeomorphism, with unchanged source. -/
def roundDisc (u : HolomorphicDisc triangleModel globalEquators J₀) :
    HolomorphicDisc (sphereProductModel (Fin 3)) T₃ J₃ :=
  ⟨u.val.mapDiffeomorph (φ).symm mapsToRound,
    Disc.isHolomorphic_mapDiffeomorph (φ).symm mapsToRound
      (pullbackRound.symm ▸ u.property)⟩

/-- The inverse disc transport is the same actual coordinate regrouping. -/
def nestedDisc (u : HolomorphicDisc (sphereProductModel (Fin 3)) T₃ J₃) :
    HolomorphicDisc triangleModel globalEquators J₀ :=
  ⟨u.val.mapDiffeomorph φ mapsToNested,
    Disc.isHolomorphic_mapDiffeomorph φ mapsToNested
      (Native.BlockG.pullback_triangleProductStructure.symm ▸ u.property)⟩

@[simp] theorem roundDisc_apply
    (u : HolomorphicDisc triangleModel globalEquators J₀) (z : ℂ) :
    (roundDisc u).val z = (φ).symm (u.val z) := rfl

@[simp] theorem nestedDisc_apply
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T₃ J₃) (z : ℂ) :
    (nestedDisc u).val z = φ (u.val z) := rfl

/-- Original integral classes are mapped by the previously constructed
relative-pair isomorphism, with their original orientation. -/
theorem roundDisc_class (u : HolomorphicDisc triangleModel globalEquators J₀) :
    (roundDisc u).val.relClass = trineNativeEquatorClassEquiv u.val.relClass := by
  have hp : (roundDisc u).val.pairMap = u.val.pairMap ≫ trineEquatorRoundPair :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

theorem nestedDisc_class
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T₃ J₃) :
    (nestedDisc u).val.relClass = trineNativeEquatorClassEquiv.symm u.val.relClass := by
  have hp : (nestedDisc u).val.pairMap = u.val.pairMap ≫ trineEquatorNestedPair :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- Every marked point is retained on the same source disc. -/
def roundMarked {k : ℕ} {B : DiscClass globalEquators}
    (u : MarkedDisc J₀ k B) :
    MarkedDisc J₃ k (trineNativeEquatorClassEquiv B) where
  map := roundDisc u.map
  class_eq := by rw [roundDisc_class, u.class_eq]
  mark := u.mark

/-- The inverse marked transport retains the original class and marks. -/
def nestedMarked {k : ℕ} {B : DiscClass globalEquators}
    (u : MarkedDisc J₃ k (trineNativeEquatorClassEquiv B)) :
    MarkedDisc J₀ k B where
  map := nestedDisc u.map
  class_eq := by rw [nestedDisc_class, u.class_eq, LinearEquiv.symm_apply_apply]
  mark := u.mark

/-- A source reparametrization remains the identical source reparametrization. -/
theorem roundMarked_reparametrized {k : ℕ} {B : DiscClass globalEquators}
    {u v : MarkedDisc J₀ k B} (h : u.Reparametrized v) :
    (roundMarked u).Reparametrized (roundMarked v) := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, fun z hz ↦ congrArg (φ).symm (hf hz), hm⟩

theorem nestedMarked_reparametrized {k : ℕ} {B : DiscClass globalEquators}
    {u v : MarkedDisc J₃ k (trineNativeEquatorClassEquiv B)}
    (h : u.Reparametrized v) :
    (nestedMarked u).Reparametrized (nestedMarked v) := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, fun z hz ↦ congrArg φ (hf hz), hm⟩

/-- Forward transport on the original classwise marked quotient. -/
def roundModuli {k : ℕ} {B : DiscClass globalEquators} :
    DiscModuli J₀ k B → DiscModuli J₃ k (trineNativeEquatorClassEquiv B) :=
  Quotient.map roundMarked (fun _ _ h ↦ roundMarked_reparametrized h)

/-- Inverse transport on the original classwise marked quotient. -/
def nestedModuli {k : ℕ} {B : DiscClass globalEquators} :
    DiscModuli J₃ k (trineNativeEquatorClassEquiv B) → DiscModuli J₀ k B :=
  Quotient.map nestedMarked (fun _ _ h ↦ nestedMarked_reparametrized h)

theorem nested_roundModuli {k : ℕ} {B : DiscClass globalEquators}
    (u : DiscModuli J₀ k B) : nestedModuli (roundModuli u) = u := by
  induction u using Quotient.inductionOn with
  | h u =>
    exact Quotient.sound ⟨DiscAutomorphism.refl,
      fun z _ ↦ (φ).apply_symm_apply (u.map.val z), fun _ ↦ rfl⟩

theorem round_nestedModuli {k : ℕ} {B : DiscClass globalEquators}
    (u : DiscModuli J₃ k (trineNativeEquatorClassEquiv B)) :
    roundModuli (nestedModuli u) = u := by
  induction u using Quotient.inductionOn with
  | h u =>
    exact Quotient.sound ⟨DiscAutomorphism.refl,
      fun z _ ↦ (φ).symm_apply_apply (u.map.val z), fun _ ↦ rfl⟩

/-- Equivalence of the complete original marked conformal quotients in
every integral relative class, with any number of boundary marks. -/
def moduliEquiv (k : ℕ) (B : DiscClass globalEquators) :
    DiscModuli J₀ k B ≃ DiscModuli J₃ k (trineNativeEquatorClassEquiv B) where
  toFun := roundModuli
  invFun := nestedModuli
  left_inv := nested_roundModuli
  right_inv := round_nestedModuli

/-- All actual marked evaluations commute with the physical coordinate map. -/
theorem eval_roundModuli {k : ℕ} {B : DiscClass globalEquators}
    (u : DiscModuli J₀ k B) (i : Fin k) :
    DiscModuli.eval i (roundModuli u) = roundPoint (DiscModuli.eval i u) := by
  induction u using Quotient.inductionOn
  rfl

theorem eval_nestedModuli {k : ℕ} {B : DiscClass globalEquators}
    (u : DiscModuli J₃ k (trineNativeEquatorClassEquiv B)) (i : Fin k) :
    DiscModuli.eval i (nestedModuli u) = nestedPoint (DiscModuli.eval i u) := by
  induction u using Quotient.inductionOn
  rfl

/-- The complete original classwise evaluation fibres correspond at the
same physical point; no regularity or cardinality premise is supplied. -/
def classFiberEquiv (B : DiscClass globalEquators) (p : globalEquators) :
    DiscEvaluationFiber J₀ B p ≃
      DiscEvaluationFiber J₃ (trineNativeEquatorClassEquiv B) (roundPoint p) where
  toFun u := ⟨roundModuli u.val, by rw [eval_roundModuli, u.property]⟩
  invFun u := ⟨nestedModuli u.val, by
    rw [eval_nestedModuli, u.property]
    exact boundaryEquiv.left_inv p⟩
  left_inv u := Subtype.ext (nested_roundModuli u.val)
  right_inv u := Subtype.ext (round_nestedModuli u.val)

end JainFirst.Pairwise.NativeHeightTorus
