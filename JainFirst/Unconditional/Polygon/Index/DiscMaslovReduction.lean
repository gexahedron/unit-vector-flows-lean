module

public import JainFirst.Floer.V3.Cards.NormalizationWinding
public import JainFirst.Floer.V2.GraphCountConstruction
public import JainFirst.Floer.Disc
import JainFirst.Floer.V4.Cards.Generators2Branes
import JainFirst.TrineBoundaryHomology
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations

/-!
# Comparing integral evaluations on graph disc classes

Both vertex and edge relative classes lift to absolute classes after doubling.
An equality on the two torus decorations therefore determines the relative
evaluations on every label.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open JainFirst.Floer

namespace JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
private abbrev integralHomology (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  (SSet.chainComplex (TopCat.toSSet.obj X) Zₘ).homology n

local notation "H₁" X => integralHomology 1 X
local notation "H₂" X => integralHomology 2 X

private theorem homologyOne_double_eq_zero {X : TopCat.{0}} [PathConnectedSpace X]
    (p : X) (hπ : ∀ u : FundamentalGroup X p, u * u = 1)
    (b : H₁ X) : b + b = 0 := by
  let e := HurewiczOne.hurewiczHomologyAddEquiv (X := X) p
  obtain ⟨a, ha⟩ := e.surjective b
  obtain ⟨u, hu⟩ := Group.Abelianization.surjective_of _ (Additive.toMul a)
  have hadd : a + a = 0 := by
    apply Additive.toMul.injective
    change Additive.toMul a * Additive.toMul a = 1
    have h := congrArg
      (Group.Abelianization.of : FundamentalGroup X p →* _) (hπ u)
    simpa only [map_mul, map_one, hu] using h
  rw [← ha, ← e.map_add, hadd, e.map_zero]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

include φ in
private theorem vertex_homologyOne_double_eq_zero
    (b : H₁ (TopCat.of G.vertexConstraint)) : b + b = 0 := by
  let e := (V4.isEmbedding_vertexBraneParam G φ).toHomeomorph.trans
    (Homeomorph.setCongr (V4.range_vertexBraneParam G φ))
  let p : G.vertexConstraint := e (fun _ ↦ roundTrineBoundary 1)
  let : PathConnectedSpace (TopCat.of G.vertexConstraint) := e.pathConnectedSpace
  apply homologyOne_double_eq_zero p _ b
  intro u
  let eπ := e.symm.toHomotopyEquiv.fundamentalGroupMulEquiv p
  let eProd := FundamentalGroup.piMulEquiv (e.symm p)
  apply (eπ.trans eProd).injective
  rw [map_mul, map_one]
  funext v
  let t := e.symm p v
  let e₁ := trineHomeomorphRealProjectiveThree.toHomotopyEquiv.fundamentalGroupMulEquiv t
  let e₂ :=
    RealProjectiveSpace.fundamentalGroupMulEquivAt 3 (by decide)
      (trineHomeomorphRealProjectiveThree t)
  let w := (eπ.trans eProd) u v
  change w * w = 1
  apply (e₁.trans e₂).injective
  rw [map_mul, map_one]
  exact Int.units_mul_self _

omit [Fintype V] in
private theorem edge_homologyOne_zero : IsZero (H₁ (TopCat.of (Graph.edgeConstraint E))) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let e := (V4.isEmbedding_edgeBraneParam (E := E)).toHomeomorph.trans
    (Homeomorph.setCongr (V4.range_edgeBraneParam (E := E)))
  let : PathConnectedSpace (TopCat.of (Graph.edgeConstraint E)) := e.pathConnectedSpace
  let p : Graph.edgeConstraint E := e (fun _ ↦ (roundTrineBoundary 1).val.1)
  let eπ := (e.symm.toHomotopyEquiv.fundamentalGroupMulEquiv p).trans
    (FundamentalGroup.piMulEquiv (e.symm p))
  let : Subsingleton (FundamentalGroup (Graph.edgeConstraint E) p) :=
    eπ.injective.subsingleton
  let : Subsingleton (Group.Abelianization (FundamentalGroup (Graph.edgeConstraint E) p)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj (TopCat.of (Graph.edgeConstraint E))).homology 1)
  let := (HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of (Graph.edgeConstraint E)) p).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private theorem disc_absolute_apply {X : TopCat.{0}} {ι : Type} (L : ι → Set X)
    (j : ι) (A : H₂ X) :
    PolygonClass.disc (X := X) L j ((TopPair.ofSubset (L j)).singularHomologyπ Zₘ 2 A) =
      PolygonClass.absolute (X := X) L A :=
  ConcreteCategory.congr_hom (V3.polygonClass_disc_absolute L j) A

/-- Agreement on absolute classes determines an integral relative evaluation
on any label whose first integral homology is killed by two. -/
private theorem disc_eval_eq_of_homologyOne_double_eq_zero
    {X : TopCat.{0}} {ι : Type} (L : ι → Set X) (j : ι)
    (f g : PolygonClass X L →+ ℤ)
    (hAbs : ∀ A : H₂ X,
      f (PolygonClass.absolute (X := X) L A) = g (PolygonClass.absolute (X := X) L A))
    (hTwo : ∀ b : H₁ (TopCat.of (L j)), b + b = 0)
    (B : DiscClass (L j)) :
    f (PolygonClass.disc (X := X) L j B) = g (PolygonClass.disc (X := X) L j B) := by
  let P := TopPair.ofSubset (L j)
  let δ := (P.singularHomologyδ Zₘ 2 1).hom
  have hd : δ (B + B) = 0 := by
    rw [map_add]
    exact hTwo (δ B)
  obtain ⟨A, hA⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (P.singularHomology_exact_relative Zₘ 2 1) (B + B) hd
  have h := hAbs A
  rw [← disc_absolute_apply L j A, hA] at h
  change f ((PolygonClass.disc (X := X) L j).hom (B + B)) =
    g ((PolygonClass.disc (X := X) L j).hom (B + B)) at h
  simp only [map_add] at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa only [two_mul] using h)

local notation "Xₐ" => TopCat.of (Dart E → UnitSphere)
local notation "L" => V2.decoratedLabels G

include φ in
/-- To compare two integral evaluations on the actual decorated graph discs,
it suffices to compare them on the two torus decorations. -/
theorem disc_eval_eq_of_torus
    (f g : PolygonClass Xₐ L →+ ℤ)
    (hTorus : ∀ (a : Option V2.Label), V2.decoration a = .torus → ∀ B : DiscClass (L a),
      f (PolygonClass.disc (X := Xₐ) L a B) = g (PolygonClass.disc (X := Xₐ) L a B))
    (a : Option V2.Label) (B : DiscClass (L a)) :
    f (PolygonClass.disc (X := Xₐ) L a B) = g (PolygonClass.disc (X := Xₐ) L a B) := by
  have hAbs (A : H₂ Xₐ) :
      f (PolygonClass.absolute (X := Xₐ) L A) = g (PolygonClass.absolute (X := Xₐ) L A) := by
    rw [← disc_absolute_apply (X := Xₐ) L none A]
    exact hTorus none rfl _
  cases a with
  | none => exact hTorus none rfl B
  | some a =>
    cases a with
    | torus => exact hTorus (some .torus) rfl B
    | vertex =>
      exact disc_eval_eq_of_homologyOne_double_eq_zero (X := Xₐ) L (some .vertex) f g hAbs
        (vertex_homologyOne_double_eq_zero G φ) B
    | edge =>
      refine disc_eval_eq_of_homologyOne_double_eq_zero (X := Xₐ) L (some .edge) f g hAbs ?_ B
      change ∀ b : H₁ (TopCat.of (Graph.edgeConstraint E)), b + b = 0
      let : Subsingleton (H₁ (TopCat.of (Graph.edgeConstraint E))) :=
        ModuleCat.subsingleton_of_isZero (edge_homologyOne_zero (E := E))
      intro b
      exact Subsingleton.elim _ _

end JainFirst.Unconditional.Polygon.Index
