module

public import JainFirst.Floer.GraphStageDiscGeometry
public import JainFirst.Floer.GraphStageDiscClass
public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.EquatorTorusHomology
import all JainFirst.Floer.GraphStageDiscProjection

/-!
# The single actual hemisphere of a minimal graph-stage disc

Every original product-round stage disc of total original degree one has
one unreplaced sphere coordinate carrying one hemisphere. The complete
original closed map is its Blaschke hemisphere with the actual constant
complement, and its full relative class is the prescribed graph insertion
class. The argument applies equivalently to physical area `2π`; no native
Maslov calibration or completed native chart is assumed.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem degree_one_hemisphere (s : Finset E) (e : E) (he : e ∉ s)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hdeg : stageDegrees s u.val.relClass e = 1) :
    ∃ b k : Bool,
      hemisphereDegree k (graphStageEquatorDisc s e he b u).relClass = 1 ∧
      hemisphereDegree (!k) (graphStageEquatorDisc s e he b u).relClass = 0 ∧
      hemisphereDegree false (graphStageEquatorDisc s e he (!b) u).relClass = 0 ∧
      hemisphereDegree true (graphStageEquatorDisc s e he (!b) u).relClass = 0 := by
  let d (b k : Bool) : ℤ := hemisphereDegree k (graphStageEquatorDisc s e he b u).relClass
  have hn (b k : Bool) : 0 ≤ d b k :=
    (graphStageEquatorDisc s e he b u).hemisphereDegree_nonneg k
  have hs : d false false + d false true + d true false + d true true = 1 := by
    dsimp only [d]
    erw [graphStageEquatorDisc_degree s e he false false u,
      graphStageEquatorDisc_degree s e he false true u,
      graphStageEquatorDisc_degree s e he true false u,
      graphStageEquatorDisc_degree s e he true true u]
    exact (graphStageDegrees_of_notMem s e he u.val.relClass).symm.trans hdeg
  have h00 := hn false false
  have h01 := hn false true
  have h10 := hn true false
  have h11 := hn true true
  have h : d false false = 1 ∨ d false true = 1 ∨ d true false = 1 ∨ d true true = 1 := by
    omega
  rcases h with h | h | h | h
  · exact ⟨false, false, h, by change d false true = 0; omega,
      by change d true false = 0; omega, by change d true true = 0; omega⟩
  · exact ⟨false, true, h, by change d false false = 0; omega,
      by change d true false = 0; omega, by change d true true = 0; omega⟩
  · exact ⟨true, false, h, by change d true true = 0; omega,
      by change d false false = 0; omega, by change d false true = 0; omega⟩
  · exact ⟨true, true, h, by change d true false = 0; omega,
      by change d false false = 0; omega, by change d false true = 0; omega⟩

private theorem equator_class_of_degrees (u : EquatorDisc) (k : Bool)
    (hk : hemisphereDegree k u.relClass = 1)
    (hk' : hemisphereDegree (!k) u.relClass = 0) :
    u.relClass = (EquatorDisc.standard k 1).relClass := by
  rw [eq_hemisphereDegree_zsmul_standard u.relClass]
  cases k <;> simp_all

omit [DecidableEq E] in
private theorem equator_coordinate_constant (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (h₀ : hemisphereDegree false (graphStageEquatorDisc s e he b u).relClass = 0)
    (h₁ : hemisphereDegree true (graphStageEquatorDisc s e he b u).relClass = 0)
    {z w : ℂ} (hz : z ∈ closedDisc) (hw : w ∈ closedDisc) :
    u.val z (e,b) = u.val w (e,b) := by
  obtain ⟨c, hc⟩ := (graphStageEquatorDisc s e he b u).exists_eqOn_const h₀ h₁
  apply OnePoint.homeomorphSphere.symm.injective
  have h : potentialSphereCoordinates (Dart E) (u.val z) (e,b) =
      potentialSphereCoordinates (Dart E) (u.val w) (e,b) :=
    (hc hz).trans (hc hw).symm
  simpa only [potentialSphereCoordinates_apply] using h

/-- The same original stage disc is reconstructed from its actual active
scalar projection and its actual marked boundary value whenever all
complementary coordinates are constant. -/
theorem graphStageDisc_reconstruct (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) (w : Circle)
    (hcomp : ∀ d : Dart E, d ≠ (e,b) → ∀ z ∈ closedDisc, u.val z d = u.val w d) :
    EqOn u.val
      (fun z ↦ TopPair.Hom.fst (graphStageEquatorFactor s e he b (u.val.eval w))
        (graphStageEquatorDisc s e he b u z)) closedDisc := by
  intro z hz
  refine Eq.trans ?_ (graphStageEquatorFactor_apply s e he b (u.val.eval w)
    (graphStageEquatorDisc s e he b u z)).symm
  funext d
  by_cases hd : d = (e,b)
  · subst d
    rw [Function.update_self]
    change u.val z (e,b) =
      OnePoint.homeomorphSphere (potentialSphereCoordinates (Dart E) (u.val z) (e,b))
    rw [potentialSphereCoordinates_apply]
    exact (OnePoint.homeomorphSphere.apply_symm_apply _).symm
  · rw [Function.update_of_ne hd]
    exact hcomp d hd z hz

/-- Reconstruction identifies the full original relative disc class
with the insertion of the actual active scalar relative class. -/
theorem graphStageDisc_relClass_reconstruct (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) (w : Circle)
    (hcomp : ∀ d : Dart E, d ≠ (e,b) → ∀ z ∈ closedDisc, u.val z d = u.val w d) :
    u.val.relClass =
      TopPair.singularHomologyMap (graphStageEquatorFactor s e he b (u.val.eval w)) Zₘ 2
        (graphStageEquatorDisc s e he b u).relClass := by
  have hp : u.val.pairMap = (graphStageEquatorDisc s e he b u).pairMap ≫
      graphStageEquatorFactor s e he b (u.val.eval w) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    exact graphStageDisc_reconstruct s e he b u w hcomp
      (TrineHolomorphicDisc.diskComplexParameter_mem z)
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

omit [DecidableEq E] in
/-- An actual degree-one round stage disc has one scalar hemisphere and
constant complementary physical coordinates on the whole closed source.
The selected boundary mark is retained throughout. -/
theorem graphStageDisc_degreeOne_active_hemisphere (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hs : ∑ e : E, stageDegrees s u.val.relClass e = 1) (w : Circle) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool),
      (graphStageEquatorDisc s e he b u).relClass = (EquatorDisc.standard k 1).relClass ∧
      (∃ (c : Circle) (a : Complex.UnitDisc),
        EqOn (graphStageEquatorDisc s e he b u)
          (EquatorDisc.standard k c ∘ blaschkeFactor (a : ℂ)) closedDisc) ∧
      (∀ d : Dart E, d ≠ (e,b) → ∀ z ∈ closedDisc, u.val z d = u.val w d) := by
  obtain ⟨e, he, he1, hzero⟩ := graphStageDisc_unique_active_edge s u hs
  obtain ⟨b, k, hk, hk', hb₀, hb₁⟩ := degree_one_hemisphere s e he u he1
  refine ⟨e, he, b, k, equator_class_of_degrees _ k hk hk',
    (graphStageEquatorDisc s e he b u).exists_eqOn_standard_comp_blaschke k hk hk', ?_⟩
  rintro ⟨a,c⟩ hac z hz
  by_cases ha : a = e
  · subst a
    have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact equator_coordinate_constant s e he (!b) u hb₀ hb₁ hz
      (by simpa only [closedDisc, mem_closedBall_zero_iff, Circle.norm_coe] using
        (le_refl (1 : ℝ)))
  · exact graphStageDisc_coordinate_eq_of_degree_zero s a u (hzero a ha) c hz
      (by simpa only [closedDisc, mem_closedBall_zero_iff, Circle.norm_coe] using
        (le_refl (1 : ℝ)))

/-- Every actual degree-one round stage disc has a prescribed full
hemisphere insertion class, independently of the chosen complementary
reference point. -/
theorem graphStageDisc_degreeOne_support (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hs : ∑ e : E, stageDegrees s u.val.relClass e = 1) (p : edgeStage s) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool),
      u.val.relClass = graphStageDiscClass s e he b k p := by
  obtain ⟨e, he, b, k, hclass, _, hcomp⟩ :=
    graphStageDisc_degreeOne_active_hemisphere s u hs 1
  refine ⟨e, he, b, k, ?_⟩
  rw [graphStageDisc_relClass_reconstruct s e he b u 1 hcomp, hclass]
  exact graphStageDiscClass_eq s e he b k (u.val.eval 1) p

/-- The original physical closed map of every actual minimal-area stage
disc is one literal hemisphere insertion with the original marked value
as its constant complement. -/
theorem graphStageDisc_areaTwoPi_normalForm (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hA : u.val.area (sphereProductForm (Dart E)) = 2 * Real.pi) (w : Circle) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool) (c : Circle) (a : Complex.UnitDisc),
      u.val.relClass = graphStageDiscClass s e he b k (u.val.eval w) ∧
      EqOn u.val
        (fun z ↦ Function.update (u.val.eval w).val (e,b)
          (OnePoint.homeomorphSphere ((EquatorDisc.standard k c) (blaschkeFactor (a : ℂ) z))))
        closedDisc := by
  have hs := (graphStageDisc_area_eq_two_pi_iff s u.val).1 hA
  obtain ⟨e, he, b, k, hclass, ⟨c, a, hn⟩, hcomp⟩ :=
    graphStageDisc_degreeOne_active_hemisphere s u hs w
  refine ⟨e, he, b, k, c, a, ?_, ?_⟩
  · rw [graphStageDisc_relClass_reconstruct s e he b u w hcomp, hclass]
  · intro z hz
    exact ((graphStageDisc_reconstruct s e he b u w hcomp hz).trans
      (graphStageEquatorFactor_apply s e he b (u.val.eval w)
        (graphStageEquatorDisc s e he b u z))).trans
      (congrArg (fun q : OnePoint ℂ ↦
        Function.update (u.val.eval w).val (e,b) (OnePoint.homeomorphSphere q)) (hn hz))

end JainFirst.Floer.V4
