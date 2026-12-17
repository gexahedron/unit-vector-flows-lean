module

public import JainFirst.EquatorDiscClassification
public import JainFirst.EquatorDiscMaslov
public import JainFirst.EquatorTorusHomology
import all JainFirst.EquatorTorusHomology
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Discs in the product of equators

The product complex structure imposes the independent holomorphic conditions
in each sphere factor. A disc with total hemisphere degree one has a single
active factor. In every other factor its projection is constant.
-/

@[expose] public noncomputable section

open CategoryTheory Metric Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "ℤₘ" => ModuleCat.of ℤ ℤ
local notation "Iℂ" => 𝓘(ℂ, ℂ)

/-- The relative Maslov index in a sphere is twice its total hemisphere degree. -/
theorem equatorRelativeMaslov_eq_hemisphereDegrees
    (a : ↥(equatorSpherePair.singularHomology ℤₘ 2)) :
    (equatorRelativeMaslov a : ℤ) =
      2 * ((hemisphereDegree false a : ℤ) + (hemisphereDegree true a : ℤ)) := by
  have h := congrArg equatorRelativeMaslov (eq_hemisphereDegree_zsmul_standard a)
  rw [map_add, map_zsmul, map_zsmul, equatorRelativeMaslov_standard,
    equatorRelativeMaslov_standard] at h
  refine h.trans ?_
  let d₀ : ℤ := hemisphereDegree false a
  let d₁ : ℤ := hemisphereDegree true a
  change d₀ • (2 : ℤ) + d₁ • (2 : ℤ) = (2 : ℤ) * (d₀ + d₁)
  simp only [zsmul_eq_mul, Int.cast_id, ← add_mul]
  exact mul_comm _ _

/-- A Maslov-two sphere disc is a single hemisphere, up to a disc automorphism. -/
theorem EquatorDisc.exists_standard_comp_of_maslov_eq_two (u : EquatorDisc)
    (h : equatorRelativeMaslov u.relClass = 2) :
    ∃ (b : Bool) (c : Circle) (a : Complex.UnitDisc),
      EqOn u (EquatorDisc.standard b c ∘ blaschkeFactor (a : ℂ)) (closedBall 0 1) := by
  let d₀ : ℤ := hemisphereDegree false u.relClass
  let d₁ : ℤ := hemisphereDegree true u.relClass
  have h₀ : 0 ≤ d₀ := u.hemisphereDegree_nonneg false
  have h₁ : 0 ≤ d₁ := u.hemisphereDegree_nonneg true
  have hsum := (equatorRelativeMaslov_eq_hemisphereDegrees u.relClass).symm.trans h
  change (2 : ℤ) * (d₀ + d₁) = 2 at hsum
  by_cases hpos : 0 < d₀
  · exact ⟨false, u.exists_eqOn_standard_comp_blaschke false
      (show d₀ = 1 by omega) (show d₁ = 0 by omega)⟩
  · exact ⟨true, u.exists_eqOn_standard_comp_blaschke true
      (show d₁ = 1 by omega) (show d₀ = 0 by omega)⟩

/-- The relative Maslov pairing of the product is the sum of the factor pairings
for the split tangent and equator boundary bundles. -/
def equatorTorusRelativeMaslov (n : ℕ) : (equatorTorusPair n).singularHomology ℤₘ 2 ⟶ ℤₘ :=
  ModuleCat.ofHom (∑ i : Fin n, equatorRelativeMaslov.hom.comp
    (TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2).hom)

/-- The relative Maslov index is twice the sum of all hemisphere coordinates. -/
theorem equatorTorusRelativeMaslov_eq_sum {n : ℕ} (a : EquatorTorusH₂ n) :
    (equatorTorusRelativeMaslov n a : ℤ) =
      2 * ∑ v : Fin n × Bool, (torusHemisphereDegree v a : ℤ) := by
  let f (i : Fin n) : EquatorTorusH₂ n →ₗ[ℤ] ℤ :=
    equatorRelativeMaslov.hom.comp
      (TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2).hom
  change (∑ i, f i) a = (2 : ℤ) * ∑ v : Fin n × Bool, (torusHemisphereDegree v a : ℤ)
  rw [LinearMap.sum_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b : ↥(equatorSpherePair.singularHomology ℤₘ 2) :=
    TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2 a
  rw [Fintype.sum_bool]
  change (equatorRelativeMaslov b : ℤ) =
    (2 : ℤ) * ((hemisphereDegree true b : ℤ) + (hemisphereDegree false b : ℤ))
  simpa only [add_comm (hemisphereDegree false b : ℤ) (hemisphereDegree true b : ℤ)]
    using equatorRelativeMaslov_eq_hemisphereDegrees b

/-- A holomorphic disc in the product complex structure with product equator boundary. -/
abbrev EquatorTorusDisc (n : ℕ) := Fin n → EquatorDisc

namespace EquatorTorusDisc

variable {n : ℕ}

/-- The ambient map of the product-valued disc. -/
def map (u : EquatorTorusDisc n) (z : ℂ) : Fin n → OnePoint ℂ := fun i ↦ u i z

/-- Coordinatewise holomorphicity implies holomorphicity in the product complex structure. -/
theorem holomorphic (u : EquatorTorusDisc n) :
    MDifferentiableOn Iℂ (ModelWithCorners.pi fun _ : Fin n ↦ Iℂ) u.map (ball 0 1) :=
  mdifferentiableOn_pi_iff.2 fun i ↦ (u i).holomorphic

/-- The map of pairs underlying a product disc. -/
def pairMap (u : EquatorTorusDisc n) : diskBoundaryPair.{0} 2 ⟶ equatorTorusPair n := by
  let f : C(TopCat.disk.{0} 2, Fin n → OnePoint ℂ) :=
    ⟨fun z ↦ u.map (diskComplexParameter z), continuous_pi fun i ↦
      (u i).continuousOn.comp_continuous diskComplexParameter.continuous
        TrineHolomorphicDisc.diskComplexParameter_mem⟩
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : g w ∈ equatorTorus n :=
    mem_equatorTorus_iff.2 fun i ↦ (u i).boundary _
      (mem_sphere_zero_iff_norm.2 (norm_diskComplexParameter_boundary w))
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The complex-oriented relative class of the product disc. -/
def relClass (u : EquatorTorusDisc n) : EquatorTorusH₂ n :=
  TopPair.singularHomologyMap u.pairMap ℤₘ 2 complexOrientedDiskClass

/-- Projecting the product disc gives the specified factor disc on relative homology. -/
theorem map_relClass (u : EquatorTorusDisc n) (i : Fin n) :
    TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2 u.relClass = (u i).relClass := by
  have hp : u.pairMap ≫ equatorTorusProjection i = (u i).pairMap := by
    apply TopPair.hom_ext_of_fst
    ext z
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, equatorTorusProjection_apply,
      EquatorDisc.pairMap_fst_apply]
    rfl
  unfold relClass EquatorDisc.relClass
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hp]

/-- The hemisphere coordinate of the product disc equals the corresponding factor degree. -/
@[simp] theorem degree_relClass (u : EquatorTorusDisc n) (v : Fin n × Bool) :
    torusHemisphereDegree v u.relClass = hemisphereDegree v.2 (u v.1).relClass := by
  unfold torusHemisphereDegree
  rw [ConcreteCategory.comp_apply, u.map_relClass v.1]

/-- A product disc of total hemisphere degree one represents a single hemisphere class. -/
theorem exists_relClass_eq_hemisphereClass (u : EquatorTorusDisc n)
    (hs : ∑ v, torusHemisphereDegree v u.relClass = 1) :
    ∃ v, u.relClass = hemisphereClass v := by
  let d (v : Fin n × Bool) : ℤ := torusHemisphereDegree v u.relClass
  have hd (v : Fin n × Bool) : 0 ≤ d v := by
    dsimp only [d]
    erw [degree_relClass]
    exact (u v.1).hemisphereDegree_nonneg v.2
  have hs' : ∑ v, d v = 1 := hs
  obtain ⟨v, hv⟩ : ∃ v, 0 < d v := by
    by_contra! h
    have he : ∀ v, d v = 0 := fun v ↦ le_antisymm (h v) (hd v)
    simp [he] at hs'
  have hv1 : d v = 1 := by
    have hle : d v ≤ ∑ w, d w :=
      Finset.single_le_sum (f := d) (fun w _ ↦ hd w) (Finset.mem_univ v)
    omega
  have hzero (w : Fin n × Bool) (hw : w ≠ v) : d w = 0 := by
    have hle : ∑ j ∈ ({v, w} : Finset (Fin n × Bool)), d j ≤ ∑ j, d j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hd j)
    rw [Finset.sum_insert (by simpa using hw.symm), Finset.sum_singleton, hs', hv1] at hle
    have := hd w
    omega
  refine ⟨v, (equatorTorusHomologyCoordinates n).injective (funext fun w ↦ ?_)⟩
  rw [equatorTorusHomologyCoordinates_apply, equatorTorusHomologyCoordinates_apply,
    torusHemisphereDegree_hemisphereClass]
  change d w = _
  rcases eq_or_ne w v with rfl | hw
  · simpa using hv1
  · simpa [hw] using hzero w hw

/-- A holomorphic product disc has Maslov index two precisely in the hemisphere classes. -/
theorem maslov_eq_two_iff (u : EquatorTorusDisc n) :
    equatorTorusRelativeMaslov n u.relClass = 2 ↔ ∃ v, u.relClass = hemisphereClass v := by
  rw [equatorTorusRelativeMaslov_eq_sum]
  constructor
  · intro h
    have h' : (2 : ℤ) * ∑ v, (torusHemisphereDegree v u.relClass : ℤ) =
        (2 : ℤ) * 1 := (mul_one (2 : ℤ)).symm ▸ h
    apply u.exists_relClass_eq_hemisphereClass
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h'
  · rintro ⟨v, hv⟩
    rw [hv, Finset.sum_eq_single v]
    · erw [torusHemisphereDegree_hemisphereClass, ite_eq_left rfl]
      norm_num
    · intro w _ hw
      erw [torusHemisphereDegree_hemisphereClass, ite_eq_right hw]
    · simp

/-- A boundary value of a product disc, in the unit-circle coordinates of the torus. -/
def boundaryValue (u : EquatorTorusDisc n) (w : Circle) : Fin n → Circle :=
  fun i ↦ ⟨OnePoint.affineChart (u i (w : ℂ)), mem_sphere_zero_iff_norm.2
    (norm_hemisphereChart_eq_one false ((u i).boundary _ w.property))⟩

/-- Embedding the boundary value into the ambient product gives the value of the disc. -/
theorem inclusion_boundaryValue (u : EquatorTorusDisc n) (w : Circle) :
    equatorTorusInclusion n (u.boundaryValue w) = u.map w := by
  funext i
  obtain ⟨a, ha⟩ := (u i).boundary (w : ℂ) w.property
  change ((OnePoint.affineChart (u i (w : ℂ)) : ℂ) : OnePoint ℂ) = u i (w : ℂ)
  rw [← ha, OnePoint.affineChart_coe]

/-- The standard disc through a chosen point of the torus at the boundary parameter one. -/
def standardThrough (v : Fin n × Bool) (p : Fin n → Circle) : EquatorTorusDisc n :=
  fun i ↦ if i = v.1 then EquatorDisc.standard v.2 (if v.2 then (p i)⁻¹ else p i)
    else EquatorDisc.const (p i)

/-- The boundary winds forward in the inner hemisphere and backward in the outer one. -/
theorem boundaryValue_standardThrough_apply (v : Fin n × Bool) (p : Fin n → Circle)
    (w : Circle) (j : Fin n) :
    (standardThrough v p).boundaryValue w j =
      if j = v.1 then p j * (if v.2 then w⁻¹ else w) else p j := by
  rcases v with ⟨i, b⟩
  by_cases h : j = i
  · cases b
    · apply Circle.ext
      simp [boundaryValue, standardThrough, h, hemisphereChart]
    · apply Circle.ext
      simp [boundaryValue, standardThrough, h, hemisphereChart, mul_comm]
  · apply Circle.ext
    simp [boundaryValue, standardThrough, h, EquatorDisc.const]

/-- Evaluation of the standard disc at one gives the chosen point of the torus. -/
@[simp] theorem boundaryValue_standardThrough (v : Fin n × Bool) (p : Fin n → Circle) :
    (standardThrough v p).boundaryValue 1 = p := by
  funext j
  rw [boundaryValue_standardThrough_apply]
  split_ifs <;> simp

private theorem coordinate_standardThrough (v w : Fin n × Bool) (p : Fin n → Circle) :
    (hemisphereDegree w.2 (standardThrough v p w.1).relClass : ℤ) =
      if w = v then 1 else 0 := by
  by_cases h : w.1 = v.1
  · have hdef : standardThrough v p w.1 =
        EquatorDisc.standard v.2 (if v.2 then (p w.1)⁻¹ else p w.1) := ite_eq_left h
    rw [hdef]
    erw [EquatorDisc.hemisphereDegree_standard]
    simp only [show w.2 = v.2 ↔ w = v from ⟨Prod.ext h, congrArg Prod.snd⟩]
  · have hdef : standardThrough v p w.1 = EquatorDisc.const (p w.1) := ite_eq_right h
    have hneq : w ≠ v := fun e ↦ h (congrArg Prod.fst e)
    rw [hdef, ite_eq_right hneq]
    exact EquatorDisc.hemisphereDegree_const (p w.1) w.2

/-- A standard disc through any torus point realizes the same hemisphere class. -/
@[simp] theorem relClass_standardThrough (v : Fin n × Bool) (p : Fin n → Circle) :
    (standardThrough v p).relClass = hemisphereClass v := by
  apply (equatorTorusHomologyCoordinates n).injective
  funext w
  exact (equatorTorusHomologyCoordinates_apply _ _).trans
    ((degree_relClass _ _).trans ((coordinate_standardThrough v w p).trans
      ((torusHemisphereDegree_hemisphereClass v w).symm.trans
        (equatorTorusHomologyCoordinates_apply _ _).symm)))

/-- Every disc in a hemisphere class is constant on each complementary sphere and is
the stated Blaschke reparametrization on the active factor. -/
theorem exists_coordinate_normalForm (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hv : u.relClass = hemisphereClass v) :
    (∃ (c : Circle) (a : Complex.UnitDisc),
      EqOn (u v.1) (EquatorDisc.standard v.2 c ∘ TauCeti.blaschkeFactor (a : ℂ))
        (closedBall 0 1)) ∧
    ∀ i : Fin n, i ≠ v.1 → ∃ c : Circle, EqOn (u i) (EquatorDisc.const c) (closedBall 0 1) := by
  have h (i : Fin n) (b : Bool) :
      hemisphereDegree b (u i).relClass = if (i, b) = v then 1 else 0 := by
    rw [← u.degree_relClass (i, b), hv, torusHemisphereDegree_hemisphereClass]
  have hn : (v.1, !v.2) ≠ v := by
    rcases v with ⟨i, b⟩
    cases b <;> simp
  refine ⟨(u v.1).exists_eqOn_standard_comp_blaschke v.2 ?_ ?_, ?_⟩
  · simpa using h v.1 v.2
  · simpa [hn] using h v.1 (!v.2)
  · intro i hi
    exact (u i).exists_eqOn_const
      (by simpa [Prod.ext_iff, hi] using h i false)
      (by simpa [Prod.ext_iff, hi] using h i true)

end EquatorTorusDisc

end JainFirst
