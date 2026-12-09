module

public import JainFirst.DiscHomologyCore
public import JainFirst.TrineIntersectionDegrees
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The explicit discs and the diagonal degrees

The two diagonals involving the constant coordinate are disjoint from the
disc. For the remaining diagonal, the first finite coordinate can be
contracted to zero while the boundary stays off the diagonal. The map on
local homology is then the one from the affine chart at the origin.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti
open scoped unitInterval

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

private abbrev homologyTwoFunctor := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj intCoeffs

private abbrev affineCenter := affineRoundSphere 0

private abbrev complexLocalPair := TopPair.ofSubset ({(0 : ℂ)}ᶜ : Set (TopCat.of ℂ))

private def complexAffineMap : complexLocalPair ⟶ affineRoundSphereOriginPair :=
  TopPair.ofSubsetMap (TopCat.ofHom affineRoundSphere) fun _ hx hy =>
    hx (affineRoundSphere_injective hy)

private theorem complexAffineMap_fst :
    TopPair.Hom.fst complexAffineMap = TopCat.ofHom affineRoundSphere :=
  TopPair.ofSubsetMap_fst _ _

private theorem isIso_homologyMap_complexAffineMap :
    IsIso (TopPair.singularHomologyMap complexAffineMap intCoeffs 2) := by
  have h := (affineRoundSphereLocalIso 2).isIso_hom
  rw [affineRoundSphereLocalIso, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def] at h
  exact h

private def complexScaleLocalIso (a : ℂ) (ha : a ≠ 0) : complexLocalPair ≅ complexLocalPair :=
  TopPair.ofSubsetIso (Homeomorph.mulLeft₀ a ha) fun z => by
    change z ≠ 0 ↔ a * z ≠ 0
    simp [ha]

private theorem complexScaleLocalIso_fst (a : ℂ) (ha : a ≠ 0) :
    TopPair.Hom.fst (complexScaleLocalIso a ha).hom =
      TopCat.ofHom (Homeomorph.mulLeft₀ a ha : C(ℂ, ℂ)) := by
  rw [complexScaleLocalIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst _ _

/-- The affine disc of scale `a`, regarded as a map into the local pair at the image of zero. -/
def diskAffineLocalMap (a : ℂ) (ha : a ≠ 0) :
    diskBoundaryPair.{0} 2 ⟶ affineRoundSphereOriginPair :=
  diskToComplexLocalPair ≫ (complexScaleLocalIso a ha).hom ≫ complexAffineMap

/-- The underlying map of an affine disc into the local sphere pair. -/
theorem diskAffineLocalMap_fst_apply (a : ℂ) (ha : a ≠ 0) (p : TopCat.disk.{0} 2) :
    TopPair.Hom.fst (diskAffineLocalMap a ha) p = affineRoundSphere (a * diskComplexParameter p) := by
  simp only [diskAffineLocalMap, TopPair.Hom.fst_comp, complexScaleLocalIso_fst,
    complexAffineMap_fst]
  rfl

private theorem isIso_homologyMap_diskAffineLocalMap (a : ℂ) (ha : a ≠ 0) :
    IsIso (TopPair.singularHomologyMap (diskAffineLocalMap a ha) intCoeffs 2) := by
  rw [diskAffineLocalMap, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  have := isIso_homologyMap_diskToComplexLocalPair 2
  have := (TopPair.singularHomologyMapIso intCoeffs (complexScaleLocalIso a ha) 2).isIso_hom
  have := isIso_homologyMap_complexAffineMap
  exact IsIso.comp_isIso' ‹_› (IsIso.comp_isIso' ‹_› ‹_›)

private def sphereWithFixedFirst : C(UnitSphere, UnitSphere × UnitSphere) :=
  (ContinuousMap.const UnitSphere affineCenter).prodMk (ContinuousMap.id UnitSphere)

private def localSphereToDiagonal : affineRoundSphereOriginPair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (TopCat.ofHom sphereWithFixedFirst) fun _ hx h => hx h.symm

private theorem localSphereToDiagonal_fst :
    TopPair.Hom.fst localSphereToDiagonal = TopCat.ofHom sphereWithFixedFirst :=
  TopPair.ofSubsetMap_fst _ _

private theorem homologyTwo_const
    (x : UnitSphere) : homologyTwoFunctor.map (TopCat.ofHom (ContinuousMap.const UnitSphere x)) = 0 := by
  let a : TopCat.of UnitSphere ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (.const _ PUnit.unit)
  let b : TopCat.of PUnit.{1} ⟶ TopCat.of UnitSphere := TopCat.ofHom (.const _ x)
  change homologyTwoFunctor.map (a ≫ b) = 0
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace intCoeffs
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_src (homologyTwoFunctor.map b) 0, comp_zero]

private theorem homologyTwo_fixedFirst_comp_degree :
    homologyTwoFunctor.map (TopCat.ofHom sphereWithFixedFirst) ≫ diagonalAmbientDegree =
      sphereTwoHomologyIso.hom := by
  rw [diagonalAmbientDegree_def, ← Category.assoc, Preadditive.comp_add,
    ← Functor.map_comp, ← Functor.map_comp]
  change (homologyTwoFunctor.map (TopCat.ofHom (ContinuousMap.const UnitSphere affineCenter)) +
    homologyTwoFunctor.map (𝟙 (TopCat.of UnitSphere))) ≫ sphereTwoHomologyIso.hom = _
  rw [homologyTwo_const, CategoryTheory.Functor.map_id, zero_add, Category.id_comp]

/-- The degree of a local class in the affine sphere chart against the diagonal. -/
def affineRoundSphereDiagonalDegree : affineRoundSphereOriginPair.singularHomology intCoeffs 2 ⟶
    intCoeffs :=
  TopPair.singularHomologyMap localSphereToDiagonal intCoeffs 2 ≫ diagonalRelativeDegree

/-- The degree of a class from the full sphere is its oriented sphere coordinate. -/
theorem singularHomologyπ_comp_affineRoundSphereDiagonalDegree :
    affineRoundSphereOriginPair.singularHomologyπ intCoeffs 2 ≫
      affineRoundSphereDiagonalDegree = sphereTwoHomologyIso.hom := by
  rw [affineRoundSphereDiagonalDegree]
  erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
    singularHomologyπ_comp_diagonalRelativeDegree]
  rw [localSphereToDiagonal_fst]
  exact homologyTwo_fixedFirst_comp_degree

/-- The quotient into local homology at the center of the affine chart is an isomorphism. -/
theorem isIso_singularHomologyπ_affineRoundSphereOriginPair :
    IsIso (affineRoundSphereOriginPair.singularHomologyπ intCoeffs 2) := by
  let : ContractibleSpace affineRoundSphereOriginPair.snd :=
    contractibleSpace_sphere_compl_singleton affineCenter
  exact TopPair.isIso_singularHomologyπ_of_contractibleSpace affineRoundSphereOriginPair intCoeffs 1

private theorem isIso_diagonalLocalDegree : IsIso affineRoundSphereDiagonalDegree := by
  let π := affineRoundSphereOriginPair.singularHomologyπ intCoeffs 2
  let : IsIso π := isIso_singularHomologyπ_affineRoundSphereOriginPair
  have : IsIso (π ≫ affineRoundSphereDiagonalDegree) := by
    change IsIso (affineRoundSphereOriginPair.singularHomologyπ intCoeffs 2 ≫
      affineRoundSphereDiagonalDegree)
    rw [singularHomologyπ_comp_affineRoundSphereDiagonalDegree]
    exact sphereTwoHomologyIso.isIso_hom
  exact IsIso.of_isIso_comp_left π _

private theorem offDiagonal_other_coordinates (z : ℂ) {i : Fin 3} (hi : i ≠ 0) :
    trineDiagonalProjection i (roundTrineDisc z) ∈ offDiagonal := by
  have h := trineDisc_avoids_other_diagonals z
  fin_cases i
  · exact (hi rfl).elim
  · exact fun e => h.2 (OnePoint.homeomorphSphere.injective e.symm)
  · exact fun e => h.1 (OnePoint.homeomorphSphere.injective e)

/-- The disc has zero intersection degree with the two diagonals involving its
constant coordinate. -/
theorem trineDiscClass_diagonal_eq_zero {i : Fin 3} (hi : i ≠ 0) :
    trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 ≫
      diagonalRelativeDegree = 0 := by
  let f := (trineDiagonalProjection i).comp
    ⟨roundTrineDisc, continuous_roundTrineDisc⟩ |>.comp diskComplexParameter
  have h (z : TopCat.disk.{0} 2) : f z ∈ offDiagonal :=
    offDiagonal_other_coordinates (diskComplexParameter z) hi
  let g : C(TopCat.disk.{0} 2, offDiagonal) := ⟨fun z => ⟨f z, h z⟩, f.continuous.subtype_mk h⟩
  have hh : TopPair.singularHomologyMap (trineDiscPairMap ≫ trineDiagonalPairMap i)
      intCoeffs 2 = 0 :=
    TopPair.singularHomologyMap_eq_zero_of_fac _ intCoeffs (TopCat.ofHom g) (by
      rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst]
      ext
      rfl) 2
  rw [trineDiscClass, Category.assoc, ← Category.assoc
    (TopPair.singularHomologyMap trineDiscPairMap intCoeffs 2),
    ← TopPair.singularHomologyMap_comp, hh, zero_comp, comp_zero]

private def contractedDisc (q : I × TopCat.disk.{0} 2) : UnitSphere × UnitSphere :=
  let z := trineDiscScale * diskComplexParameter q.2
  (affineRoundSphere (((1 - (q.1 : ℝ) : ℝ) : ℂ) * z), affineRoundSphere (-z))

private theorem continuous_contractedDisc : Continuous contractedDisc := by
  unfold contractedDisc
  have hc : Continuous (fun q : I × TopCat.disk.{0} 2 =>
      trineDiscScale * diskComplexParameter q.2) :=
    continuous_const.mul (diskComplexParameter.continuous.comp continuous_snd)
  have ht : Continuous (fun q : I × TopCat.disk.{0} 2 =>
      ((1 - (q.1 : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  exact (affineRoundSphere.continuous.comp (ht.mul hc)).prodMk
    (affineRoundSphere.continuous.comp hc.neg)

private theorem contractedDisc_boundary (t : I) (w : TopCat.diskBoundary.{0} 2) :
    contractedDisc (t, TopCat.diskBoundaryInclusion 2 w) ∈ offDiagonal := by
  let z := trineDiscScale * diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)
  have hz : z ≠ 0 := by
    apply mul_ne_zero trineDiscScale_ne_zero
    intro h
    have hn := norm_diskComplexParameter_boundary w
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  intro h
  have h' : (((1 - (t : ℝ) : ℝ) : ℂ) * z) = -z := affineRoundSphere_injective h
  have he : ((((1 - (t : ℝ) : ℝ) : ℂ) + 1) * z) = 0 := by
    rw [add_mul, one_mul, h', neg_add_cancel]
  have hn : (1 - (t : ℝ)) + 1 ≠ 0 := by linarith [t.property.2]
  exact mul_ne_zero (by exact_mod_cast hn) hz he

private abbrev scaledCap : diskBoundaryPair.{0} 2 ⟶ offDiagonalPair :=
  diskAffineLocalMap (-trineDiscScale) (neg_ne_zero.mpr trineDiscScale_ne_zero) ≫
    localSphereToDiagonal

private def contractedDiscHomotopy :
    TopPair.Homotopy (trineDiscPairMap ≫ trineDiagonalPairMap 0) scaledCap := by
  let F : C(I × TopCat.disk.{0} 2, UnitSphere × UnitSphere) :=
    ⟨contractedDisc, continuous_contractedDisc⟩
  let b : C(I × TopCat.diskBoundary.{0} 2, I × TopCat.disk.{0} 2) :=
    ContinuousMap.fst.prodMk ((TopCat.diskBoundaryInclusion 2).hom.comp ContinuousMap.snd)
  let G : C(I × TopCat.diskBoundary.{0} 2, offDiagonal) :=
    ⟨fun p => ⟨F (b p), contractedDisc_boundary p.1 p.2⟩,
      (F.continuous.comp b.continuous).subtype_mk _⟩
  have h0 (p : TopCat.disk.{0} 2) :
      F (0, p) = TopPair.Hom.fst (trineDiscPairMap ≫ trineDiagonalPairMap 0) p := by
    rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst]
    change contractedDisc (0, p) = (roundTrineDisc (diskComplexParameter p)).2
    simp [contractedDisc, roundTrineDisc, trineDisc, affineRoundSphere]
  have h1 (p : TopCat.disk.{0} 2) : F (1, p) = TopPair.Hom.fst scaledCap p := by
    simp only [TopPair.Hom.fst_comp, diskAffineLocalMap, complexAffineMap_fst,
      localSphereToDiagonal_fst, complexScaleLocalIso_fst]
    change (affineRoundSphere (((1 - (1 : ℝ) : ℝ) : ℂ) *
      (trineDiscScale * diskComplexParameter p)),
      affineRoundSphere (-(trineDiscScale * diskComplexParameter p))) =
      (affineCenter, affineRoundSphere ((-trineDiscScale) * diskComplexParameter p))
    simp
  exact
    { fst := ⟨F, h0, h1⟩
      snd := ⟨G, fun w => Subtype.ext ((h0 _).trans (TopPair.Hom.w_apply _ w).symm),
        fun w => Subtype.ext ((h1 _).trans (TopPair.Hom.w_apply _ w).symm)⟩
      w := by ext; rfl }

/-- The degree of the explicit disc is the degree of its cap in the affine local pair. -/
theorem trineDiscClass_primary_diagonal_via_local :
    trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
      diagonalRelativeDegree =
    (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
      TopPair.singularHomologyMap
        (diskAffineLocalMap (-trineDiscScale) (neg_ne_zero.mpr trineDiscScale_ne_zero)) intCoeffs 2 ≫
        affineRoundSphereDiagonalDegree := by
  rw [trineDiscClass, Category.assoc, ← Category.assoc
    (TopPair.singularHomologyMap trineDiscPairMap intCoeffs 2),
    ← TopPair.singularHomologyMap_comp,
    contractedDiscHomotopy.congr_singularHomologyMap intCoeffs 2,
    TopPair.singularHomologyMap_comp, Category.assoc, affineRoundSphereDiagonalDegree]

/-- The degree of the explicit disc against its one intersected diagonal is a unit. -/
theorem isIso_trineDiscClass_primary_diagonal : IsIso
    (trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
      diagonalRelativeDegree) := by
  rw [trineDiscClass_primary_diagonal_via_local]
  have := isIso_homologyMap_diskAffineLocalMap (-trineDiscScale)
    (neg_ne_zero.mpr trineDiscScale_ne_zero)
  have := isIso_diagonalLocalDegree
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› ‹_›)

/-- The primary intersection number of the explicit disc is an integral unit. -/
theorem trineDiscClass_primary_intersection_isUnit :
    IsUnit (trineIntersection (trineDiscClass (1 : ℤ)) 0) := by
  let f := trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
    diagonalRelativeDegree
  change IsUnit (f (1 : ℤ))
  let : IsIso f := isIso_trineDiscClass_primary_diagonal
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso f).surjective (1 : ℤ)
  refine IsUnit.of_mul_eq_one a ?_
  calc
    f (1 : ℤ) * a = a * f (1 : ℤ) := mul_comm _ _
    _ = f a := by simpa only [smul_eq_mul, mul_one] using (f.hom.map_smul a (1 : ℤ)).symm
    _ = 1 := ha

/-- The other two intersection coordinates of the explicit disc vanish. -/
theorem trineDiscClass_other_intersection {i : Fin 3} (hi : i ≠ 0) :
    trineIntersection (trineDiscClass (1 : ℤ)) i = 0 := by
  change (trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 ≫
    diagonalRelativeDegree).hom (1 : ℤ) = 0
  rw [trineDiscClass_diagonal_eq_zero hi, ModuleCat.hom_zero, LinearMap.zero_apply]

end JainFirst
