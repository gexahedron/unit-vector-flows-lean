module

public import JainFirst.TrineSphereDegrees
public import JainFirst.DiagonalComplement
public import JainFirst.TrinePair
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The diagonal intersection homomorphisms of the trine pair

The sum of the two projections to the oriented sphere, taken on second
homology, vanishes on the complement of the diagonal. It therefore descends
to relative homology. Pulling this construction back along the three cyclic
projections gives the diagonal intersection homomorphism of the trine.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) intCoeffs

/-- The product of two spheres relative to the complement of their diagonal. -/
abbrev offDiagonalPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (UnitSphere × UnitSphere)) offDiagonal

private abbrev firstProjection : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
  TopCat.ofHom ContinuousMap.fst

private abbrev secondProjection : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
  TopCat.ofHom ContinuousMap.snd

/-- The sum of the two oriented projection degrees on absolute second homology. -/
def diagonalAmbientDegree : (H₂).obj (TopCat.of (UnitSphere × UnitSphere)) ⟶ intCoeffs :=
  ((H₂).map firstProjection + (H₂).map secondProjection) ≫ sphereTwoHomologyIso.hom

/-- The ambient degree in terms of the two projection maps. -/
theorem diagonalAmbientDegree_def : diagonalAmbientDegree =
    ((H₂).map (TopCat.ofHom (ContinuousMap.fst : C(UnitSphere × UnitSphere, UnitSphere))) +
      (H₂).map (TopCat.ofHom (ContinuousMap.snd : C(UnitSphere × UnitSphere, UnitSphere)))) ≫
      sphereTwoHomologyIso.hom := by
  simp [diagonalAmbientDegree, firstProjection, secondProjection]

private theorem diagonalAmbientDegree_comp_inclusion :
    (H₂).map offDiagonalPair.map ≫ diagonalAmbientDegree = 0 := by
  let inc : TopCat.of offDiagonal ⟶ TopCat.of (UnitSphere × UnitSphere) :=
    TopCat.ofHom (ContinuousMap.subtypeVal offDiagonal)
  change (H₂).map inc ≫ diagonalAmbientDegree = 0
  have hf : inc ≫ firstProjection = TopCat.ofHom offDiagonalFst := by
    ext p
    rfl
  have hs : (H₂).map (inc ≫ secondProjection) =
      (H₂).map (TopCat.ofHom offDiagonalFst ≫ TopCat.ofHom roundSphereAntipode) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := inc ≫ secondProjection)
      (g := TopCat.ofHom offDiagonalFst ≫ TopCat.ofHom roundSphereAntipode)
      offDiagonal_snd_homotopic_antipode.some intCoeffs 2
  simp only [Functor.map_comp, homologyTwo_antipode, Preadditive.comp_neg, Category.comp_id] at hs
  have hf' : (H₂).map inc ≫ (H₂).map firstProjection = (H₂).map (TopCat.ofHom offDiagonalFst) :=
    (Functor.map_comp (H₂) inc firstProjection).symm.trans (congrArg (H₂).map hf)
  rw [diagonalAmbientDegree, ← Category.assoc, Preadditive.comp_add,
    hf', hs, add_neg_cancel, zero_comp]

/-- Absolute degree-two homology surjects onto homology relative to the diagonal complement. -/
theorem epi_offDiagonalHomologyπ : Epi (offDiagonalPair.singularHomologyπ intCoeffs 2) := by
  have hz := offDiagonalHomotopyEquiv.isZero_singularHomology_of_sphere_of_ne intCoeffs
    (n := 2) (k := 1) (by simp [Vec3]) (by decide) (by decide)
  exact (offDiagonalPair.singularHomology_exact_relative intCoeffs 2 1 (by decide)).epi_f
    (hz.eq_of_tgt _ _)

private abbrev diagonalHomologySequence :=
  ShortComplex.mk _ _ (offDiagonalPair.homologyMap_comp_singularHomologyπ intCoeffs 2)

private instance : Epi diagonalHomologySequence.g := epi_offDiagonalHomologyπ

private theorem diagonalHomologyExact : diagonalHomologySequence.Exact :=
  offDiagonalPair.singularHomology_exact_space intCoeffs 2

/-- The diagonal degree on relative second homology, normalized by the degree of either
factor sphere. -/
def diagonalRelativeDegree : offDiagonalPair.singularHomology intCoeffs 2 ⟶ intCoeffs :=
  diagonalHomologyExact.desc
    diagonalAmbientDegree diagonalAmbientDegree_comp_inclusion

/-- On absolute homology, the diagonal degree is the sum of the two projection degrees. -/
theorem singularHomologyπ_comp_diagonalRelativeDegree :
    offDiagonalPair.singularHomologyπ intCoeffs 2 ≫ diagonalRelativeDegree =
      diagonalAmbientDegree :=
  diagonalHomologyExact.g_desc
    diagonalAmbientDegree diagonalAmbientDegree_comp_inclusion

private theorem first_ne_second_of_unit_add_eq_zero (x y z : UnitSphere)
    (h : (x : Vec3) + ((y : Vec3) + (z : Vec3)) = 0) : x ≠ y := by
  intro e
  subst y
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have h' : (2 : ℝ) • (x : Vec3) = -(z : Vec3) := by
    rw [← add_assoc] at h
    rw [two_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm h'
  norm_num [norm_smul, hx, hz] at hn

/-- The cyclic projection complementary to factor `i`, with the other two factors in
cyclic order. -/
@[expose]
def trineDiagonalProjection (i : Fin 3) : C(TrineProduct, UnitSphere × UnitSphere) :=
  ![ContinuousMap.snd,
    (ContinuousMap.snd.comp ContinuousMap.snd).prodMk ContinuousMap.fst,
    ContinuousMap.fst.prodMk (ContinuousMap.fst.comp ContinuousMap.snd)] i

private theorem mapsTo_trineDiagonalProjection (i : Fin 3) :
    MapsTo (trineDiagonalProjection i) {p | trineMomentCoordinates p = 0} offDiagonal := by
  intro p hp
  have h := (trineMoment_eq_zero_iff p).mp ((trineMomentCoordinates_eq_zero_iff p).mp hp)
  obtain ⟨x, y, z⟩ := p
  fin_cases i
  · exact first_ne_second_of_unit_add_eq_zero y z x (by simpa only [add_left_comm, add_comm,
      add_assoc] using h)
  · exact first_ne_second_of_unit_add_eq_zero z x y (by simpa only [add_left_comm, add_comm,
      add_assoc] using h)
  · exact first_ne_second_of_unit_add_eq_zero x y z h

/-- The projection as a map from the trine pair to the pair used for intersection with
the diagonal. -/
def trineDiagonalPairMap (i : Fin 3) : trinePair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (trineDiagonalProjection i))
    (mapsTo_trineDiagonalProjection i)

/-- The ambient component of the diagonal pair map is the chosen projection. -/
@[simp]
theorem trineDiagonalPairMap_fst (i : Fin 3) :
    TopPair.Hom.fst (trineDiagonalPairMap i) = TopCat.ofHom (trineDiagonalProjection i) := by
  rw [trineDiagonalPairMap, TopPair.ofSubsetMap_fst]

/-- The three diagonal intersection coordinates on integral relative homology. -/
@[expose]
def trineIntersection : ↥(trinePair.singularHomology intCoeffs 2) →ₗ[ℤ] (Fin 3 → ℤ) :=
  LinearMap.pi fun i => (TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 ≫
    diagonalRelativeDegree).hom

/-- Restricting a trine intersection coordinate to the ambient homology gives the two
oriented projection degrees. -/
theorem trineIntersection_comp_singularHomologyπ (i : Fin 3) :
    trinePair.singularHomologyπ intCoeffs 2 ≫
        TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 ≫ diagonalRelativeDegree =
      (H₂).map (TopCat.ofHom (trineDiagonalProjection i)) ≫ diagonalAmbientDegree := by
  erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
    singularHomologyπ_comp_diagonalRelativeDegree]
  rw [trineDiagonalPairMap_fst]
  rfl

private theorem diagonalProjection_fst (i : Fin 3) :
    ContinuousMap.fst.comp (trineDiagonalProjection i) = trineSphereProjection (i + 1) := by
  apply ContinuousMap.ext
  intro p
  rw [trineSphereProjection_apply]
  fin_cases i <;> rfl

private theorem diagonalProjection_snd (i : Fin 3) :
    ContinuousMap.snd.comp (trineDiagonalProjection i) = trineSphereProjection (i + 2) := by
  apply ContinuousMap.ext
  intro p
  rw [trineSphereProjection_apply]
  fin_cases i <;> rfl

/-- The diagonal coordinate on an absolute class is the sum of the two
complementary projection degrees. -/
theorem trineIntersection_sphere_projectionDegrees (a : IntegralSecondHomology TrineProduct)
    (i : Fin 3) : trineIntersection (trinePair.singularHomologyπ intCoeffs 2 a) i =
      trineProjectionDegrees a (i + 1) + trineProjectionDegrees a (i + 2) := by
  have h := congrArg (fun f : (H₂).obj (TopCat.of TrineProduct) ⟶ intCoeffs => f a)
    (trineIntersection_comp_singularHomologyπ i)
  change trineIntersection (trinePair.singularHomologyπ intCoeffs 2 a) i =
    diagonalAmbientDegree ((H₂).map (TopCat.ofHom (trineDiagonalProjection i)) a) at h
  rw [h, diagonalAmbientDegree_def, Preadditive.add_comp]
  change sphereTwoHomologyIso.hom (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.fst
      (ContinuousMap.singularHomologyMap ℤ 2 (trineDiagonalProjection i) a)) +
    sphereTwoHomologyIso.hom (ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.snd
      (ContinuousMap.singularHomologyMap ℤ 2 (trineDiagonalProjection i) a)) = _
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
    diagonalProjection_fst, diagonalProjection_snd]
  simp only [trineProjectionDegrees_apply, orientedSphereH2_apply]

end JainFirst
