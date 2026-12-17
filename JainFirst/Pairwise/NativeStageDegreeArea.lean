module

public import JainFirst.Pairwise.NativeGraphDegrees
public import JainFirst.AntidiagonalRelative
public import JainFirst.RelativeAreaValues
public import JainFirst.EquatorAreaSymmetry
import all JainFirst.CliffordSmithBridge

/-!
# Actual stage projections and the chosen integral degree

Literal active-edge and inactive-dart pair projections identify the factorwise actual relative
integration pairings with the existing stageDegrees. Total product integration is attached in
NativeStageActualArea.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients

open NativeTorusWeights NativeTrineWeights

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

variable {E : Type}

/-- Read the two actual coordinates at one active antidiagonal edge. -/
def stageAntidiagonalPairMap (s : Finset E) (e : E) (he : e ∈ s) :
    stagePair s ⟶ antidiagonalPair :=
  TopPair.ofHom
    (TopCat.ofHom ((ContinuousMap.eval (e, false)).prodMk
      (ContinuousMap.eval (e, true))))
    (TopCat.ofHom ⟨fun x : edgeStage s ↦ x.val (e, false),
      (continuous_apply (e, false)).comp continuous_subtype_val⟩)
    (by
      apply TopCat.ext
      intro x
      have ha : x.val (e, true) = -x.val (e, false) := by
        apply Subtype.ext
        simpa [he] using x.property e
      exact Prod.ext rfl ha.symm)

/-- The proper-stage antidiagonal projection has precisely the old ambient map. -/
theorem stageAntidiagonalPairMap_comp_offDiagonal
    (s : Finset E) (e : E) (he : e ∈ s) :
    stageAntidiagonalPairMap s e he ≫ antidiagonalPairToOffDiagonal =
      stageDiagonalPairMap s e he := by
  apply TopPair.hom_ext_of_fst
  have hdiag : TopPair.Hom.fst (stageDiagonalPairMap s e he) =
      TopCat.ofHom ((ContinuousMap.eval (e, false)).prodMk
        (ContinuousMap.eval (e, true))) := by
    dsimp only [stageDiagonalPairMap]
    erw [TopPair.ofSubsetMap_fst]
  rw [TopPair.Hom.fst_comp, antidiagonalPairToOffDiagonal_fst, Category.comp_id, hdiag]
  rfl

/-- The normalized antidiagonal degree is exactly the chosen stage diagonal degree. -/
theorem stageAntidiagonalDegree_eq_stageDiagonalDegree
    (s : Finset E) (e : E) (he : e ∈ s) :
    TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2 ≫
        antidiagonalSecondHomologyIso.hom =
      stageDiagonalDegree s e he := by
  rw [antidiagonalSecondHomologyIso_hom, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp,
    stageAntidiagonalPairMap_comp_offDiagonal]
  rfl

/-- Read the actual round equator through the sphere coordinate homeomorphism. -/
theorem stageSphereEquator_mem_of_coordinates (p : UnitSphere)
    (h : (p : Vec3) 2 = 0) :
    OnePoint.homeomorphSphere.symm p ∈ sphereEquator := by
  apply (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
  simpa only [OnePoint.homeomorphSphere.apply_symm_apply] using h

/-- Every inactive coordinate lands in the actual Riemann-sphere equator. -/
theorem stageEquatorCoordinate_mapsTo (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    MapsTo (fun x : Ambient E ↦ OnePoint.homeomorphSphere.symm (x (e, b)))
      (edgeStage s) sphereEquator := by
  intro x hx
  apply stageSphereEquator_mem_of_coordinates
  have hh : ∀ b, (x (e, b) : Vec3) 2 = 0 := by
    simpa [he] using hx e
  exact hh b

/-- Read an inactive dart in its actual round Riemann-sphere equator coordinate. -/
def stageEquatorPairMap (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    stagePair s ⟶ equatorSpherePair := by
  let f : C(Ambient E, OnePoint ℂ) :=
    ⟨fun x ↦ OnePoint.homeomorphSphere.symm (x (e, b)),
      OnePoint.homeomorphSphere.symm.continuous.comp (continuous_apply (e, b))⟩
  refine TopPair.ofSubsetMap
    (TopCat.ofHom (X := TopCat.of (Ambient E))
      (Y := TopCat.of (OnePoint ℂ)) f) ?_
  intro x hx
  have hEval :
      (ConcreteCategory.hom (C := TopCat)
        (TopCat.ofHom (X := TopCat.of (Ambient E))
          (Y := TopCat.of (OnePoint ℂ)) f)) x =
        OnePoint.homeomorphSphere.symm (x (e, b)) :=
    TopCat.ofHom_apply f x
  rw [hEval]
  exact stageEquatorCoordinate_mapsTo s e he b hx

/-- Fixing the pole after the actual equator projection gives the original native pole map. -/
theorem stageEquatorPairMap_comp_hemisphere
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) :
    stageEquatorPairMap s e he b ≫ hemisphereDiagonalMap k =
      stagePolePairMap s e he b k := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp]
  dsimp only [stageEquatorPairMap, hemisphereDiagonalMap, stagePolePairMap]
  erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro x
  simp only [TopCat.comp_app]
  change (OnePoint.homeomorphSphere (hemispherePole k),
      OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm (x (e, b)))) =
    (nativePole k, x (e, b))
  apply Prod.ext
  · cases k <;> rfl
  · exact OnePoint.homeomorphSphere.apply_symm_apply _

/-- The two complex-oriented hemisphere degrees are the existing native stage pole degrees. -/
theorem stageEquatorDegree_eq_stagePoleDegree
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) :
    TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2 ≫
        hemisphereDegree k =
      stagePoleDegree s e he b k := by
  rw [hemisphereDegree, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp,
    stageEquatorPairMap_comp_hemisphere]
  rfl

/-- The factorwise actual relative integration pairing at one proper-stage edge.

On an active edge this is the antidiagonal integration functional. On an inactive
edge it is the sum of the two literal projected equator integration functionals. -/
def stageFactorArea (s : Finset E) (e : E) :
    ↥((stagePair s).singularHomology Zₘ 2) →ₗ[ℤ] ℝ :=
  if he : e ∈ s then
    antidiagonalRelativeArea.hom.comp
      (TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2).hom
  else
    equatorRelativeArea.hom.comp
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he false) Zₘ 2).hom +
      equatorRelativeArea.hom.comp
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he true) Zₘ 2).hom

/-- Each actual factorwise integration pairing has the normalization of the
already chosen integer stage component. -/
theorem stageFactorArea_eq_two_pi_mul_stageDegrees
    (s : Finset E) (e : E) (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageFactorArea s e B = (2 * Real.pi) * (stageDegrees s B e : ℝ) := by
  classical
  by_cases he : e ∈ s
  · have hdegree : stageDegrees s B e = 2 * stageDiagonalDegree s e he B := by
      change ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
        (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
        (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B) = _
      rw [dite_eq_left he, LinearMap.smul_apply, zsmul_eq_mul]
      norm_num [ModuleCat.Hom.hom]
    have hnormalized : antidiagonalSecondHomologyIso.hom
        (TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2 B) =
        stageDiagonalDegree s e he B :=
      ConcreteCategory.congr_hom
        (stageAntidiagonalDegree_eq_stageDiagonalDegree s e he) B
    rw [stageFactorArea, dite_eq_left he]
    change antidiagonalRelativeArea
        (TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2 B) = _
    rw [JainFirst.antidiagonalRelativeArea_eq_degree_mul, hnormalized, hdegree]
    push_cast
    ring
  · have hdegree : stageDegrees s B e =
        stagePoleDegree s e he false false B + stagePoleDegree s e he false true B +
          stagePoleDegree s e he true false B + stagePoleDegree s e he true true B := by
      change ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
        (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
        (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B) = _
      rw [dite_eq_right he]
      rfl
    have hnormalized (b k : Bool) : hemisphereDegree k
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2 B) =
        stagePoleDegree s e he b k B :=
      ConcreteCategory.congr_hom
        (stageEquatorDegree_eq_stagePoleDegree s e he b k) B
    rw [stageFactorArea, dite_eq_right he]
    change equatorRelativeArea
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he false) Zₘ 2 B) +
      equatorRelativeArea
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he true) Zₘ 2 B) = _
    rw [equatorRelativeArea_eq_hemisphereDegrees,
      equatorRelativeArea_eq_hemisphereDegrees,
      hnormalized false false, hnormalized false true,
      hnormalized true false, hnormalized true true, hdegree]
    push_cast
    ring

/-- The sum of actual projected relative integration pairings over all graph edges.
Its identification with integration of the total product form remains separate. -/
def stageFactorwiseArea [Fintype E] (s : Finset E) :
    (stagePair s).singularHomology Zₘ 2 ⟶ Rₘ :=
  ModuleCat.ofHom (∑ e : E, stageFactorArea s e)

/-- A factorwise integration theorem for every proper graph stage and every actual
integral relative class. There is no assumption of a desired area/degree identity. -/
theorem stageFactorwiseArea_eq_two_pi_mul_sum_stageDegrees [Fintype E]
    (s : Finset E) (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageFactorwiseArea s B =
      (2 * Real.pi) * ((∑ e : E, stageDegrees s B e : ℤ) : ℝ) := by
  change (∑ e : E, stageFactorArea s e) B = _
  rw [LinearMap.sum_apply, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    stageFactorArea_eq_two_pi_mul_stageDegrees s e B

end JainFirst.Pairwise.GraphCoefficients
