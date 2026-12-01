module

public import JainFirst.DiscHomologyCore
public import JainFirst.Pairwise.NativeTrineIntersectionDegrees

@[expose] public section

/-! The actual common-circle filling and its native relative class. -/
noncomputable section
open AlgebraicTopology CategoryTheory Metric Set TauCeti WithLp
open scoped BigOperators
namespace JainFirst.Pairwise.NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The positive nonreal cube root, in exact radical coordinates. -/
def capCubeRoot : ℂ := -(1 / 2) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

/-- The two orders of the equilateral phases, corresponding to the two common circles. -/
def capPhase (reverse : Bool) : Fin 3 → ℂ :=
  if reverse then ![1, star capCubeRoot, capCubeRoot]
  else ![1, capCubeRoot, star capCubeRoot]

private theorem rootThree_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem rootThree_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem capCubeRoot_normSq : Complex.normSq capCubeRoot = 1 := by
  simp [capCubeRoot, Complex.normSq_apply]
  nlinarith [rootThree_sq]

theorem capCubeRoot_sq : capCubeRoot ^ 2 = star capCubeRoot := by
  apply Complex.ext <;> norm_num [capCubeRoot, pow_two] <;> nlinarith [rootThree_sq]

theorem capPhase_forward : capPhase false = ![1, capCubeRoot, capCubeRoot ^ 2] := by
  rw [capCubeRoot_sq]
  rfl

theorem capPhase_reverse : capPhase true = ![1, capCubeRoot ^ 2, capCubeRoot] := by
  rw [capCubeRoot_sq]
  rfl

theorem capPhase_normSq (reverse : Bool) (i : Fin 3) : Complex.normSq (capPhase reverse i) = 1 := by
  cases reverse <;> fin_cases i <;> simp [capPhase, capCubeRoot_normSq]

theorem capPhase_sum (reverse : Bool) : capPhase reverse 0 +
    (capPhase reverse 1 + capPhase reverse 2) = 0 := by
  cases reverse <;> apply Complex.ext <;> simp [capPhase, capCubeRoot] <;> ring

private theorem capCubeRoot_ne_star : capCubeRoot ≠ star capCubeRoot := by
  intro h
  have him := congrArg Complex.im h
  norm_num [capCubeRoot] at him
  linarith [rootThree_pos]

private theorem capCubeRoot_ne_one : capCubeRoot ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [capCubeRoot] at hre

private theorem capCubeRoot_star_ne_one : star capCubeRoot ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [capCubeRoot] at hre

theorem capPhase_complement_ne (reverse : Bool) (i : Fin 3) :
    capPhase reverse (i + 1) ≠ capPhase reverse (i + 2) := by
  cases reverse <;> fin_cases i
  · simpa [capPhase] using capCubeRoot_ne_star
  · simpa [capPhase] using capCubeRoot_star_ne_one
  · simpa [capPhase] using capCubeRoot_ne_one.symm
  · simpa [capPhase] using capCubeRoot_ne_star.symm
  · simpa [capPhase] using capCubeRoot_ne_one
  · simpa [capPhase] using capCubeRoot_star_ne_one.symm

/-- The actual affine component maps into the Riemann sphere. -/
def capAffineComponent (reverse : Bool) (i : Fin 3) : C(ℂ, OnePoint ℂ) :=
  ⟨fun z => ((capPhase reverse i * z : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)⟩

/-- The simultaneous hemisphere filling, as an actual map to three native round spheres. -/
def commonCircleCap (reverse : Bool) : C(ℂ, TrineProduct) :=
  (affineRoundSphere.comp ⟨fun z => capPhase reverse 0 * z,
    continuous_const.mul continuous_id⟩).prodMk
  ((affineRoundSphere.comp ⟨fun z => capPhase reverse 1 * z,
    continuous_const.mul continuous_id⟩).prodMk
   (affineRoundSphere.comp ⟨fun z => capPhase reverse 2 * z,
    continuous_const.mul continuous_id⟩))

private theorem affineRoundSphere_unit_coordinates (w : ℂ) (hw : Complex.normSq w = 1) :
    ofLp (affineRoundSphere w : Vec3) = ![w.re, -w.im, 0] := by
  change ofLp (OnePoint.homeomorphSphere (w : OnePoint ℂ) : Vec3) = _
  rw [OnePoint.coe_homeomorphSphere, ofLp_toLp, OnePoint.sphereCoords_coe, hw]
  ext i
  fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul] <;> ring

/-- The boundary of this actual filling lies on the native trine. -/
theorem commonCircleCap_boundary (reverse : Bool) (z : ℂ) (hz : ‖z‖ = 1) :
    trineMomentCoordinates (commonCircleCap reverse z) = 0 := by
  have hn (i : Fin 3) : Complex.normSq (capPhase reverse i * z) = 1 := by
    rw [Complex.normSq_mul, capPhase_normSq, one_mul, Complex.normSq_eq_norm_sq, hz, one_pow]
  apply (trineMomentCoordinates_eq_zero_iff _).2
  apply (trineMoment_eq_zero_iff _).2
  apply (ofLp_injective (p := 2))
  change ofLp ((affineRoundSphere (capPhase reverse 0 * z) : Vec3) +
    ((affineRoundSphere (capPhase reverse 1 * z) : Vec3) +
      (affineRoundSphere (capPhase reverse 2 * z) : Vec3))) = ofLp (0 : Vec3)
  rw [ofLp_add, ofLp_add, ofLp_zero, affineRoundSphere_unit_coordinates _ (hn 0),
    affineRoundSphere_unit_coordinates _ (hn 1), affineRoundSphere_unit_coordinates _ (hn 2)]
  have hs : capPhase reverse 0 * z + (capPhase reverse 1 * z + capPhase reverse 2 * z) = 0 := by
    rw [← add_mul, ← add_mul, capPhase_sum, zero_mul]
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  ext i
  fin_cases i
  · change (capPhase reverse 0 * z).re +
      ((capPhase reverse 1 * z).re + (capPhase reverse 2 * z).re) = 0
    simpa only [Complex.add_re, Complex.zero_re] using hre
  · change -(capPhase reverse 0 * z).im +
      (-(capPhase reverse 1 * z).im + -(capPhase reverse 2 * z).im) = 0
    simp only [Complex.add_im, Complex.zero_im] at him
    linarith
  · change (0 : ℝ) + (0 + 0) = 0
    norm_num

/-- The same actual boundary also lies on the product of the three round equators. -/
theorem commonCircleCap_boundary_equator (reverse : Bool) (z : ℂ) (hz : ‖z‖ = 1)
    (i : Fin 3) : (trineSphereProjection i (commonCircleCap reverse z) : Vec3) 2 = 0 := by
  have hn (j : Fin 3) : Complex.normSq (capPhase reverse j * z) = 1 := by
    rw [Complex.normSq_mul, capPhase_normSq, one_mul, Complex.normSq_eq_norm_sq, hz, one_pow]
  have he (j : Fin 3) : (affineRoundSphere (capPhase reverse j * z) : Vec3) 2 = 0 := by
    exact congrFun (affineRoundSphere_unit_coordinates _ (hn j)) 2
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2

/-- The actual parametrized common circle, valued in the native trine. -/
def commonCircleBoundary (reverse : Bool) : C(Circle, TrineLevel) :=
  ⟨fun z => ⟨commonCircleCap reverse z, commonCircleCap_boundary reverse z z.norm_coe⟩,
    ((commonCircleCap reverse).continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem commonCircleBoundary_val (reverse : Bool) (z : Circle) :
    (commonCircleBoundary reverse z).val = commonCircleCap reverse z := rfl

/-- The actual map of the disk-boundary pair into the native trine pair. -/
def commonCircleCapPairMap (reverse : Bool) : diskBoundaryPair.{0} 2 ⟶ trinePair := by
  let f := (commonCircleCap reverse).comp diskComplexParameter
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : trineMomentCoordinates (g w) = 0 :=
    commonCircleCap_boundary reverse _ (norm_diskComplexParameter_boundary w)
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w => ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The boundary part of the actual pair map is the displayed common-circle parametrization. -/
theorem commonCircleCapPairMap_boundary (reverse : Bool) (w : TopCat.diskBoundary.{0} 2) :
    TopPair.Hom.snd (commonCircleCapPairMap reverse) w =
      commonCircleBoundary reverse (sphereOneIsoCircleUnlifted.hom w) := by
  apply Subtype.ext
  change commonCircleCap reverse (diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)) = _
  rw [diskComplexParameter_boundary_eq_circle]
  rfl

/-- The actual cap class obtained using the repository's standard relative disk generator. -/
def commonCircleStandardCapClass (reverse : Bool) : IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
    ((singularHomologyDiskBoundaryPairIso Zₘ 2).inv 1)

/-- The degree-positive native cap class. The sign is calibrated by the actual
round-sphere diagonal degree; no comparison with a separate symplectic or complex
fundamental-class convention is asserted here. -/
def commonCircleCapClass (reverse : Bool) : IntegralTrineRelativeSecondHomology :=
  -commonCircleStandardCapClass reverse

/-- The two displayed native cap classes differ only by orientation reversal. -/
theorem commonCircleStandardCapClass_eq_neg (reverse : Bool) :
    commonCircleStandardCapClass reverse = -commonCircleCapClass reverse := by
  simp [commonCircleCapClass]


end JainFirst.Pairwise.NativeTrineWeights
