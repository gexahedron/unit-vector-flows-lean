module

public import JainFirst.AntidiagonalMaslov
public import JainFirst.AntidiagonalRelative
public import JainFirst.TrineCapDegree
import JainFirst.TrineEquatorReflection
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The integral relative class of the antidiagonal cap

In the first sphere, localize at the affine origin. The radial cap and a
negatively scaled affine disk are homotopic as maps of this local pair. Their
homology classes therefore have the same signed coordinate.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti Filter
open scoped unitInterval

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
private abbrev D₂ : TopCat.{0} := TopCat.disk 2
private abbrev S₁ : TopCat.{0} := TopCat.diskBoundary 2
private abbrev δD : S₁ ⟶ D₂ := TopCat.diskBoundaryInclusion 2
local notation "S" => TopCat.of UnitSphere

/-- Convert the standard disk into the complex coordinates used by the radial cap. -/
def antidiagonalCapParameter (p : TopCat.disk.{0} 2) : AntidiagonalCapDisk :=
  ⟨diskComplexParameter p, by
    change dist (diskComplexParameter p) 0 ≤ 1
    rw [dist_zero_right]
    change ‖Complex.orthonormalBasisOneI.repr.symm p.down.val‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp p.down.property⟩

private theorem antidiagonalCapParameter_boundary (w : S₁) :
    antidiagonalCapParameter (δD w) =
      antidiagonalCapBoundary (sphereOneIsoCircleUnlifted.hom w) := by
  apply Subtype.ext
  change diskComplexParameter (δD w) = _
  rw [antidiagonalCapBoundary_coe]
  exact diskComplexParameter_boundary_eq_circle w

private def roundCapSphere : C(D₂, UnitSphere) :=
  ⟨fun p => OnePoint.homeomorphSphere (antidiagonalCapSphere (antidiagonalCapParameter p)),
    (OnePoint.homeomorphSphere.continuous.comp continuous_antidiagonalCapSphere).comp
      (diskComplexParameter.continuous.subtype_mk _)⟩

private theorem roundCapSphere_boundary (w : S₁) : roundCapSphere (δD w) = roundSphereNorth := by
  unfold roundCapSphere
  change OnePoint.homeomorphSphere (antidiagonalCapSphere (antidiagonalCapParameter (δD w))) = _
  rw [antidiagonalCapParameter_boundary, antidiagonalCapSphere_boundary,
    roundSphereNorth_eq_homeomorphSphere_infty]

private def numerator (q : I × D₂) : ℂ :=
  Complex.exp (((Real.pi * (q.1 : ℝ) : ℝ) : ℂ) * Complex.I) * diskComplexParameter q.2

private def denominator (q : I × D₂) : ℝ :=
  (1 - (q.1 : ℝ)) * Real.sqrt (1 - Complex.normSq (diskComplexParameter q.2)) + (q.1 : ℝ)

private theorem continuous_numerator : Continuous numerator := by
  unfold numerator
  have h : Continuous fun q : I × D₂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul h)).mul continuous_const)).mul
      (diskComplexParameter.continuous.comp continuous_snd)

private theorem continuous_denominator : Continuous denominator := by
  unfold denominator
  have h : Continuous fun q : I × D₂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hd : Continuous fun q : I × D₂ => Complex.normSq (diskComplexParameter q.2) :=
    Complex.continuous_normSq.comp (diskComplexParameter.continuous.comp continuous_snd)
  exact ((continuous_const.sub h).mul (Real.continuous_sqrt.comp (continuous_const.sub hd))).add h

private theorem numerator_ne_zero_of_diskComplexParameter_ne_zero {q : I × D₂}
    (h : diskComplexParameter q.2 ≠ 0) : numerator q ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) h

private theorem numerator_ne_zero_of_denominator_eq_zero {q : I × D₂}
    (h : denominator q = 0) : numerator q ≠ 0 := by
  apply numerator_ne_zero_of_diskComplexParameter_ne_zero
  intro e
  unfold denominator at h
  simp [e] at h

private def capContraction (q : I × D₂) : OnePoint ℂ :=
  if denominator q ≠ 0 then ((numerator q / (denominator q : ℂ) : ℂ) : OnePoint ℂ)
  else OnePoint.infty

private theorem capContraction_eq_inverse (q : I × D₂) (hn : numerator q ≠ 0) :
    capContraction q = OnePoint.invChart.symm ((denominator q : ℂ) / numerator q) := by
  by_cases hd : denominator q ≠ 0
  · rw [capContraction, ite_eq_left hd,
      OnePoint.invChart_symm_of_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.2 hd) hn), inv_div]
  · have hz : denominator q = 0 := not_ne_iff.mp hd
    simp [capContraction, hz]

private theorem continuous_capContraction : Continuous capContraction := by
  rw [continuous_iff_continuousAt]
  intro q
  have hd := Complex.continuous_ofReal.comp continuous_denominator
  by_cases h : denominator q ≠ 0
  · have hc := continuous_numerator.continuousAt.div hd.continuousAt (Complex.ofReal_ne_zero.2 h)
    refine (OnePoint.continuous_coe.continuousAt.comp hc).congr ?_
    filter_upwards [(isOpen_ne_fun continuous_denominator continuous_const).mem_nhds h] with q' hq'
    simp [capContraction, hq']
  · have hn := numerator_ne_zero_of_denominator_eq_zero (not_ne_iff.mp h)
    have hc := hd.continuousAt.div continuous_numerator.continuousAt hn
    have hinv : Continuous (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
      refine continuousOn_univ.mp ?_
      simpa only [OpenPartialHomeomorph.symm_source, OnePoint.invChart_target] using
        (OnePoint.invChart.symm : OpenPartialHomeomorph ℂ (OnePoint ℂ)).continuousOn
    refine (hinv.continuousAt.comp hc).congr ?_
    filter_upwards [(isOpen_ne_fun continuous_numerator continuous_const).mem_nhds hn] with q' hq'
    exact (capContraction_eq_inverse q' hq').symm

private theorem capContraction_start (p : D₂) :
    capContraction (0, p) = antidiagonalCapSphere (antidiagonalCapParameter p) := by
  have hn : numerator (0, p) = diskComplexParameter p := by simp [numerator]
  have hd : denominator (0, p) = Real.sqrt (1 - Complex.normSq (diskComplexParameter p)) := by
    simp [denominator]
  have hNorm : Complex.normSq (diskComplexParameter p) ≤ 1 := by
    have h := (antidiagonalCapParameter p).property
    change dist (diskComplexParameter p) 0 ≤ 1 at h
    rw [dist_zero_right] at h
    rw [← Complex.sq_norm]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (diskComplexParameter p)) h 2
  have hEq : denominator (0, p) ≠ 0 ↔ Complex.normSq (diskComplexParameter p) < 1 := by
    rw [hd, ne_eq, Real.sqrt_eq_zero (sub_nonneg.2 hNorm)]
    constructor
    · intro h
      exact lt_of_le_of_ne hNorm (fun he => h (by rw [he, sub_self]))
    · intro h
      exact ne_of_gt (sub_pos.2 h)
  rw [capContraction, antidiagonalCapSphere_apply]
  change (if denominator (0, p) ≠ 0 then _ else _) =
    (if Complex.normSq (diskComplexParameter p) < 1 then _ else _)
  by_cases hi : Complex.normSq (diskComplexParameter p) < 1
  · rw [ite_eq_left (hEq.mpr hi), ite_eq_left hi, hn, hd]
    rfl
  · rw [ite_eq_right (fun h => hi (hEq.mp h)), ite_eq_right hi]

private theorem capContraction_end (p : D₂) :
    capContraction (1, p) = ((-diskComplexParameter p : ℂ) : OnePoint ℂ) := by
  have hn : numerator (1, p) = -diskComplexParameter p := by
    simp [numerator, Complex.exp_pi_mul_I]
  have hd : denominator (1, p) = 1 := by simp [denominator]
  simp [capContraction, hn, hd]

private def roundCapContraction : C(I × D₂, UnitSphere) :=
  ⟨fun q => OnePoint.homeomorphSphere (capContraction q),
    OnePoint.homeomorphSphere.continuous.comp continuous_capContraction⟩

private theorem roundCapContraction_boundary (t : I) (w : S₁) :
    roundCapContraction (t, δD w) ≠ affineRoundSphere 0 := by
  have hz : diskComplexParameter (δD w) ≠ 0 := by
    intro e
    have h := norm_diskComplexParameter_boundary w
    simp [e] at h
  have hn : numerator (t, δD w) ≠ 0 := numerator_ne_zero_of_diskComplexParameter_ne_zero hz
  intro h
  have hEq : capContraction (t, δD w) = ((0 : ℂ) : OnePoint ℂ) :=
    OnePoint.homeomorphSphere.injective h
  by_cases hd : denominator (t, δD w) ≠ 0
  · rw [capContraction, ite_eq_left hd] at hEq
    exact div_ne_zero hn (Complex.ofReal_ne_zero.2 hd) (OnePoint.coe_injective hEq)
  · rw [capContraction, ite_eq_right hd] at hEq
    exact OnePoint.infty_ne_coe (0 : ℂ) hEq

private theorem roundSphereNorth_ne_affineCenter : roundSphereNorth ≠ affineRoundSphere 0 :=
  (affineRoundSphere_ne_roundSphereNorth 0).symm

private def capToOriginLocalPair : diskBoundaryPair.{0} 2 ⟶ affineRoundSphereOriginPair := by
  let x : affineRoundSphereOriginPair.snd := ⟨roundSphereNorth, roundSphereNorth_ne_affineCenter⟩
  let g : C(S₁, affineRoundSphereOriginPair.snd) := ContinuousMap.const _ x
  exact TopPair.ofHom (TopCat.ofHom roundCapSphere) (TopCat.ofHom g) (by
    apply TopCat.ext
    intro w
    exact (roundCapSphere_boundary w).symm)

/-- The explicit cap as a map of the standard disk pair into the embedded antipodal graph pair. -/
def antidiagonalCapPairMap : diskBoundaryPair.{0} 2 ⟶ antidiagonalPair := by
  let f := roundCapSphere.prodMk (ContinuousMap.const D₂ (affineRoundSphere 0))
  let g := ContinuousMap.const S₁ roundSphereNorth
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom g) (by
    apply TopCat.ext
    intro w
    change (roundSphereNorth, -roundSphereNorth) = (roundCapSphere (δD w), affineRoundSphere 0)
    exact Prod.ext (roundCapSphere_boundary w).symm
      affineRoundSphere_zero_eq_neg_roundSphereNorth.symm)

/-- The ambient component is precisely the round image of the cap used for the Maslov loop. -/
theorem antidiagonalCapPairMap_fst_apply (p : TopCat.disk.{0} 2) :
    let w := antidiagonalCapDisc (antidiagonalCapParameter p)
    TopPair.Hom.fst antidiagonalCapPairMap p =
      (OnePoint.homeomorphSphere w.1, OnePoint.homeomorphSphere w.2) := by
  dsimp only
  rw [antidiagonalCapDisc_apply]
  unfold antidiagonalCapPairMap roundCapSphere affineRoundSphere
  rfl

private theorem negativeScale_ne_zero : ((-1 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by norm_num)

private abbrev negativeScaleCap : diskBoundaryPair.{0} 2 ⟶ affineRoundSphereOriginPair :=
  diskAffineLocalMap ((-1 : ℝ) : ℂ) negativeScale_ne_zero

private def capClassHomotopy : TopPair.Homotopy capToOriginLocalPair negativeScaleCap := by
  let F := roundCapContraction
  let b : C(I × S₁, I × D₂) :=
    ContinuousMap.fst.prodMk ((δD).hom.comp ContinuousMap.snd)
  let G : C(I × S₁, affineRoundSphereOriginPair.snd) :=
    ⟨fun p => ⟨F (b p), roundCapContraction_boundary p.1 p.2⟩,
      (F.continuous.comp b.continuous).subtype_mk _⟩
  have h0 (p : D₂) : F (0, p) = TopPair.Hom.fst capToOriginLocalPair p :=
    congrArg OnePoint.homeomorphSphere (capContraction_start p)
  have h1 (p : D₂) : F (1, p) = TopPair.Hom.fst negativeScaleCap p := by
    rw [diskAffineLocalMap_fst_apply]
    change OnePoint.homeomorphSphere (capContraction (1, p)) =
      affineRoundSphere (((-1 : ℝ) : ℂ) * diskComplexParameter p)
    rw [capContraction_end, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    rfl
  exact
    { fst := ⟨F, h0, h1⟩
      snd := ⟨G, fun w => Subtype.ext ((h0 _).trans (TopPair.Hom.w_apply _ w).symm),
        fun w => Subtype.ext ((h1 _).trans (TopPair.Hom.w_apply _ w).symm)⟩
      w := by ext; rfl }

private def localSphereFirstToOffDiagonal : affineRoundSphereOriginPair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.id UnitSphere).prodMk
      (ContinuousMap.const _ (affineRoundSphere 0))))
    (fun _ hx h => hx h)

private theorem localSphereFirstToOffDiagonal_fst :
    TopPair.Hom.fst localSphereFirstToOffDiagonal = TopCat.ofHom
      ((ContinuousMap.id UnitSphere).prodMk (ContinuousMap.const _ (affineRoundSphere 0))) :=
  TopPair.ofSubsetMap_fst _ _

private theorem capPairs_factor : antidiagonalCapPairMap ≫ antidiagonalPairToOffDiagonal =
    capToOriginLocalPair ≫ localSphereFirstToOffDiagonal := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, antidiagonalPairToOffDiagonal_fst,
    Category.comp_id, localSphereFirstToOffDiagonal_fst]
  apply TopCat.ext
  intro p
  rfl

private abbrev H₂ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ

private theorem secondHomology_const (x : UnitSphere) :
    H₂.map (TopCat.ofHom (ContinuousMap.const UnitSphere x)) = 0 := by
  let f : S ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (.const _ PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ S := TopCat.ofHom (.const _ x)
  change H₂.map (f ≫ g) = 0
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_src (H₂.map g) 0, comp_zero]

private theorem firstFactor_comp_diagonalAmbientDegree :
    H₂.map (TopPair.Hom.fst localSphereFirstToOffDiagonal) ≫ diagonalAmbientDegree =
      sphereTwoHomologyIso.hom := by
  erw [localSphereFirstToOffDiagonal_fst, diagonalAmbientDegree_def, ← Category.assoc,
    Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp]
  change (H₂.map (𝟙 S) + H₂.map (TopCat.ofHom (ContinuousMap.const UnitSphere
    (affineRoundSphere 0)))) ≫ sphereTwoHomologyIso.hom = _
  rw [CategoryTheory.Functor.map_id, secondHomology_const, add_zero, Category.id_comp]

private theorem firstLocalDegree_eq_affineDegree :
    TopPair.singularHomologyMap localSphereFirstToOffDiagonal Zₘ 2 ≫ diagonalRelativeDegree =
      affineRoundSphereDiagonalDegree := by
  let : IsIso (affineRoundSphereOriginPair.singularHomologyπ Zₘ 2) :=
    isIso_singularHomologyπ_affineRoundSphereOriginPair
  apply (cancel_epi (affineRoundSphereOriginPair.singularHomologyπ Zₘ 2)).mp
  erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
    singularHomologyπ_comp_diagonalRelativeDegree,
    singularHomologyπ_comp_affineRoundSphereDiagonalDegree]
  exact firstFactor_comp_diagonalAmbientDegree

private theorem negativeScaleCap_degree :
    (singularHomologyDiskBoundaryPairIso Zₘ 2).inv ≫
      TopPair.singularHomologyMap negativeScaleCap Zₘ 2 ≫ affineRoundSphereDiagonalDegree =
        -𝟙 Zₘ := by
  rw [diskAffineLocalMap_degree_eq_equator]
  exact affineRoundSphere_negScale_equator_degree (-1) (by norm_num)
    (TopPair.Hom.snd (diskToRoundSpherePuncturedPair ((-1 : ℝ) : ℂ) negativeScale_ne_zero))
    (diskToRoundSpherePuncturedPair_snd_value ((-1 : ℝ) : ℂ) negativeScale_ne_zero)

/-- The relative class of the explicit cap in Tau Ceti's disk orientation convention. -/
def antidiagonalCapClass : Zₘ ⟶ antidiagonalPair.singularHomology Zₘ 2 :=
  (singularHomologyDiskBoundaryPairIso Zₘ 2).inv ≫
    TopPair.singularHomologyMap antidiagonalCapPairMap Zₘ 2

/-- Tau Ceti's standard disk generator maps to the negative factor-sphere generator. -/
theorem antidiagonalCapClass_degree : antidiagonalCapClass ≫ antidiagonalSecondHomologyIso.hom =
    -𝟙 Zₘ := by
  rw [antidiagonalCapClass, antidiagonalSecondHomologyIso_hom]
  change ((singularHomologyDiskBoundaryPairIso Zₘ 2).inv ≫
      TopPair.singularHomologyMap antidiagonalCapPairMap Zₘ 2) ≫
      TopPair.singularHomologyMap antidiagonalPairToOffDiagonal Zₘ 2 ≫ diagonalRelativeDegree = _
  rw [Category.assoc, ← Category.assoc (TopPair.singularHomologyMap antidiagonalCapPairMap Zₘ 2),
    ← TopPair.singularHomologyMap_comp, capPairs_factor, TopPair.singularHomologyMap_comp,
    Category.assoc (TopPair.singularHomologyMap capToOriginLocalPair Zₘ 2),
    firstLocalDegree_eq_affineDegree, capClassHomotopy.congr_singularHomologyMap Zₘ 2]
  exact negativeScaleCap_degree

/-- The signed cap generator is exactly the negative of the normalized first sphere class. -/
theorem antidiagonalCapClass_eq_neg_sphereFactor :
    antidiagonalCapClass (1 : ℤ) = -antidiagonalSphereFactorClass (affineRoundSphere 0) false := by
  apply antidiagonalSecondHomologyIso.toLinearEquiv.injective
  change antidiagonalSecondHomologyIso.hom (antidiagonalCapClass (1 : ℤ)) =
    antidiagonalSecondHomologyIso.hom (-antidiagonalSphereFactorClass (affineRoundSphere 0) false)
  rw [← ModuleCat.comp_apply, antidiagonalCapClass_degree, map_neg,
    antidiagonalSecondHomologyIso_sphereFactor]
  rfl

end JainFirst
