module

public import JainFirst.Pairwise.NativeCylindricalTraceIncomingArea
public import JainFirst.Pairwise.NativeCylindricalTraceMaslov
public import JainFirst.EquatorRelativeArea
public import JainFirst.EquatorTorusMaslovGenerators
public import JainFirst.Pairwise.NativeCylindricalTraceHemisphereMaslov
import all JainFirst.Pairwise.NativeCylindricalTraceHemisphereMaslov
import all JainFirst.Pairwise.NativeCylindricalTraceIncomingTangents
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorDisc
import all JainFirst.EquatorRelativeArea

/-!
# Normalized geometric monotonicity of the actual cylindrical trace

The four explicit hemispheres are tested using actual integration and
actual determinant winding. Their images generate relative second homology,
so the result is a statement on every trace class, with no supplied character.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Pushforward from the standard equator-torus pair to the geometric trace. -/
abbrev cylindricalTraceModelPush {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :=
  TopPair.singularHomologyMap (cylindricalTraceIncomingSlicePair hR hsmall hq ≫
    cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2

/-- The area of the actual trace, evaluated on each incoming hemisphere. -/
theorem cylindricalTraceArea_hemisphere {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (v : Fin 2 × Bool) :
    cylindricalTraceRelativeArea hR hsmall (cylindricalTraceModelPush hR hsmall hq (hemisphereClass v)) =
      2 * Real.pi := by
  unfold cylindricalTraceModelPush
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    cylindricalTraceRelativeArea_incoming]
  exact cylindricalTraceIncoming_area_hemisphere hR hsmall hq v

/-- Restriction of the geometric trace Maslov character to the product torus
is its ordinary two-factor character. -/
theorem cylindricalTraceMaslov_eq_equatorTorus {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    cylindricalTraceModelPush hR hsmall hq ≫ cylindricalTraceRelativeMaslov hR hsmall =
      equatorTorusRelativeMaslov 2 := by
  apply equatorTorusRelativeHom_eq_maslov_of_hemispheres
  exact fun v ↦ cylindricalTraceMaslov_hemisphere hR hsmall hq v

/-- The two hemispheres in one factor add to the image of its positive
absolute sphere generator, with the other factor held at the equator unit. -/
theorem cylindricalTraceFactorSphere_class (i : Fin 2) :
    hemisphereClass (i, false) + hemisphereClass (i, true) =
      (equatorTorusPair 2).singularHomologyπ Zₘ 2
        (ContinuousMap.singularHomologyMap ℤ 2 (TopPair.Hom.fst (equatorTorusFactor 1 i)).hom
          equatorRiemannSphereClass) := by
  change (TopPair.singularHomologyMap (equatorTorusFactor 1 i) Zₘ 2)
      (EquatorDisc.standard false 1).relClass +
      (TopPair.singularHomologyMap (equatorTorusFactor 1 i) Zₘ 2)
      (EquatorDisc.standard true 1).relClass = _
  rw [← map_add, standardHemisphere_sum_eq_sphereImage]
  exact (ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality (equatorTorusFactor 1 i) Zₘ 2) equatorRiemannSphereClass).symm

/-- The positive sphere in each factor has the actual trace periods `(4π, 4)`. -/
theorem cylindricalTraceFactorSphere_periods {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) (i : Fin 2) :
    let b := cylindricalTraceModelPush hR hsmall hq ((equatorTorusPair 2).singularHomologyπ Zₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 (TopPair.Hom.fst (equatorTorusFactor 1 i)).hom
        equatorRiemannSphereClass))
    cylindricalTraceRelativeArea hR hsmall b = 4 * Real.pi ∧
      cylindricalTraceRelativeMaslov hR hsmall b = 4 := by
  dsimp only
  rw [← cylindricalTraceFactorSphere_class, map_add, map_add, map_add]
  rw [cylindricalTraceArea_hemisphere hR hsmall hq (i, false),
    cylindricalTraceArea_hemisphere hR hsmall hq (i, true),
    cylindricalTraceMaslov_hemisphere hR hsmall hq (i, false),
    cylindricalTraceMaslov_hemisphere hR hsmall hq (i, true)]
  constructor <;> ring

private def traceMaslovScale : ℤ →ₗ[ℤ] ℝ :=
  LinearMap.smulRight LinearMap.id Real.pi

private theorem traceMaslovScale_apply (n : ℤ) : traceMaslovScale n = Real.pi * (n : ℝ) := by
  change n • Real.pi = Real.pi * (n : ℝ)
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, mul_comm]

/-- On the complete actual cylindrical trace, the symplectic area is `π`
times its geometric integral determinant-Maslov character. -/
theorem cylindricalTraceRelativeArea_eq_pi_mul_maslov {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
    cylindricalTraceRelativeArea hR hsmall b =
      Real.pi * (cylindricalTraceRelativeMaslov hR hsmall b : ℝ) := by
  let q := 5 * R + 1
  have hq : 5 * R < q := by dsimp [q]; linarith
  let j := cylindricalTraceModelPush hR hsmall hq
  have h : (j ≫ cylindricalTraceRelativeArea hR hsmall).hom =
      traceMaslovScale.comp (j ≫ cylindricalTraceRelativeMaslov hR hsmall).hom := by
    apply (equatorTorusHemisphereBasis 2).ext
    intro v
    simp only [equatorTorusHemisphereBasis_apply]
    change cylindricalTraceRelativeArea hR hsmall (j (hemisphereClass v)) =
      traceMaslovScale (cylindricalTraceRelativeMaslov hR hsmall (j (hemisphereClass v)))
    rw [cylindricalTraceArea_hemisphere hR hsmall hq v,
      cylindricalTraceMaslov_hemisphere hR hsmall hq v, traceMaslovScale_apply]
    push_cast
    ring
  obtain ⟨a, rfl⟩ := cylindricalTraceHemispherePair_homologyTwo_surjective hR hsmall hq b
  exact (DFunLike.congr_fun h a).trans (traceMaslovScale_apply _)

/-- The complete native trace has even geometric Maslov character. -/
theorem cylindricalTraceRelativeMaslov_even {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
    Even (cylindricalTraceRelativeMaslov hR hsmall b) := by
  let q := 5 * R + 1
  have hq : 5 * R < q := by dsimp [q]; linarith
  obtain ⟨a, rfl⟩ := cylindricalTraceHemispherePair_homologyTwo_surjective hR hsmall hq b
  change Even ((cylindricalTraceModelPush hR hsmall hq ≫ cylindricalTraceRelativeMaslov hR hsmall) a)
  rw [cylindricalTraceMaslov_eq_equatorTorus, equatorTorusRelativeMaslov_eq_sum]
  exact ⟨_, two_mul _⟩

/-- The geometric trace Maslov character has image exactly the even integers.
The positive generator is the pushforward of an actual coordinate hemisphere. -/
theorem cylindricalTraceRelativeMaslov_range {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (n : ℤ) : (∃ b, cylindricalTraceRelativeMaslov hR hsmall b = n) ↔ Even n := by
  constructor
  · rintro ⟨b, rfl⟩
    exact cylindricalTraceRelativeMaslov_even hR hsmall b
  · rintro ⟨k, rfl⟩
    let q := 5 * R + 1
    have hq : 5 * R < q := by dsimp [q]; linarith
    let b := cylindricalTraceModelPush hR hsmall hq (hemisphereClass (0, false))
    refine ⟨k • b, ?_⟩
    rw [map_zsmul]
    change k * cylindricalTraceRelativeMaslov hR hsmall b = k + k
    rw [cylindricalTraceMaslov_hemisphere hR hsmall hq (0, false)]
    ring

/-- The least positive value of the geometric trace character is two. -/
theorem cylindricalTraceRelativeMaslov_minimal {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsLeast {n : ℤ | 0 < n ∧ ∃ b, cylindricalTraceRelativeMaslov hR hsmall b = n} 2 := by
  refine ⟨⟨by norm_num, (cylindricalTraceRelativeMaslov_range hR hsmall 2).2 ⟨1, by norm_num⟩⟩, ?_⟩
  rintro n ⟨hn, hμ⟩
  obtain ⟨k, rfl⟩ := (cylindricalTraceRelativeMaslov_range hR hsmall n).1 hμ
  omega

private def tracePositiveHemisphereDisc {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : Floer.Disc Iₘ (cylindricalTrace hR) where
  toFun z := (cylindricalTraceIncomingPlanar q, OnePoint.homeomorphSphere (z : OnePoint ℂ),
    roundCircleInclusion 1)
  smooth := by
    have h := (roundRiemannSphere.contMDiff.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).comp
      cylindricalTraceOnePoint_coe_smooth
    have he : (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘ ((↑) : ℂ → OnePoint ℂ) =
        fun z : ℂ ↦ OnePoint.homeomorphSphere (z : OnePoint ℂ) :=
      funext fun _ ↦ roundRiemannSphere_apply _
    rw [he] at h
    exact (contMDiff_const.prodMk (h.prodMk contMDiff_const)).contMDiffOn
  boundary z hz :=
    (cylindricalTraceIncomingCylinder hR hsmall
      (⟨q, hq⟩, (⟨z, hz⟩ : Circle), (1 : Circle))).property

private theorem tracePositiveHemisphereDisc_pair {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    (tracePositiveHemisphereDisc hR hsmall hq).pairMap = traceHemisphereMap hR hsmall hq (0, false) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro x
  change (cylindricalTraceIncomingPlanar q,
    OnePoint.homeomorphSphere (diskComplexParameter x : OnePoint ℂ), roundCircleInclusion 1) = _
  rw [traceHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.Hom.fst_comp,
    TopCat.comp_app]
  change _ = TopPair.Hom.fst (cylindricalTraceIncomingSlicePair hR hsmall hq)
    (TopPair.Hom.fst (traceEquatorHemisphereMap (0, false)) x)
  rw [cylindricalTraceIncomingSlicePair_fst, traceEquatorHemisphereMap,
    TopPair.Hom.fst_comp, TopCat.comp_app, equatorTorusFactor_apply, equatorTorusFactor_apply]
  simp only [equatorTorusInclusion, roundCircleInclusion, ContinuousMap.coe_mk, Pi.one_apply,
    Circle.coe_one, Fin.isValue, ↓reduceIte]
  have he : TopPair.Hom.fst (EquatorDisc.standard false 1).pairMap x =
      (diskComplexParameter x : OnePoint ℂ) := by
    change EquatorDisc.standard false 1 (diskComplexParameter x) = _
    rw [EquatorDisc.standard_apply, Circle.coe_one, one_mul]
    exact OnePoint.affineChart_symm_apply _
  rw [he, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- Maslov number two is realized by a smooth disc with boundary on the actual trace. -/
theorem cylindricalTraceDisc_exists_maslov_two {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ u : Floer.Disc Iₘ (cylindricalTrace hR), cylindricalTraceRelativeMaslov hR hsmall u.relClass = 2 := by
  have hq : 5 * R < 5 * R + 1 := by linarith
  refine ⟨tracePositiveHemisphereDisc hR hsmall hq, ?_⟩
  rw [Floer.Disc.relClass, tracePositiveHemisphereDisc_pair]
  change cylindricalTraceRelativeMaslov hR hsmall
    (TopPair.singularHomologyMap (traceEquatorHemisphereMap (0, false) ≫
      cylindricalTraceIncomingSlicePair hR hsmall hq ≫
      cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 complexOrientedDiskClass) = 2
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, traceEquatorHemisphereMap_class]
  exact cylindricalTraceMaslov_hemisphere hR hsmall hq (0, false)

/-- The half-Maslov character on the literal trace pair is integer-valued. -/
def cylindricalTraceHalfMaslov {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ↥((cylindricalTracePair hR).singularHomology Zₘ 2) →+ ℤ where
  toFun b := cylindricalTraceRelativeMaslov hR hsmall b / 2
  map_zero' := by simp
  map_add' a b := by
    have h (c : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
        (cylindricalTraceRelativeMaslov hR hsmall c / 2) * 2 =
          cylindricalTraceRelativeMaslov hR hsmall c :=
      Int.ediv_mul_cancel (even_iff_two_dvd.1 (cylindricalTraceRelativeMaslov_even hR hsmall c))
    apply mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [add_mul, h a, h b, ← map_add]
    exact h (a + b)

/-- Doubling the actual trace half-Maslov character recovers its determinant winding. -/
theorem cylindricalTraceHalfMaslov_two_mul {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
    2 * cylindricalTraceHalfMaslov hR hsmall b = cylindricalTraceRelativeMaslov hR hsmall b := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (even_iff_two_dvd.1 (cylindricalTraceRelativeMaslov_even hR hsmall b))

/-- For every actual native disc, the trace's area and determinant winding
satisfy the geometric monotonicity relation. -/
theorem cylindricalTraceDisc_area_eq_pi_mul_maslov {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (u : Floer.Disc Iₘ (cylindricalTrace hR)) :
    u.area nativeLiftedCollarForm = Real.pi * (cylindricalTraceRelativeMaslov hR hsmall u.relClass : ℝ) :=
  (cylindricalTraceDisc_area_eq hR hsmall u).trans
    (cylindricalTraceRelativeArea_eq_pi_mul_maslov hR hsmall u.relClass)

end JainFirst.Pairwise.GraphTrace
