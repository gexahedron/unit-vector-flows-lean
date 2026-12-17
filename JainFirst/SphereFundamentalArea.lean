module

public import JainFirst.RelativeExactStokes
import all JainFirst.RoundAreaNormalization
import all JainFirst.TrineAreaPrimitive
public import JainFirst.TrineSphereLocalDegree
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
import all JainFirst.MayerVietorisRelative
import all JainFirst.TrineSphereLocalDegree
import all JainFirst.SphereLocalDegreeCore
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Diffeomorphism.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The round area of the sphere generator

In the south-pole chart, the area form is exact and the boundary of a cap is the sum of
two semicircles on the equator. Stokes gives area `2π` for the cap. Reflection across the
equator fixes the boundary and reverses the area form, so subtracting the reflected cap
gives a smooth cycle of area `4π`. Two Mayer–Vietoris boundaries compute the degree of the
cycle in the project's suspension convention.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex HomologicalComplex Metric Set TauCeti WithLp
open scoped ContDiff Manifold Simplicial InnerProductSpace

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "𝕀" => unitInterval
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S" => TopCat.of UnitSphere

/-! ## The affine cap -/

private abbrev radius : ℝ := Real.sqrt 3

private theorem radius_sq : radius ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem radius_ne_zero : radius ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'

private def southChart (z : ℂ) : UnitSphere := roundAffineChart (radius⁻¹ • z)

private theorem contMDiff_southChart : ContMDiff Iℂ (𝓡 2) ∞ southChart :=
  contMDiff_roundAffineChart.comp (radius⁻¹ • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff

private def capPrimitive : SmoothForm Iℂ ℂ ℝ 1 := (1 / 2 : ℝ) • trineAreaPrimitive

private theorem mpullback_southChart_sphereAreaForm :
    mpullback Iℂ (𝓡 2) southChart sphereAreaForm.val = mextDeriv capPrimitive.val := by
  funext z
  apply complexTwoForms_ext
  let u : TangentSpace Iℂ z := (1 : ℂ)
  let v : TangentSpace Iℂ z := Complex.I
  change mpullback Iℂ (𝓡 2) southChart sphereAreaForm.val z ![u, v] = _
  refine (mpullback_apply_pair (I := Iℂ) (I' := 𝓡 2) southChart sphereAreaForm.val
    z u v).trans ?_
  refine (SmoothBundleForm.eval₂_apply sphereAreaForm (southChart z) _ _).symm.trans ?_
  rw [show mfderiv Iℂ (𝓡 2) southChart z =
      radius⁻¹ • mfderiv Iℂ (𝓡 2) roundAffineChart (radius⁻¹ • z) from
    (hasMFDerivAt_scaledRoundAffineChart radius⁻¹ z).mfderiv]
  change sphereAreaForm.eval₂ (roundAffineChart (radius⁻¹ • z))
    (radius⁻¹ • mfderiv Iℂ (𝓡 2) roundAffineChart (radius⁻¹ • z) (1 : ℂ))
    (radius⁻¹ • mfderiv Iℂ (𝓡 2) roundAffineChart (radius⁻¹ • z) Complex.I) = _
  rw [eval₂_scaledRoundAffineChart]
  erw [show capPrimitive.val = (1 / 2 : ℝ) • trineAreaPrimitive.val from rfl, mextDeriv_smul,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, mextDeriv_trineAreaPrimitive_basis]
  rw [← Complex.sq_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, radius_sq]
  norm_num
  ring

private def semicircle (r t : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (r * Real.cos (Real.pi * t), r * Real.sin (Real.pi * t))

private theorem contMDiff_semicircle (r : ℝ) : ContMDiff 𝓘(ℝ) Iℂ ∞ (semicircle r) :=
  (Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)).contMDiff

private theorem normSq_semicircle (r t : ℝ) : normSq (semicircle r t) = r ^ 2 := by
  change (r * Real.cos (Real.pi * t)) * (r * Real.cos (Real.pi * t)) +
    (r * Real.sin (Real.pi * t)) * (r * Real.sin (Real.pi * t)) = _
  calc
    _ = r ^ 2 * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem semicircle_zero (r : ℝ) : semicircle r 0 = r := by
  apply Complex.ext <;> simp [semicircle]

private theorem semicircle_one (r : ℝ) : semicircle r 1 = -(r : ℂ) := by
  apply Complex.ext <;> simp [semicircle]

private theorem semicircle_integral (r : ℝ) (hr : r ^ 2 = 3) :
    (SmoothSimplex.ofCurve (contMDiff_semicircle r)).integral capPrimitive.val = Real.pi := by
  rw [SmoothSimplex.integral_ofCurve, pathIntegral_def]
  have h (t : ℝ) : capPrimitive.val (semicircle r t)
      (fun _ ↦ Manifold.curveVelocity Iℂ (semicircle r) t) = Real.pi := by
    let v := Complex.equivRealProdCLM.symm
      (r * (-(Real.sin (Real.pi * t)) * Real.pi), r * (Real.cos (Real.pi * t) * Real.pi))
    have ht : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul Real.pi
    have hv : HasDerivAt (semicircle r) v t :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
        ((ht.cos.const_mul r).prodMk (ht.sin.const_mul r))
    rw [Manifold.curveVelocity_eq_deriv, hv.deriv]
    change (1 / 2 : ℝ) • trineAreaPrimitive.val (semicircle r t) (fun _ ↦ v) = _
    have hv₁ : (fun _ : Fin 1 ↦ v) = ![v] := by
      funext i
      fin_cases i
      rfl
    rw [hv₁]
    erw [trineAreaPrimitive_apply, normSq_semicircle, hr]
    change (1 / 2 : ℝ) * (4 / (3 + 3) *
      ((r * Real.cos (Real.pi * t)) * (r * (Real.cos (Real.pi * t) * Real.pi)) -
        (r * Real.sin (Real.pi * t)) * (r * (-Real.sin (Real.pi * t) * Real.pi)))) = _
    calc
      _ = (r ^ 2 / 3) * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) *
          Real.pi := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, hr]; norm_num
  simp_rw [h]
  simp

private abbrev complexChains := (smoothSingularSubcomplex Iℂ ℂ : SSet).chainComplex Zₘ
private abbrev sphereChains := (smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).chainComplex Zₘ

private def semicircleChain (r : ℝ) : complexChains.X 1 :=
  ((smoothSingularSubcomplex Iℂ ℂ : SSet).ιChainComplex (R := Zₘ)
    (SmoothSimplex.ofCurve (contMDiff_semicircle r))).hom 1

private theorem d_semicircleChain (r : ℝ) :
    complexChains.d 1 0 (semicircleChain r) =
      ((smoothSingularSubcomplex Iℂ ℂ : SSet).ιChainComplex (R := Zₘ)
          ((SmoothSimplex.equiv₀ Iℂ ℂ).symm (-(r : ℂ)))).hom 1 -
        ((smoothSingularSubcomplex Iℂ ℂ : SSet).ιChainComplex (R := Zₘ)
          ((SmoothSimplex.equiv₀ Iℂ ℂ).symm (r : ℂ))).hom 1 := by
  unfold semicircleChain
  rw [← ModuleCat.comp_apply, SSet.ιChainComplex_d, Fin.sum_univ_two]
  have h₀ := SmoothSimplex.δ_zero_ofCurve (contMDiff_semicircle r)
  have h₁ := SmoothSimplex.δ_one_ofCurve (contMDiff_semicircle r)
  simp only [semicircle_zero, semicircle_one] at h₀ h₁
  simp [h₀, h₁, sub_eq_add_neg]

private def equatorChain : complexChains.X 1 :=
  semicircleChain radius + semicircleChain (-radius)

private theorem exists_capChain :
    ∃ u : complexChains.X 2, complexChains.d 2 1 u = equatorChain := by
  have h : complexChains.d 1 0 equatorChain = 0 := by
    rw [equatorChain, map_add, d_semicircleChain, d_semicircleChain, Complex.ofReal_neg, neg_neg]
    abel
  let z := complexChains.moduleCatCyclesMk equatorChain 0 (by simp) h
  have hzero : Limits.IsZero (complexChains.homology 1) := by
    refine (isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of ℂ)
      (by decide : 1 ≠ 0)).of_iso ?_
    exact smoothSingularHomologyIso Iℂ ℂ Zₘ 1
  let : Subsingleton (complexChains.homology 1) := ModuleCat.isZero_iff_subsingleton.mp hzero
  have hz : complexChains.homologyπ 1 z = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := (complexChains.moduleCat_homologyπ_eq_zero_iff (m := 2) (by simp) z).mp hz
  refine ⟨u, ?_⟩
  rw [← moduleCat_iCycles_toCycles_apply, hu]
  exact iCycles_moduleCatCyclesMk ..

private theorem cap_integral (u : complexChains.X 2) (hu : complexChains.d 2 1 u = equatorChain) :
    integrationIntCochain sphereAreaForm.val
      ((SSet.chainComplexMap (smoothSingularSubcomplexMap southChart contMDiff_southChart)
        Zₘ).f 2 u) = 2 * Real.pi := by
  rw [← ModuleCat.comp_apply, integrationIntCochain_naturality,
    mpullback_southChart_sphereAreaForm,
    ← d_comp_integrationIntCochain (capPrimitive.isSmoothForm.of_le (by simp)),
    ModuleCat.comp_apply, hu, equatorChain, map_add]
  have he (r : ℝ) : integrationIntCochain capPrimitive.val (semicircleChain r) =
      (SmoothSimplex.ofCurve (contMDiff_semicircle r)).integral capPrimitive.val := by
    change (integrationIntCochain capPrimitive.val).hom (semicircleChain r) = _
    rw [semicircleChain, integrationIntCochain_ιChainComplex, one_smul]
  rw [he, he]
  rw [semicircle_integral radius radius_sq, semicircle_integral (-radius) (by simp)]
  ring

/-! ## The Mayer–Vietoris boundary of a decomposed cycle -/

private abbrev chains (X : TopCat.{0}) := (singularChains ℤ).obj X

private abbrev chainsMap {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  (singularChains ℤ).map f

private abbrev homologyMapOf {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  SSet.homologyMap (TopCat.toSSet.map f) Zₘ n

private abbrev inclusion {X : TopCat.{0}} (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom (ContinuousMap.subtypeVal U)

private theorem mayerVietorisδ_on_cycle {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {n : ℕ}
    (z : (chains X).cycles (n + 1)) (u : (chains (TopCat.of U)).X (n + 1))
    (v : (chains (TopCat.of V)).X (n + 1))
    (w : (chains (TopCat.of ↥(U ∩ V))).cycles n)
    (hz : (chains X).iCycles (n + 1) z =
      (chainsMap (inclusion U)).f (n + 1) u + (chainsMap (inclusion V)).f (n + 1) v)
    (hu : (chains (TopCat.of U)).d (n + 1) n u =
      (chainsMap (TopCat.openCoverLeftPair U V).map).f n
        ((chains (TopCat.of ↥(U ∩ V))).iCycles n w)) :
    (TopCat.mayerVietorisδ Zₘ hU hV hUV (n + 1) n).hom ((chains X).homologyπ (n + 1) z) =
      (chains (TopCat.of ↥(U ∩ V))).homologyπ n w := by
  let P := TopPair.toSSetPair.obj (TopCat.openCoverLeftPair U V)
  let Q := TopPair.toSSetPair.obj (TopPair.ofSubset V)
  let e := TopPair.toSSetPair.map (TopCat.openCoverLeftExcisionMap U V)
  let q : chains (TopCat.of U) ⟶ P.chainComplex Zₘ := P.chainComplexπ Zₘ
  let r : chains X ⟶ Q.chainComplex Zₘ := Q.chainComplexπ Zₘ
  have hq : (P.chainComplex Zₘ).d (n + 1) n (q.f (n + 1) u) = 0 := by
    rw [Hom.comm_apply, hu]
    change (q.f n).hom (((SSet.chainComplexMap P.hom Zₘ).f n).hom
      ((chains (TopCat.of ↥(U ∩ V))).iCycles n w)) = 0
    erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
    rfl
  let zU := (P.chainComplex Zₘ).moduleCatCyclesMk (q.f (n + 1) u) n (by simp) hq
  have hδ := (P.shortExact_chainComplexShortComplex Zₘ).moduleCat_δ_homologyπ
    (n + 1) n rfl zU u ((iCycles_moduleCatCyclesMk ..).symm) w hu.symm
  have hr : (r.f (n + 1)).hom ((chains X).iCycles (n + 1) z) =
      ((SSetPair.chainComplexMap e Zₘ).f (n + 1)).hom ((q.f (n + 1)).hom u) := by
    rw [hz, map_add]
    have hv : (r.f (n + 1)).hom ((chainsMap (inclusion V)).f (n + 1) v) = 0 := by
      change (r.f (n + 1)).hom ((SSet.chainComplexMap Q.hom Zₘ).f (n + 1) v) = 0
      erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
      rfl
    rw [hv, add_zero, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply]
    have he : SSet.chainComplexMap e.right Zₘ = chainsMap (inclusion U) := by
      change SSet.chainComplexMap
          (TopPair.toSSetPair.map (TopCat.openCoverLeftExcisionMap U V)).right Zₘ =
        chainsMap (inclusion U)
      rw [TopPair.toSSetPair_map_right, TopCat.openCoverLeftExcisionMap_fst]
      rfl
    have h := SSetPair.chainComplexπ_naturality Zₘ e
    rw [he] at h
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f (n + 1)) h) u
  have heq : (TopPair.ofSubset V).singularHomologyπ Zₘ (n + 1) ((chains X).homologyπ (n + 1) z) =
      (TopCat.openCoverLeftHomologyIso Zₘ hU hV hUV (n + 1)).hom
        ((P.chainComplex Zₘ).homologyπ (n + 1) zU) := by
    rw [TopCat.openCoverLeftHomologyIso_hom]
    change homologyMap r (n + 1) ((chains X).homologyπ (n + 1) z) =
      homologyMap (SSetPair.chainComplexMap e Zₘ) (n + 1)
        ((P.chainComplex Zₘ).homologyπ (n + 1) zU)
    rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ]
    congr 1
    apply moduleCat_iCycles_injective
    rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply,
      iCycles_moduleCatCyclesMk]
    exact hr
  erw [TopCat.mayerVietorisδ_eq_relativeδ, ModuleCat.comp_apply, ModuleCat.comp_apply,
    heq, Iso.hom_inv_id_apply]
  exact hδ

local instance {E : Type} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

set_option maxHeartbeats 800000 in
private theorem suspension_hom_comp_reducedι {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : sphere (0 : E) 1) (n : ℕ) :
    ((reducedSingularHomologySuccIso Zₘ n).app (TopCat.of (sphere (0 : E) 1))).inv ≫
      (reducedSingularHomologySphereSuccIso Zₘ p n).hom ≫
        (reducedSingularHomologyι Zₘ n).app _ =
      TopCat.mayerVietorisδ Zₘ (X := TopCat.of (sphere (0 : E) 1))
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) (n + 1) n ≫
          homologyMapOf (TopCat.ofHom (equatorHomotopyEquiv p).toFun) n := by
  let e := (reducedSingularHomologySuccIso Zₘ n).app (TopCat.of (sphere (0 : E) 1))
  have hι : e.hom = (reducedSingularHomologyι Zₘ (n + 1)).app (TopCat.of (sphere (0 : E) 1)) := by
    dsimp only [e]
    rw [Iso.app_hom, reducedSingularHomologySuccIso_hom]
  rw [reducedSingularHomologySphereSuccIso_hom]
  erw [← hι]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  have h := (reducedSingularHomologyι Zₘ n).naturality
    (TopCat.ofHom (equatorHomotopyEquiv p).toFun)
  change _ = (reducedSingularHomologyι Zₘ n).app _ ≫
    homologyMapOf (TopCat.ofHom (equatorHomotopyEquiv p).toFun) n at h
  erw [Category.assoc, h, ← Category.assoc, TopCat.reducedMayerVietorisδ_comp_ι]
  rfl


/-! ## The equator and its reflection -/

private abbrev sphereBasis := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev equatorSpace := (ℝ ∙ (roundSphereNorth : Vec3))ᗮ
private abbrev equatorBasis : OrthonormalBasis (Fin 2) ℝ equatorSpace := sphereBasis.orthogonalLast

private abbrev equatorReflection : Vec3 ≃ₗᵢ[ℝ] Vec3 := equatorSpace.reflection

private abbrev reflectSphere : UnitSphere → UnitSphere := equatorReflection.unitSphereEquiv

private theorem contMDiff_reflectSphere : ContMDiff (𝓡 2) (𝓡 2) ∞ reflectSphere := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  exact equatorReflection.contMDiff_unitSphereEquiv

private theorem mpullback_reflectSphere_sphereAreaForm :
    mpullback (𝓡 2) (𝓡 2) reflectSphere sphereAreaForm.val = -sphereAreaForm.val := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have hdet : LinearMap.det (equatorReflection.toLinearEquiv : Vec3 →ₗ[ℝ] Vec3) = -1 := by
    rw [← LinearEquiv.coe_det]
    exact linearEquiv_det_reflection_orthogonal_singleton
      (ne_zero_of_mem_unit_sphere roundSphereNorth)
  rw [sphereAreaForm_eq_sphereVolumeForm]
  funext x
  rw [Orientation.mpullback_unitSphereEquiv_sphereVolumeForm, hdet]
  simp

private theorem reflectSphere_north : reflectSphere roundSphereNorth = -roundSphereNorth := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coe_neg_sphere]
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _

private theorem coords_southChart_semicircle (ε t : ℝ) (hε : ε ^ 2 = 1) :
    ofLp (southChart (semicircle (ε * radius) t) : Vec3) =
      ![ε * Real.cos (Real.pi * t), -(ε * Real.sin (Real.pi * t)), 0] := by
  have h : radius⁻¹ • semicircle (ε * radius) t = semicircle ε t := by
    apply Complex.ext <;>
      simp [semicircle, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;>
      field_simp [radius_ne_zero] <;> rw [radius_sq]
  rw [southChart, h, roundAffineChart, OnePoint.coe_homeomorphSphere, ofLp_toLp,
    OnePoint.sphereCoords_coe, normSq_semicircle, hε]
  ext i
  fin_cases i <;> simp [semicircle] <;> ring

private theorem semicircle_mem_equatorSpace (ε t : ℝ) (hε : ε ^ 2 = 1) :
    (southChart (semicircle (ε * radius) t) : Vec3) ∈ equatorSpace := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change ⟪sphereBasis (Fin.last 2), (southChart (semicircle (ε * radius) t) : Vec3)⟫_ℝ = 0
  rw [EuclideanSpace.basisFun_inner]
  change ofLp (southChart (semicircle (ε * radius) t) : Vec3) (Fin.last 2) = _
  rw [coords_southChart_semicircle ε t hε]
  rfl

private theorem reflectSphere_semicircle (ε t : ℝ) (hε : ε ^ 2 = 1) :
    reflectSphere (southChart (semicircle (ε * radius) t)) =
      southChart (semicircle (ε * radius) t) := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact equatorSpace.reflection_mem_subspace_eq_self (semicircle_mem_equatorSpace ε t hε)

private theorem southChart_mem_northCompl (z : ℂ) :
    southChart z ∈ ({roundSphereNorth}ᶜ : Set UnitSphere) :=
  affineRoundSphere_ne_roundSphereNorth _

private theorem reflectSphere_southChart_mem_southCompl (z : ℂ) :
    reflectSphere (southChart z) ∈ ({-roundSphereNorth}ᶜ : Set UnitSphere) := by
  rw [mem_compl_iff, mem_singleton_iff, ← reflectSphere_north]
  exact fun h ↦ southChart_mem_northCompl z (equatorReflection.unitSphereEquiv.injective h)

private theorem semicircle_mem_poleCompl (ε t : ℝ) (hε : ε ^ 2 = 1) :
    southChart (semicircle (ε * radius) t) ∈
      ({roundSphereNorth}ᶜ ∩ {-roundSphereNorth}ᶜ : Set UnitSphere) := by
  refine ⟨southChart_mem_northCompl _, ?_⟩
  rw [← reflectSphere_semicircle ε t hε]
  exact reflectSphere_southChart_mem_southCompl _

private def semicircleInPuncturedSphere (ε : ℝ) (hε : ε ^ 2 = 1) :
    C(𝕀, roundSpherePuncturedPair.snd) :=
  ⟨fun t ↦ ⟨southChart (semicircle (ε * radius) t), semicircle_mem_poleCompl ε t hε⟩,
    (contMDiff_southChart.continuous.comp (contMDiff_semicircle _).continuous |>.comp
      continuous_subtype_val).subtype_mk _⟩

private def semicircleInEquator (ε : ℝ) (hε : ε ^ 2 = 1) : C(𝕀, roundSphereEquator) :=
  roundSphereToEquator.comp (semicircleInPuncturedSphere ε hε)

private theorem equatorProjection_coe_of_mem {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : sphere (0 : E) 1}
    (x : ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)))
    (hx : ((x.val : sphere (0 : E) 1) : E) ∈ (ℝ ∙ (p : E))ᗮ) :
    ((equatorHomotopyEquiv p x : (ℝ ∙ (p : E))ᗮ) : E) = (x.val : E) := by
  rw [coe_equatorHomotopyEquiv_apply, Submodule.starProjection_eq_self_iff.mpr hx]
  simp [NormedSpace.normalize, norm_eq_of_mem_sphere x.val]

private theorem coords_semicircleInEquator (ε : ℝ) (hε : ε ^ 2 = 1) (t : 𝕀) :
    ofLp (((semicircleInEquator ε hε t : equatorSpace) : Vec3)) =
      ![ε * Real.cos (Real.pi * t), -(ε * Real.sin (Real.pi * t)), 0] := by
  change ofLp ((equatorHomotopyEquiv roundSphereNorth
    (semicircleInPuncturedSphere ε hε t) : equatorSpace) : Vec3) = _
  erw [equatorProjection_coe_of_mem _ (semicircle_mem_equatorSpace ε t hε)]
  exact coords_southChart_semicircle ε t hε

private abbrev east : roundSphereEquator := ⟨equatorBasis 0, by simp⟩
private abbrev equatorPole : roundSphereEquator := ⟨equatorBasis (Fin.last 1), by simp⟩

private theorem coords_east :
    ofLp ((east : equatorSpace) : Vec3) = ![1, 0, 0] := by
  change ofLp (equatorBasis 0 : Vec3) = _
  erw [OrthonormalBasis.coe_orthogonalLast_apply sphereBasis]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Fin.castSucc]

private theorem coords_equatorPole :
    ofLp ((equatorPole : equatorSpace) : Vec3) = ![0, 1, 0] := by
  change ofLp (equatorBasis (Fin.last 1) : Vec3) = _
  erw [OrthonormalBasis.coe_orthogonalLast_apply sphereBasis]
  ext i
  fin_cases i <;>
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Fin.castSucc, Fin.last]

private theorem semicircleInEquator_pos_zero :
    semicircleInEquator 1 (by norm_num) 0 = east := by
  apply Subtype.ext
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [coords_semicircleInEquator, coords_east]
  simp

private theorem semicircleInEquator_pos_one :
    semicircleInEquator 1 (by norm_num) 1 = -east := by
  apply Subtype.ext
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [coords_semicircleInEquator]
  change _ = ofLp (-((east : equatorSpace) : Vec3))
  rw [ofLp_neg, coords_east]
  ext i
  fin_cases i <;> simp

private theorem semicircleInEquator_neg_one :
    semicircleInEquator (-1) (by norm_num) 1 = east := by
  apply Subtype.ext
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [coords_semicircleInEquator, coords_east]
  simp

private theorem semicircleInEquator_pos_ne_pole (t : 𝕀) :
    semicircleInEquator 1 (by norm_num) t ≠ equatorPole := by
  intro h
  have h' := congrArg (fun x : roundSphereEquator ↦ ofLp ((x : equatorSpace) : Vec3) 1) h
  rw [coords_semicircleInEquator, coords_equatorPole] at h'
  change -(1 * Real.sin (Real.pi * t)) = 1 at h'
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.prop.1) (mul_le_of_le_one_right Real.pi_pos.le t.prop.2)
  linarith

private theorem semicircleInEquator_neg_ne_neg_pole (t : 𝕀) :
    semicircleInEquator (-1) (by norm_num) t ≠ -equatorPole := by
  intro h
  have h' := congrArg (fun x : roundSphereEquator ↦ ofLp ((x : equatorSpace) : Vec3) 1) h
  change ofLp (((semicircleInEquator (-1) (by norm_num) t : equatorSpace) : Vec3)) 1 =
    ofLp (-((equatorPole : equatorSpace) : Vec3)) 1 at h'
  rw [coords_semicircleInEquator, ofLp_neg, coords_equatorPole] at h'
  change -(-1 * Real.sin (Real.pi * t)) = -1 at h'
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.prop.1) (mul_le_of_le_one_right Real.pi_pos.le t.prop.2)
  linarith

/-! ## The smooth sphere cycle -/

private abbrev southMap := TopCat.ofHom ⟨southChart, contMDiff_southChart.continuous⟩
private abbrev reflectionMap :=
  TopCat.ofHom ⟨reflectSphere, contMDiff_reflectSphere.continuous⟩

private abbrev southSmoothChainsMap :=
  SSet.chainComplexMap (smoothSingularSubcomplexMap southChart contMDiff_southChart) Zₘ

private abbrev reflectionSmoothChainsMap :=
  SSet.chainComplexMap (smoothSingularSubcomplexMap reflectSphere contMDiff_reflectSphere) Zₘ

private abbrev forgetChains {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type) [TopologicalSpace X]
    [ChartedSpace H X] :
    (smoothSingularSubcomplex I X : SSet).chainComplex Zₘ ⟶ chains (TopCat.of X) :=
  SSet.chainComplexMap (smoothSingularSubcomplex I X).ι Zₘ

private theorem forgetChains_comp_map {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {X Y : Type} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    {f : X → Y} (hf : ContMDiff I J ∞ f) :
    SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) Zₘ ≫ forgetChains J Y =
      forgetChains I X ≫ chainsMap (TopCat.ofHom ⟨f, hf.continuous⟩) := by
  change (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Zₘ).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Zₘ).map _) =
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Zₘ).map _ ≫
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Zₘ).map (TopCat.toSSet.map _)
  rw [← Functor.map_comp, ← Functor.map_comp, smoothSingularSubcomplexMap_ι]

private theorem forgetChains_semicircle (r : ℝ) :
    (forgetChains Iℂ ℂ).f 1 (semicircleChain r) =
      pathChain ℤ ⟨fun t : 𝕀 ↦ semicircle r t,
        (contMDiff_semicircle r).continuous.comp continuous_subtype_val⟩ := by
  change ((forgetChains Iℂ ℂ).f 1).hom (semicircleChain r) = _
  rw [semicircleChain, ← ModuleCat.comp_apply]
  erw [SSet.ι_chainComplexMap_f]
  exact congrArg (fun s ↦ ((TopCat.toSSet.obj (TopCat.of ℂ)).ιChainComplex (R := Zₘ) s).hom 1)
    (SmoothSimplex.coe_ofCurve (contMDiff_semicircle r))

private theorem reflection_fixed_on_boundary :
    reflectionSmoothChainsMap.f 1 (southSmoothChainsMap.f 1 equatorChain) =
      southSmoothChainsMap.f 1 equatorChain := by
  have h (ε : ℝ) (hε : ε ^ 2 = 1) :
      reflectionSmoothChainsMap.f 1 (southSmoothChainsMap.f 1 (semicircleChain (ε * radius))) =
        southSmoothChainsMap.f 1 (semicircleChain (ε * radius)) := by
    let hγ := contMDiff_semicircle (ε * radius)
    have mapCurve {γ : ℝ → UnitSphere} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) :
        (reflectionSmoothChainsMap.f 1).hom
          ((smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).ιChainComplex
            (R := Zₘ) (SmoothSimplex.ofCurve hγ) 1) =
          (smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).ιChainComplex
            (R := Zₘ) (SmoothSimplex.ofCurve (contMDiff_reflectSphere.comp hγ)) 1 := by
      rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f,
        SmoothSimplex.smoothSingularSubcomplexMap_app_ofCurve]
    have hs :
        (southSmoothChainsMap.f 1).hom (semicircleChain (ε * radius)) =
          (smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).ιChainComplex
            (R := Zₘ) (SmoothSimplex.ofCurve (contMDiff_southChart.comp hγ)) 1 := by
      rw [semicircleChain, ← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f,
        SmoothSimplex.smoothSingularSubcomplexMap_app_ofCurve]
    change (reflectionSmoothChainsMap.f 1).hom ((southSmoothChainsMap.f 1).hom
      (semicircleChain (ε * radius))) = (southSmoothChainsMap.f 1).hom _
    rw [hs, mapCurve]
    congr 3
    apply SmoothSimplex.ext
    intro t
    rw [SmoothSimplex.toContinuousMap_ofCurve_apply, SmoothSimplex.toContinuousMap_ofCurve_apply]
    exact reflectSphere_semicircle ε _ hε
  have hp := h 1 (by norm_num)
  have hn := h (-1) (by norm_num)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  simp only [equatorChain, map_add, hp, hn]

private def sphereCycle (u : complexChains.X 2) (hu : complexChains.d 2 1 u = equatorChain) :
    sphereChains.cycles 2 :=
  sphereChains.moduleCatCyclesMk
    (southSmoothChainsMap.f 2 u - reflectionSmoothChainsMap.f 2 (southSmoothChainsMap.f 2 u))
    1 (by simp) (by
      rw [map_sub, Hom.comm_apply, Hom.comm_apply reflectionSmoothChainsMap,
        Hom.comm_apply southSmoothChainsMap, hu, reflection_fixed_on_boundary, sub_self])

private theorem sphereCycle_integral (u : complexChains.X 2)
    (hu : complexChains.d 2 1 u = equatorChain) :
    integrationIntCochain sphereAreaForm.val (sphereChains.iCycles 2 (sphereCycle u hu)) =
      4 * Real.pi := by
  have hneg : integrationIntCochain (-sphereAreaForm.val) =
      -integrationIntCochain sphereAreaForm.val := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply]
    let τ : SmoothSimplex (𝓡 2) UnitSphere 2 := σ
    have h₁ := integrationIntCochain_ιChainComplex (-sphereAreaForm.val) τ 1
    have h₂ := integrationIntCochain_ιChainComplex sphereAreaForm.val τ 1
    simp only [one_smul, SmoothSimplex.integral_neg] at h₁ h₂
    exact h₁.trans (congrArg Neg.neg h₂.symm)
  have h (x : sphereChains.X 2) :
      integrationIntCochain sphereAreaForm.val (reflectionSmoothChainsMap.f 2 x) =
        -integrationIntCochain sphereAreaForm.val x := by
    rw [← ModuleCat.comp_apply, integrationIntCochain_naturality,
      mpullback_reflectSphere_sphereAreaForm, hneg]
    rfl
  rw [sphereCycle, iCycles_moduleCatCyclesMk, map_sub, h, cap_integral u hu]
  ring

/-! ## The degree of the equatorial boundary -/

private def twoPathCycle {X : TopCat.{0}} (a b : C(𝕀, X)) (h₀ : a 0 = b 1) (h₁ : a 1 = b 0) :
    (chains X).cycles 1 :=
  (chains X).moduleCatCyclesMk (pathChain ℤ a + pathChain ℤ b) 0 (by simp) (by
    change ((singularChains ℤ).obj X).d 1 0 (pathChain ℤ a + pathChain ℤ b) = 0
    rw [map_add, singularChains_d_pathChain, singularChains_d_pathChain, h₀, h₁]
    abel)

private def puncturedSphereBoundary : (chains (TopCat.of roundSpherePuncturedPair.snd)).cycles 1 :=
  twoPathCycle (semicircleInPuncturedSphere 1 (by norm_num))
    (semicircleInPuncturedSphere (-1) (by norm_num))
    (by
      apply Subtype.ext
      change southChart (semicircle (1 * radius) 0) = southChart (semicircle (-1 * radius) 1)
      simp [semicircle_zero, semicircle_one])
    (by
      apply Subtype.ext
      change southChart (semicircle (1 * radius) 1) = southChart (semicircle (-1 * radius) 0)
      simp [semicircle_zero, semicircle_one])

private theorem iCycles_puncturedSphereBoundary :
    (chains (TopCat.of roundSpherePuncturedPair.snd)).iCycles 1 puncturedSphereBoundary =
      pathChain ℤ (semicircleInPuncturedSphere 1 (by norm_num)) +
        pathChain ℤ (semicircleInPuncturedSphere (-1) (by norm_num)) :=
  iCycles_moduleCatCyclesMk ..

private abbrev equatorLeft : Set roundSphereEquator := {equatorPole}ᶜ
private abbrev equatorRight : Set roundSphereEquator := {-equatorPole}ᶜ
private abbrev equatorLeftPair :=
  TopCat.openCoverLeftPair (X := TopCat.of roundSphereEquator) equatorLeft equatorRight

private abbrev equatorOverlap : TopCat := TopCat.of ↥(equatorLeft ∩ equatorRight)

private def leftArc : C(𝕀, equatorLeft) :=
  ⟨fun t ↦ ⟨semicircleInEquator 1 (by norm_num) t, semicircleInEquator_pos_ne_pole t⟩,
    (semicircleInEquator 1 (by norm_num)).continuous.subtype_mk _⟩

private def rightArc : C(𝕀, equatorRight) :=
  ⟨fun t ↦ ⟨semicircleInEquator (-1) (by norm_num) t, semicircleInEquator_neg_ne_neg_pole t⟩,
    (semicircleInEquator (-1) (by norm_num)).continuous.subtype_mk _⟩

private def eastInOverlap : equatorOverlap :=
  ⟨east, by
    constructor
    · rw [← semicircleInEquator_pos_zero]
      exact semicircleInEquator_pos_ne_pole 0
    · rw [← semicircleInEquator_neg_one]
      exact semicircleInEquator_neg_ne_neg_pole 1⟩

private def westInOverlap : equatorOverlap :=
  ⟨-east, neg_mem_compl_singleton_inter_compl_singleton_neg eastInOverlap.prop⟩

private def pointDifference {X : TopCat.{0}} (x y : X) : (chains X).cycles 0 :=
  (chains X).cycles₀Iso.inv
    (simplexChain (TopCat.toSSetObj₀Equiv.symm x) (1 : ℤ) -
      simplexChain (TopCat.toSSetObj₀Equiv.symm y) (1 : ℤ))

private theorem homologyπ_pointDifference {X : TopCat.{0}} (x y : X) :
    (chains X).homologyπ 0 (pointDifference x y) =
      (singularHomology₀Section Zₘ x).hom 1 - (singularHomology₀Section Zₘ y).hom 1 := by
  have h (p : X) :
      (chains X).homologyπ 0 ((chains X).cycles₀Iso.inv (pointChain ℤ p)) =
        (singularHomology₀Section Zₘ p).hom 1 := by
    rw [singularHomology₀Section_def]
    exact ConcreteCategory.congr_hom
      (SSet.ιChainComplex_cycles₀Iso_inv_homologyπ (R := Zₘ) (TopCat.toSSetObj₀Equiv.symm p)) 1
  rw [pointDifference, map_sub, map_sub, h, h]
  rfl

private abbrev equatorProjection := TopCat.ofHom (equatorHomotopyEquiv equatorPole).toFun

private abbrev equatorZeroPoint :
    sphere (0 : (ℝ ∙ (equatorPole : equatorSpace))ᗮ) 1 :=
  ⟨equatorBasis.orthogonalLast 0, by simp⟩

private theorem equatorProjection_east : equatorProjection eastInOverlap = equatorZeroPoint := by
  apply Subtype.ext
  apply Subtype.ext
  change ((equatorHomotopyEquiv equatorPole eastInOverlap :
    (ℝ ∙ (equatorPole : equatorSpace))ᗮ) : equatorSpace) =
      (equatorBasis.orthogonalLast 0 : equatorSpace)
  have h : (equatorBasis.orthogonalLast 0 : equatorSpace) = (east : equatorSpace) := by
    rw [OrthonormalBasis.coe_orthogonalLast_apply]
    rfl
  rw [equatorProjection_coe_of_mem _ (h ▸ (equatorBasis.orthogonalLast 0).prop), h]
  rfl

private theorem equatorProjection_west : equatorProjection westInOverlap = -equatorZeroPoint := by
  apply Subtype.ext
  apply Subtype.ext
  change ((equatorHomotopyEquiv equatorPole westInOverlap :
    (ℝ ∙ (equatorPole : equatorSpace))ᗮ) : equatorSpace) =
      -(equatorBasis.orthogonalLast 0 : equatorSpace)
  have h : (equatorBasis.orthogonalLast 0 : equatorSpace) = (east : equatorSpace) := by
    rw [OrthonormalBasis.coe_orthogonalLast_apply]
    rfl
  have hw : (-(east : equatorSpace)) ∈ (ℝ ∙ (equatorPole : equatorSpace))ᗮ := by
    rw [← h]
    exact neg_mem (equatorBasis.orthogonalLast 0).prop
  rw [equatorProjection_coe_of_mem _ hw, h]
  rfl

set_option maxHeartbeats 800000 in
private theorem equator_degree :
    roundSphereEquatorHomologyIso.hom
      (roundSphereEquatorHomologyMap
        ((chains (TopCat.of roundSpherePuncturedPair.snd)).homologyπ 1 puncturedSphereBoundary)) =
      1 := by
  let f := TopCat.ofHom roundSphereToEquator
  let E := TopCat.of roundSphereEquator
  let z : (chains E).cycles 1 := cyclesMap (chainsMap f) 1 puncturedSphereBoundary
  let d := pointDifference westInOverlap eastInOverlap
  have hz : (chains E).iCycles 1 z =
      (chainsMap (inclusion (X := E) equatorLeft)).f 1 (pathChain ℤ leftArc) +
      (chainsMap (inclusion (X := E) equatorRight)).f 1 (pathChain ℤ rightArc) := by
    dsimp only [z]
    rw [moduleCat_iCycles_cyclesMap_apply, iCycles_puncturedSphereBoundary, map_add]
    change ((singularChains ℤ).map f).f 1 _ + ((singularChains ℤ).map f).f 1 _ =
      ((singularChains ℤ).map (inclusion (X := E) equatorLeft)).f 1 _ +
      ((singularChains ℤ).map (inclusion (X := E) equatorRight)).f 1 _
    rw [singularChains_map_f_pathChain, singularChains_map_f_pathChain,
      singularChains_map_f_pathChain, singularChains_map_f_pathChain]
    rfl
  have hleft : (chains (TopCat.of equatorLeft)).d 1 0 (pathChain ℤ leftArc) =
      (chainsMap equatorLeftPair.map).f 0 ((chains equatorOverlap).iCycles 0 d) := by
    let g : equatorOverlap ⟶ TopCat.of equatorLeft := equatorLeftPair.map
    change ((singularChains ℤ).obj (TopCat.of equatorLeft)).d 1 0 (pathChain ℤ leftArc) =
      (chainsMap g).f 0 ((chains equatorOverlap).iCycles 0 d)
    rw [singularChains_d_pathChain]
    have hd : (chains equatorOverlap).iCycles 0 d =
        pointChain ℤ westInOverlap - pointChain ℤ eastInOverlap :=
      Iso.inv_hom_id_apply ((chains equatorOverlap).cycles₀Iso) _
    rw [hd, map_sub]
    have h (x : equatorOverlap) : (chainsMap g).f 0 (pointChain ℤ x) = pointChain ℤ (g x) := by
      unfold pointChain
      rw [singularChains_map_f_simplexChain, TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]
    rw [h westInOverlap, h eastInOverlap,
      show leftArc 1 = g westInOverlap from Subtype.ext semicircleInEquator_pos_one,
      show leftArc 0 = g eastInOverlap from Subtype.ext semicircleInEquator_pos_zero]
  have hδ := mayerVietorisδ_on_cycle (X := E) (U := equatorLeft) (V := equatorRight)
    isOpen_compl_singleton isOpen_compl_singleton
    (compl_singleton_union_compl_singleton_neg one_ne_zero equatorPole)
    z (pathChain ℤ leftArc) (pathChain ℤ rightArc) d hz hleft
  let s := ((reducedSingularHomologySuccIso Zₘ 0).app E).inv ≫
    (reducedSingularHomologySphereSuccIso Zₘ equatorPole 0).hom
  let e := reducedSingularHomologySphereIso Zₘ equatorBasis.orthogonalLast
  let ι₀ := (reducedSingularHomologyι Zₘ 0).app (TopCat.of
    (sphere (0 : (ℝ ∙ (equatorPole : equatorSpace))ᗮ) 1))
  have he : (s ≫ ι₀).hom ((chains E).homologyπ 1 z) = (e.inv ≫ ι₀).hom 1 := by
    rw [show s ≫ ι₀ = _ from
      (Category.assoc _ _ _).trans (suspension_hom_comp_reducedι equatorPole 0)]
    erw [ModuleCat.comp_apply, hδ]
    change homologyMapOf equatorProjection 0
      ((chains equatorOverlap).homologyπ 0 (pointDifference westInOverlap eastInOverlap)) = _
    erw [homologyπ_pointDifference, map_sub, reducedSingularHomologySphereIso_inv_ι]
    change (homologyMapOf equatorProjection 0).hom
        ((singularHomology₀Section Zₘ westInOverlap).hom 1) -
      (homologyMapOf equatorProjection 0).hom
        ((singularHomology₀Section Zₘ eastInOverlap).hom 1) =
      (singularHomology₀Section Zₘ (-equatorZeroPoint)).hom 1 -
        (singularHomology₀Section Zₘ equatorZeroPoint).hom 1
    have h (x : equatorOverlap) :
        (homologyMapOf equatorProjection 0).hom ((singularHomology₀Section Zₘ x).hom 1) =
          (singularHomology₀Section Zₘ (equatorProjection x)).hom 1 :=
      ConcreteCategory.congr_hom (singularHomology₀Section_naturality Zₘ equatorProjection x) 1
    exact congrArg₂ (· - ·)
      ((h westInOverlap).trans (congrArg (fun x ↦ (singularHomology₀Section Zₘ x).hom 1)
        equatorProjection_west))
      ((h eastInOverlap).trans (congrArg (fun x ↦ (singularHomology₀Section Zₘ x).hom 1)
        equatorProjection_east))
  have h : s.hom ((chains E).homologyπ 1 z) = e.inv 1 :=
    (ModuleCat.mono_iff_injective ι₀).mp inferInstance he
  have hIso : roundSphereEquatorHomologyIso.hom = s ≫ e.hom := by
    rw [roundSphereEquatorHomologyIso_hom, reducedSingularHomologySphereIso_succ, Iso.trans_hom]
    exact (Category.assoc _ _ _).symm
  erw [hIso, ModuleCat.comp_apply]
  change e.hom (s.hom (roundSphereEquatorHomologyMap
    ((chains (TopCat.of roundSpherePuncturedPair.snd)).homologyπ 1 puncturedSphereBoundary))) = _
  have hmap : roundSphereEquatorHomologyMap
      ((chains (TopCat.of roundSpherePuncturedPair.snd)).homologyπ 1 puncturedSphereBoundary) =
        (chains E).homologyπ 1 z :=
    moduleCat_homologyMap_homologyπ _ _ _
  rw [hmap, h, Iso.inv_hom_id_apply]

/-! ## The degree of the sphere cycle -/

private abbrev northCompl : Set UnitSphere := {roundSphereNorth}ᶜ
private abbrev southCompl : Set UnitSphere := {-roundSphereNorth}ᶜ

private def southMapToOpen : TopCat.of ℂ ⟶ TopCat.of northCompl :=
  TopCat.ofHom ⟨fun z ↦ ⟨southChart z, southChart_mem_northCompl z⟩,
    contMDiff_southChart.continuous.subtype_mk _⟩

private def northMapToOpen : TopCat.of ℂ ⟶ TopCat.of southCompl :=
  TopCat.ofHom ⟨fun z ↦ ⟨reflectSphere (southChart z), reflectSphere_southChart_mem_southCompl z⟩,
    (contMDiff_reflectSphere.continuous.comp contMDiff_southChart.continuous).subtype_mk _⟩

private theorem chainsMap_comp {X Y W : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ W) :
    chainsMap (f ≫ g) = chainsMap f ≫ chainsMap g := by
  exact Functor.map_comp (singularChains ℤ) f g

private theorem southMap_boundary :
    (chainsMap southMapToOpen).f 1 ((forgetChains Iℂ ℂ).f 1 equatorChain) =
      (chainsMap roundSpherePuncturedPair.map).f 1
        ((chains (TopCat.of roundSpherePuncturedPair.snd)).iCycles 1 puncturedSphereBoundary) := by
  have h (ε : ℝ) (hε : ε ^ 2 = 1) :
      (chainsMap southMapToOpen).f 1 ((forgetChains Iℂ ℂ).f 1 (semicircleChain (ε * radius))) =
      (chainsMap roundSpherePuncturedPair.map).f 1
        (pathChain ℤ (semicircleInPuncturedSphere ε hε)) := by
    rw [forgetChains_semicircle]
    change ((singularChains ℤ).map southMapToOpen).f 1 _ =
      ((singularChains ℤ).map roundSpherePuncturedPair.map).f 1 _
    rw [singularChains_map_f_pathChain, singularChains_map_f_pathChain]
    rfl
  have hp := h 1 (by norm_num)
  have hn := h (-1) (by norm_num)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  erw [iCycles_puncturedSphereBoundary, equatorChain, map_add, map_add, map_add, hp, hn]
  rfl

set_option maxHeartbeats 1000000 in
private theorem smoothing_sphereCycle (u : complexChains.X 2)
    (hu : complexChains.d 2 1 u = equatorChain) :
    (smoothSingularHomologyIso (𝓡 2) UnitSphere Zₘ 2).hom
      (sphereChains.homologyπ 2 (sphereCycle u hu)) = sphereTwoHomologyIso.inv 1 := by
  let q := forgetChains Iℂ ℂ
  let p := forgetChains (𝓡 2) UnitSphere
  let z := cyclesMap p 2 (sphereCycle u hu)
  let u₀ := q.f 2 u
  let uS := (chainsMap southMapToOpen).f 2 u₀
  let uN := - (chainsMap northMapToOpen).f 2 u₀
  have hs : (chainsMap (inclusion (X := S) northCompl)).f 2 uS =
      p.f 2 (southSmoothChainsMap.f 2 u) := by
    have he : southMap = southMapToOpen ≫ inclusion (X := S) northCompl := by
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    have h : southSmoothChainsMap ≫ p = q ≫ chainsMap southMap :=
      forgetChains_comp_map contMDiff_southChart
    rw [he, chainsMap_comp, ← Category.assoc] at h
    exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f 2) h) u).symm
  have hn : (chainsMap (inclusion (X := S) southCompl)).f 2 uN =
      -p.f 2 (reflectionSmoothChainsMap.f 2 (southSmoothChainsMap.f 2 u)) := by
    have he : southMap ≫ reflectionMap = northMapToOpen ≫ inclusion (X := S) southCompl := by
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    have h : southSmoothChainsMap ≫ reflectionSmoothChainsMap ≫ p =
        q ≫ chainsMap (southMap ≫ reflectionMap) := by
      have hr : reflectionSmoothChainsMap ≫ p = p ≫ chainsMap reflectionMap :=
        forgetChains_comp_map contMDiff_reflectSphere
      have hsmooth : southSmoothChainsMap ≫ p = q ≫ chainsMap southMap :=
        forgetChains_comp_map contMDiff_southChart
      rw [hr, ← Category.assoc, hsmooth, Category.assoc, chainsMap_comp]
    rw [he, chainsMap_comp, ← Category.assoc] at h
    dsimp only [uN]
    rw [map_neg]
    exact congrArg Neg.neg (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f 2) h) u).symm
  have hz : (chains S).iCycles 2 z =
      (chainsMap (inclusion (X := S) northCompl)).f 2 uS +
        (chainsMap (inclusion (X := S) southCompl)).f 2 uN := by
    change (chains S).iCycles 2 (cyclesMap p 2 _) = _
    rw [moduleCat_iCycles_cyclesMap_apply, sphereCycle, iCycles_moduleCatCyclesMk,
      map_sub, hs, hn, sub_eq_add_neg]
  have hboundary : (chains (TopCat.of northCompl)).d 2 1 uS =
      (chainsMap roundSpherePuncturedPair.map).f 1
        ((chains (TopCat.of roundSpherePuncturedPair.snd)).iCycles 1 puncturedSphereBoundary) := by
    dsimp only [uS, u₀]
    rw [Hom.comm_apply, Hom.comm_apply, hu]
    exact southMap_boundary
  have huv := compl_singleton_union_compl_singleton_neg one_ne_zero roundSphereNorth
  have hδ := mayerVietorisδ_on_cycle (X := S) (U := northCompl) (V := southCompl)
    isOpen_compl_singleton isOpen_compl_singleton huv z uS uN puncturedSphereBoundary hz hboundary
  have hdeg : sphereTwoHomologyIso.hom = TopCat.mayerVietorisδ Zₘ
      isOpen_compl_singleton isOpen_compl_singleton huv 2 1 ≫
        roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
    let a := roundSphereSouthLocalPair.singularHomologyπ Zₘ 2
    let b := roundSphereSouthExcision.inv
    let c := roundSpherePuncturedPair.singularHomologyδ Zₘ 2 1
    let r := roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom
    have hmv : TopCat.mayerVietorisδ Zₘ (X := S)
        isOpen_compl_singleton isOpen_compl_singleton huv 2 1 = a ≫ b ≫ c :=
      TopCat.mayerVietorisδ_eq_relativeδ Zₘ (X := S)
        isOpen_compl_singleton isOpen_compl_singleton huv 1
    have hlocal : sphereTwoHomologyIso.hom = a ≫ b ≫ c ≫ r :=
      sphereTwoHomologyIso_hom_eq_local
    have hassoc : (a ≫ b ≫ c) ≫ r = a ≫ b ≫ c ≫ r :=
      (Category.assoc a (b ≫ c) r).trans (congrArg (fun t ↦ a ≫ t) (Category.assoc b c r))
    have hcompare := congrArg (fun t ↦ t ≫ r) hmv.symm
    exact hlocal.trans (hassoc.symm.trans hcompare)
  rw [smoothSingularHomologyIso_hom]
  change homologyMap p 2 (sphereChains.homologyπ 2 (sphereCycle u hu)) = _
  rw [moduleCat_homologyMap_homologyπ]
  change (chains S).homologyπ 2 z = _
  apply (ModuleCat.mono_iff_injective sphereTwoHomologyIso.hom).mp inferInstance
  rw [Iso.inv_hom_id_apply, hdeg]
  erw [ModuleCat.comp_apply, hδ, ModuleCat.comp_apply]
  exact equator_degree

/-- The suspension-normalized integral generator of the round sphere has a smooth
representative whose period for the outward area form is `4π`. -/
theorem exists_smoothSphereCycle_area :
    ∃ z : ((smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).chainComplex Zₘ).cycles 2,
      (smoothSingularHomologyIso (𝓡 2) UnitSphere Zₘ 2).hom
        (((smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).chainComplex Zₘ).homologyπ 2 z) =
          sphereTwoHomologyIso.inv 1 ∧
      integrationIntCochain sphereAreaForm.val
        (((smoothSingularSubcomplex (𝓡 2) UnitSphere : SSet).chainComplex Zₘ).iCycles 2 z) =
          4 * Real.pi := by
  obtain ⟨u, hu⟩ := exists_capChain
  exact ⟨sphereCycle u hu, smoothing_sphereCycle u hu, sphereCycle_integral u hu⟩

end JainFirst
