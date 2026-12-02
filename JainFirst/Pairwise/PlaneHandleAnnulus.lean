module

public import JainFirst.Pairwise.NativeCircleEdgeCollar
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# The plane-handle chart in the reduced annulus

The complex coordinate w = x + iH is sent to height H / 2 and angle
π + 2x. The cylinder area dθ ∧ dh is therefore exactly the standard area
of the w plane on this chart.
-/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

local notation "IFlat" => 𝓘(ℝ, ℂ × ℂ)
local notation "IComplexPair" => ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
local notation "IAnnulus" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 1)
local notation "IChart" => ModelWithCorners.prod 𝓘(ℝ, ℂ) IAnnulus
local notation "ISpherePair" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (𝓡 2)

/-- The nonpolar rectangle on which the longitude has a single branch. -/
def annulusChartDomain : Opens (ℂ × ℂ) :=
  ⟨{z | |z.2.im| < 2 ∧ |z.2.re| < Real.pi / 2},
    (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const)⟩

@[simp] theorem mem_annulusChartDomain (z : ℂ × ℂ) :
    z ∈ annulusChartDomain ↔ |z.2.im| < 2 ∧ |z.2.re| < Real.pi / 2 := Iff.rfl

private def longitudeDomain : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

/-- The height coordinate used in both the reduced chart and its sphere lift. -/
def annulusHeight (z : annulusChartDomain) : heightDomain :=
  ⟨(z : ℂ × ℂ).2.im / 2, by
    have hz := abs_lt.mp z.property.1
    constructor <;> linarith⟩

private def annulusLongitude (z : annulusChartDomain) : longitudeDomain :=
  ⟨Real.pi + 2 * (z : ℂ × ℂ).2.re, by
    have hz := abs_lt.mp z.property.2
    constructor <;> linarith⟩

theorem contMDiff_annulusHeight :
    ContMDiff IFlat 𝓘(ℝ) ∞ annulusHeight := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain annulusHeight).mp
  exact ((Complex.imCLM.contDiff.comp contDiff_snd).div_const 2).contMDiff.comp
    contMDiff_subtype_val

private theorem contMDiff_annulusLongitude :
    ContMDiff IFlat 𝓘(ℝ) ∞ annulusLongitude := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff longitudeDomain annulusLongitude).mp
  exact (contDiff_const.add (contDiff_const.mul
    (Complex.reCLM.contDiff.comp contDiff_snd))).contMDiff.comp contMDiff_subtype_val

private theorem contMDiff_annulusComplexFst :
    ContMDiff IFlat 𝓘(ℝ, ℂ) ∞ (fun z : annulusChartDomain => (z : ℂ × ℂ).1) :=
  contDiff_fst.contMDiff.comp contMDiff_subtype_val

private theorem contMDiff_annulusComplexSnd :
    ContMDiff IFlat 𝓘(ℝ, ℂ) ∞ (fun z : annulusChartDomain => (z : ℂ × ℂ).2) :=
  contDiff_snd.contMDiff.comp contMDiff_subtype_val

private def longitudeCoordinates :
    annulusChartDomain ≃ₘ⟮IFlat, 𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ))⟯
      (ℂ × (heightDomain × longitudeDomain)) where
  toEquiv :=
    { toFun := fun z => ((z : ℂ × ℂ).1, (annulusHeight z, annulusLongitude z))
      invFun := fun p => ⟨(p.1, Complex.equivRealProdCLM.symm
        (((p.2.2 : ℝ) - Real.pi) / 2, 2 * (p.2.1 : ℝ))), by
          have hh := p.2.1.property
          have ht := p.2.2.property
          rw [mem_annulusChartDomain]
          simp only [Complex.equivRealProdCLM_symm_apply_im,
            Complex.equivRealProdCLM_symm_apply_re, abs_lt]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hh.1, hh.2, ht.1, ht.2]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Complex.ext <;>
            simp only [annulusHeight, annulusLongitude, Complex.equivRealProdCLM_symm_apply_re,
              Complex.equivRealProdCLM_symm_apply_im] <;> ring
      right_inv := by
        intro p
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> apply Subtype.ext <;>
            simp only [annulusHeight, annulusLongitude, Complex.equivRealProdCLM_symm_apply_re,
              Complex.equivRealProdCLM_symm_apply_im] <;> ring }
  contMDiff_toFun := contMDiff_annulusComplexFst.prodMk
    (contMDiff_annulusHeight.prodMk contMDiff_annulusLongitude)
  contMDiff_invFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff annulusChartDomain _).mp
    have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : heightDomain → ℝ) :=
      contMDiff_subtype_val
    have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : longitudeDomain → ℝ) :=
      contMDiff_subtype_val
    exact contMDiff_fst.prodMk_space (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((((ht.comp contMDiff_snd.snd).sub contMDiff_const).div_const 2).prodMk_space
        (contMDiff_const.mul (hh.comp contMDiff_snd.fst))))

/-- The actual reduced chart, with (h=H/2) and (	heta=pi+2x). -/
def annulusChart (z : annulusChartDomain) : ℂ × (heightDomain × Circle) :=
  ((z : ℂ × ℂ).1, (annulusHeight z, Circle.exp (Real.pi + 2 * (z : ℂ × ℂ).2.re)))

theorem annulusChart_isOpenEmbedding : Topology.IsOpenEmbedding annulusChart := by
  change Topology.IsOpenEmbedding
    (Prod.map id (Prod.map id (fun t : longitudeDomain => Circle.exp t)) ∘ longitudeCoordinates)
  exact (Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap
    circleExp_interval_isOpenEmbedding)).comp longitudeCoordinates.toHomeomorph.isOpenEmbedding

theorem annulusChart_isLocalDiffeomorph : IsLocalDiffeomorph IFlat IChart ∞ annulusChart := by
  have he : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (fun t : longitudeDomain => Circle.exp t) := by
    intro t
    exact (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ)) (n := ∞) (U := longitudeDomain) t).comp
      (hg := circleExp_isLocalDiffeomorph t)
  have hc := (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
    ((Diffeomorph.refl 𝓘(ℝ) heightDomain ∞).isLocalDiffeomorph.prodMap he)
  intro z
  exact (longitudeCoordinates.isLocalDiffeomorph z).comp (hg := hc (longitudeCoordinates z))

theorem contMDiff_annulusChart : ContMDiff IFlat IChart ∞ annulusChart :=
  annulusChart_isLocalDiffeomorph.contMDiff

/-- Reading the annulus as the actual nonpolar part of the native sphere. -/
def annulusSpherePoint (p : heightDomain × Circle) : UnitSphere := point p.1 p.2

theorem contMDiff_annulusSpherePoint : ContMDiff IAnnulus (𝓡 2) ∞ annulusSpherePoint :=
  contMDiff_circlePoint

private def heightAngleDiffeomorph :
    (heightDomain × ℝ) ≃ₘ⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ, Plane)⟯ angleDomain where
  toEquiv :=
    { toFun := fun p => ⟨(p.2, p.1), p.1.property⟩
      invFun := fun p => (⟨(p : Plane).2, p.property⟩, (p : Plane).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  contMDiff_toFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain _).mp
    exact contMDiff_snd.prodMk_space (contMDiff_subtype_val.comp contMDiff_fst)
  contMDiff_invFun := by
    have hh : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ) ∞
        (fun p : angleDomain => (⟨(p : Plane).2, p.property⟩ : heightDomain)) := by
      apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
      exact contDiff_snd.contMDiff.comp contMDiff_subtype_val
    exact hh.prodMk (contDiff_fst.contMDiff.comp contMDiff_subtype_val)

private theorem nativeAnglePoint_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, Plane) (𝓡 2) ∞ nativeAnglePoint := by
  intro p
  refine isLocalDiffeomorphAt_of_injective_mfderiv contMDiff_nativeAnglePoint.contMDiffOn
    isOpen_univ (mem_univ p) (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Plane)))
    (by simp) ?_ (by simp [Plane, Module.finrank_prod])
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have h₁ := nativeAnglePoint_area p v (0, 1)
  have h₂ := nativeAnglePoint_area p v (1, 0)
  rw [hv, SmoothBundleForm.eval₂_zero_left] at h₁ h₂
  apply Prod.ext
  · change v.1 = (0 : ℝ)
    change (0 : ℝ) = v.1 * 1 - v.2 * 0 at h₁
    simpa only [mul_one, mul_zero, sub_zero] using h₁.symm
  · change v.2 = (0 : ℝ)
    change (0 : ℝ) = v.1 * 0 - v.2 * 1 at h₂
    simpa only [mul_one, mul_zero, zero_sub, zero_eq_neg] using h₂

theorem annulusSpherePoint_isLocalDiffeomorph :
    IsLocalDiffeomorph IAnnulus (𝓡 2) ∞ annulusSpherePoint := by
  let cover : heightDomain × ℝ → heightDomain × Circle := Prod.map id Circle.exp
  have hcover : IsLocalDiffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) IAnnulus ∞ cover :=
    (Diffeomorph.refl 𝓘(ℝ) heightDomain ∞).isLocalDiffeomorph.prodMap circleExp_isLocalDiffeomorph
  have he : annulusSpherePoint ∘ cover = nativeAnglePoint ∘ heightAngleDiffeomorph := by
    funext p
    apply Subtype.ext
    exact (angleVector_eq_point p.2 p.1).symm
  intro p
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  have hp : cover (p.1, t) = p := Prod.ext rfl ht
  rw [← hp]
  apply IsLocalDiffeomorphAt.of_comp_right _ (hcover (p.1, t))
  rw [he]
  exact (heightAngleDiffeomorph.isLocalDiffeomorph (p.1, t)).comp
    (hg := nativeAnglePoint_isLocalDiffeomorph _)

/-- The reduced area form is the native round sphere area in cylinder coordinates. -/
def annulusAreaForm : SmoothTwoForm IAnnulus (heightDomain × Circle) :=
  SmoothForm.mpullback annulusSpherePoint contMDiff_annulusSpherePoint sphereAreaForm

theorem annulusAreaForm_isNondegenerate : annulusAreaForm.IsNondegenerate :=
  isSymplectic_sphereAreaForm.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
    annulusSpherePoint_isLocalDiffeomorph

/-- The native planar area together with the reduced annulus area. -/
def nativeAnnulusForm : SmoothTwoForm IChart (ℂ × (heightDomain × Circle)) :=
  stdComplexSymplecticForm.constSmooth.prod annulusAreaForm

theorem nativeAnnulusForm_isNondegenerate : nativeAnnulusForm.IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod
    annulusAreaForm_isNondegenerate

/-- The product map comparing the reduced annulus with the native product sphere model. -/
def annulusSphereChart : ℂ × (heightDomain × Circle) → ℂ × UnitSphere :=
  Prod.map id annulusSpherePoint

theorem contMDiff_annulusSphereChart : ContMDiff IChart ISpherePair ∞ annulusSphereChart :=
  contMDiff_id.prodMap contMDiff_annulusSpherePoint

theorem nativeAnnulusForm_eq_sphere_pullback :
    nativeAnnulusForm = SmoothForm.mpullback annulusSphereChart contMDiff_annulusSphereChart
      (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm) := by
  symm
  exact (SmoothTwoForm.mpullback_prodMap_prod contMDiff_id contMDiff_annulusSpherePoint
    stdComplexSymplecticForm.constSmooth sphereAreaForm).trans (by
      rw [SmoothForm.mpullback_id]
      rfl)

private def angleHeightLinear : (ℂ × ℂ) →L[ℝ] Plane :=
  ((2 : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    ((1 / 2 : ℝ) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))

private def angleHeightAffine (z : ℂ × ℂ) : Plane := (Real.pi, 0) + angleHeightLinear z

private theorem angleHeightAffine_apply (z : ℂ × ℂ) :
    angleHeightAffine z = (Real.pi + 2 * z.2.re, z.2.im / 2) := by
  apply Prod.ext
  · rfl
  · change 0 + 1 / 2 * z.2.im = z.2.im / 2
    ring

private def annulusAngleCoordinates (z : annulusChartDomain) : angleDomain :=
  ⟨angleHeightAffine z, by
    rw [angleHeightAffine_apply]
    exact (annulusHeight z).property⟩

private theorem contMDiff_annulusAngleCoordinates :
    ContMDiff IFlat 𝓘(ℝ, Plane) ∞ annulusAngleCoordinates := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain _).mp
  exact (contDiff_const.add angleHeightLinear.contDiff).contMDiff.comp contMDiff_subtype_val

private theorem annulusAngleCoordinates_mfderiv (z : annulusChartDomain)
    (v : TangentSpace IFlat z) :
    mfderiv IFlat 𝓘(ℝ, Plane) annulusAngleCoordinates z v = (2 * v.2.re, v.2.im / 2) := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply v]
  change mfderiv IFlat 𝓘(ℝ, Plane)
    (angleHeightAffine ∘ (Subtype.val : annulusChartDomain → ℂ × ℂ)) z v = _
  rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : ℂ × ℂ => (Real.pi, (0 : ℝ)) + angleHeightLinear y)
    (z : ℂ × ℂ) (show ℂ × ℂ from v) = _
  rw [(angleHeightLinear.hasFDerivAt.const_add (Real.pi, 0)).fderiv]
  apply Prod.ext
  · rfl
  · change 1 / 2 * v.2.im = v.2.im / 2
    ring

private theorem annulusSphereChart_comp :
    annulusSphereChart ∘ annulusChart =
      fun z : annulusChartDomain => ((z : ℂ × ℂ).1, nativeAnglePoint (annulusAngleCoordinates z)) := by
  funext z
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (point (annulusHeight z) (Circle.exp (Real.pi + 2 * (z : ℂ × ℂ).2.re)) : Vec3) =
      angleVector (angleHeightAffine z)
    rw [angleHeightAffine_apply]
    exact (angleVector_eq_point _ (annulusHeight z)).symm

private theorem annulusComplexFst_mfderiv (z : annulusChartDomain) (v : TangentSpace IFlat z) :
    mfderiv IFlat 𝓘(ℝ, ℂ) (fun z : annulusChartDomain => (z : ℂ × ℂ).1) z v = v.1 := by
  change mfderiv IFlat 𝓘(ℝ, ℂ) (Prod.fst ∘ Subtype.val) z v = _
  rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, fderiv_fst]
  rfl

/-- The complex inclusion of the open rectangle, in the native product model. -/
def annulusChartInclusion : annulusChartDomain → ℂ × ℂ := Subtype.val

theorem contMDiff_annulusChartInclusion : ContMDiff IFlat IComplexPair ∞ annulusChartInclusion :=
  contMDiff_annulusComplexFst.prodMk contMDiff_annulusComplexSnd

private theorem annulusChartInclusion_mfderiv (z : annulusChartDomain) (v : TangentSpace IFlat z) :
    mfderiv IFlat IComplexPair annulusChartInclusion z v = nativeComplexPairTangent z v := by
  have h₁ := contMDiff_annulusComplexFst.mdifferentiableAt (x := z) (by simp)
  have h₂ := contMDiff_annulusComplexSnd.mdifferentiableAt (x := z) (by simp)
  change mfderiv IFlat IComplexPair (fun y : annulusChartDomain =>
    ((y : ℂ × ℂ).1, (y : ℂ × ℂ).2)) z v = _
  rw [mfderiv_prodMk h₁ h₂]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · exact annulusComplexFst_mfderiv z v
  · change mfderiv IFlat 𝓘(ℝ, ℂ) (Prod.snd ∘ Subtype.val) z v = v.2
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, fderiv_snd]
    rfl

private theorem annulusSphereChart_comp_mfderiv (z : annulusChartDomain) (v : TangentSpace IFlat z) :
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℂ)) (J := 𝓡 2)
      ((annulusSphereChart ∘ annulusChart) z))
      (mfderiv IFlat ISpherePair (annulusSphereChart ∘ annulusChart) z v) =
    (v.1, mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (annulusAngleCoordinates z)
      (2 * v.2.re, v.2.im / 2)) := by
  rw [annulusSphereChart_comp]
  have h₁ := contMDiff_annulusComplexFst.mdifferentiableAt (x := z) (by simp)
  have h₂ := (contMDiff_nativeAnglePoint.comp contMDiff_annulusAngleCoordinates).mdifferentiableAt
    (x := z) (by simp)
  change (Manifold.tangentSpaceProdEquiv _)
    (mfderiv IFlat ISpherePair (fun y : annulusChartDomain =>
      ((y : ℂ × ℂ).1, (nativeAnglePoint ∘ annulusAngleCoordinates) y)) z v) = _
  rw [mfderiv_prodMk h₁ h₂, Manifold.tangentSpaceProdEquiv_apply]
  apply Prod.ext
  · exact annulusComplexFst_mfderiv z v
  · change mfderiv IFlat (𝓡 2) (nativeAnglePoint ∘ annulusAngleCoordinates) z v = _
    rw [mfderiv_comp_apply z (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_annulusAngleCoordinates.mdifferentiableAt (by simp)),
      annulusAngleCoordinates_mfderiv]

/-- Pulling the actual native product form back through the chart gives exactly
the standard product area on the two complex coordinates. -/
theorem annulusChart_area (z : annulusChartDomain) (v w : TangentSpace IFlat z) :
    (show ℝ from nativeAnnulusForm.eval₂ (annulusChart z)
      (mfderiv IFlat IChart annulusChart z v) (mfderiv IFlat IChart annulusChart z w)) =
    (show ℝ from nativeComplexPairForm.eval₂ (annulusChartInclusion z)
      (mfderiv IFlat IComplexPair annulusChartInclusion z v)
      (mfderiv IFlat IComplexPair annulusChartInclusion z w)) := by
  calc
    _ = stdComplexSymplecticForm v.1 w.1 + stdComplexSymplecticForm v.2 w.2 := by
      rw [nativeAnnulusForm_eq_sphere_pullback, SmoothForm.eval₂_mpullback]
      rw [← mfderiv_comp_apply z (contMDiff_annulusSphereChart.mdifferentiableAt (by simp))
          (contMDiff_annulusChart.mdifferentiableAt (by simp)),
        ← mfderiv_comp_apply z (contMDiff_annulusSphereChart.mdifferentiableAt (by simp))
          (contMDiff_annulusChart.mdifferentiableAt (by simp))]
      change (show ℝ from (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).eval₂
        ((annulusSphereChart ∘ annulusChart) z)
        (mfderiv IFlat ISpherePair (annulusSphereChart ∘ annulusChart) z v)
        (mfderiv IFlat ISpherePair (annulusSphereChart ∘ annulusChart) z w)) = _
      rw [SmoothTwoForm.eval₂_prod, annulusSphereChart_comp_mfderiv, annulusSphereChart_comp_mfderiv]
      have hpoint : ((annulusSphereChart ∘ annulusChart) z).2 =
          nativeAnglePoint (annulusAngleCoordinates z) :=
        congrArg Prod.snd (congrFun annulusSphereChart_comp z)
      erw [hpoint]
      change (show ℝ from stdComplexSymplecticForm.constSmooth.eval₂ _ v.1 w.1) +
        (show ℝ from sphereAreaForm.eval₂ (nativeAnglePoint (annulusAngleCoordinates z))
          (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (annulusAngleCoordinates z)
            (2 * v.2.re, v.2.im / 2))
          (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (annulusAngleCoordinates z)
            (2 * w.2.re, w.2.im / 2))) = _
      rw [SymplecticForm.constSmooth_apply]
      calc
        _ = stdComplexSymplecticForm v.1 w.1 +
            ((2 * v.2.re) * (w.2.im / 2) - (v.2.im / 2) * (2 * w.2.re)) :=
          congrArg (fun area : ℝ => stdComplexSymplecticForm v.1 w.1 + area)
            (nativeAnglePoint_area (annulusAngleCoordinates z)
              (2 * v.2.re, v.2.im / 2) (2 * w.2.re, w.2.im / 2))
        _ = _ := by
          rw [stdComplexSymplecticForm_apply v.2 w.2]
          ring
    _ = _ := by
      rw [annulusChartInclusion_mfderiv, annulusChartInclusion_mfderiv]
      exact (nativeComplexPairForm_eval (z : ℂ × ℂ) (show ℂ × ℂ from v)
        (show ℂ × ℂ from w)).symm

/-- Equality of smooth two-forms on the open rectangle. -/
theorem annulusChart_pullback :
    SmoothForm.mpullback annulusChart contMDiff_annulusChart nativeAnnulusForm =
      SmoothForm.mpullback annulusChartInclusion contMDiff_annulusChartInclusion nativeComplexPairForm := by
  apply SmoothBundleForm.ext_eval₂
  intro z v w
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
  exact annulusChart_area z v w

local notation "ISurface" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 1)

/-- The annulus chart preserves the Lagrangian embedding of an actual local
piece of the planar handle, with its native surface model. -/
theorem annulusChart_comp_isLagrangianEmbedding {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 1))) W] [IsManifold ISurface ∞ W]
    {g : W → annulusChartDomain}
    (h : nativeComplexPairNondegenerate.IsLagrangianEmbedding ISurface
      ((Subtype.val : annulusChartDomain → ℂ × ℂ) ∘ g)) :
    nativeAnnulusForm_isNondegenerate.IsLagrangianEmbedding ISurface (annulusChart ∘ g) := by
  have hc := h.isSmoothEmbedding.contMDiff
  have hg : ContMDiff ISurface IFlat ∞ g :=
    (_root_.ContMDiff.subtypeVal_comp_iff annulusChartDomain g).mp
      (hc.fst.prodMk_space hc.snd)
  have he : Topology.IsEmbedding g :=
    Topology.IsEmbedding.of_comp hg.continuous continuous_subtype_val h.isEmbedding
  have hinj (p : W) : Function.Injective (mfderiv ISurface IFlat g p) := by
    intro v w hv
    apply h.isImmersion.mfderiv_injective (by simp) p
    change mfderiv ISurface IComplexPair (annulusChartInclusion ∘ g) p v =
      mfderiv ISurface IComplexPair (annulusChartInclusion ∘ g) p w
    simp only [mfderiv_comp_apply p
      (contMDiff_annulusChartInclusion.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)), hv]
  have hEmbedding : Manifold.IsSmoothEmbedding ISurface IChart ∞ (annulusChart ∘ g) := by
    refine ⟨(contMDiff_annulusChart.comp hg).isImmersion_of_injective_mfderiv (by simp) ?_,
      annulusChart_isOpenEmbedding.isEmbedding.comp he⟩
    intro p
    rw [mfderiv_comp p (contMDiff_annulusChart.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))]
    exact ((annulusChart_isLocalDiffeomorph (g p)).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp (hinj p)
  have hIsotropic : nativeAnnulusForm_isNondegenerate.IsIsotropicMap ISurface
      (annulusChart ∘ g) := by
    apply (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      (contMDiff_annulusChart.comp hg)).mpr
    rw [← SmoothForm.mpullback_mpullback g annulusChart hg contMDiff_annulusChart,
      annulusChart_pullback, SmoothForm.mpullback_mpullback g annulusChartInclusion hg
        contMDiff_annulusChartInclusion]
    exact (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hc).mp
      h.isLagrangianMap.isIsotropicMap
  exact hIsotropic.isLagrangianEmbedding_of_finrank hEmbedding
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])

end JainFirst.Pairwise.GraphTrace
