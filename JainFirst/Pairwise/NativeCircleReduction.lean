module

public import JainFirst.Pairwise.NativeCircleBundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.EdgeCircleLift

open SphereCylinder GraphTrace

/-- The reduced point in the native sphere, forgetting the bundle fibre. -/
def nativeReducedPoint (p : (heightDomain × Circle) × Circle) : UnitSphere :=
  point p.1.1 p.1.2

theorem contMDiff_nativeReducedPoint :
    ContMDiff ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 2) ∞ nativeReducedPoint :=
  contMDiff_circlePoint.comp contMDiff_fst

/-- Projection to the actual angular-height domain. -/
def nativeBaseCoordinates (p : angularDomain) : angleDomain :=
  ⟨(p : AngularSpace).1, p.property⟩

theorem contMDiff_nativeBaseCoordinates :
    ContMDiff 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) ∞ nativeBaseCoordinates := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain nativeBaseCoordinates).mp
  exact contDiff_fst.contMDiff.comp contMDiff_subtype_val

theorem nativeBaseCoordinates_mfderiv (p : angularDomain)
    (v : TangentSpace 𝓘(ℝ, AngularSpace) p) :
    mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) nativeBaseCoordinates p v =
      (show AngularSpace from v).1 := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply v]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane)
    (Prod.fst ∘ (Subtype.val : angularDomain → AngularSpace)) p v = _
  rw [Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) Prod.fst
    (p : AngularSpace) (show AngularSpace from v) = _
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

/-- The native reduced sphere point on the real angular cover. -/
def nativeAngularReducedPoint : angularDomain → UnitSphere :=
  nativeAnglePoint ∘ nativeBaseCoordinates

theorem contMDiff_nativeAngularReducedPoint :
    ContMDiff 𝓘(ℝ, AngularSpace) (𝓡 2) ∞ nativeAngularReducedPoint :=
  contMDiff_nativeAnglePoint.comp contMDiff_nativeBaseCoordinates

theorem nativeAngularReducedPoint_area (p : angularDomain)
    (v w : TangentSpace 𝓘(ℝ, AngularSpace) p) :
    (show ℝ from sphereAreaForm.eval₂ (nativeAngularReducedPoint p)
      (mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2) nativeAngularReducedPoint p v)
      (mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2) nativeAngularReducedPoint p w)) =
      v.1.1 * w.1.2 - v.1.2 * w.1.1 := by
  change (show ℝ from sphereAreaForm.eval₂ (nativeAnglePoint (nativeBaseCoordinates p))
    (mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2) (nativeAnglePoint ∘ nativeBaseCoordinates) p v)
    (mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2) (nativeAnglePoint ∘ nativeBaseCoordinates) p w)) = _
  rw [mfderiv_comp_apply p (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_nativeBaseCoordinates.mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_nativeBaseCoordinates.mdifferentiableAt (by simp)),
    nativeBaseCoordinates_mfderiv, nativeBaseCoordinates_mfderiv]
  exact nativeAnglePoint_area (nativeBaseCoordinates p) _ _

/-- The native reduced map agrees exactly with its angular description. -/
theorem nativeReducedPoint_comp_cover :
    nativeReducedPoint ∘ circleBundleCover =
      nativeAngularReducedPoint ∘ circleBundleRealDiffeomorph := by
  funext p
  apply Subtype.ext
  exact (angleVector_eq_point p.1.2 p.1.1).symm

/-- Reduction of the actual product-sphere form on the real angular cover. -/
theorem nativeCircleBundle_comp_cover_area_reduction (p : (heightDomain × ℝ) × ℝ)
    (v w : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :
    (show ℝ from (sphereAreaForm.prod sphereAreaForm).eval₂
      ((nativeCircleBundle ∘ circleBundleCover) p)
      (mfderiv ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 2))
        (nativeCircleBundle ∘ circleBundleCover) p v)
      (mfderiv ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 2))
        (nativeCircleBundle ∘ circleBundleCover) p w)) =
    (show ℝ from sphereAreaForm.eval₂ ((nativeReducedPoint ∘ circleBundleCover) p)
      (mfderiv ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) (𝓡 2)
        (nativeReducedPoint ∘ circleBundleCover) p v)
      (mfderiv ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) (𝓡 2)
        (nativeReducedPoint ∘ circleBundleCover) p w)) := by
  rw [nativeCircleBundle_comp_cover, nativeReducedPoint_comp_cover]
  rw [mfderiv_comp_apply p (contMDiff_nativeAngularLift.mdifferentiableAt (by simp))
      (circleBundleRealDiffeomorph.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeAngularLift.mdifferentiableAt (by simp))
      (circleBundleRealDiffeomorph.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeAngularReducedPoint.mdifferentiableAt (by simp))
      (circleBundleRealDiffeomorph.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeAngularReducedPoint.mdifferentiableAt (by simp))
      (circleBundleRealDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  exact (nativeAngularLift_mfderiv_area (circleBundleRealDiffeomorph p) _ _).trans
    (nativeAngularReducedPoint_area (circleBundleRealDiffeomorph p) _ _).symm

/-- On the full native circle bundle, the product-sphere form is precisely the
native sphere area of the reduced height/longitude point. The fibre contributes
no term, and no choice of angular branch occurs in this identity. -/
theorem nativeCircleBundle_area_reduction (p : (heightDomain × Circle) × Circle)
    (v w : TangentSpace ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) p) :
    (show ℝ from (sphereAreaForm.prod sphereAreaForm).eval₂ (nativeCircleBundle p)
      (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) nativeCircleBundle p v)
      (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) nativeCircleBundle p w)) =
    (show ℝ from sphereAreaForm.eval₂ (nativeReducedPoint p)
      (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 2) nativeReducedPoint p v)
      (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 2) nativeReducedPoint p w)) := by
  obtain ⟨a, rfl⟩ := circleBundleCover_surjective p
  let d := (circleBundleCover_isLocalDiffeomorph a).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨v', rfl⟩ := d.surjective v
  obtain ⟨w', rfl⟩ := d.surjective w
  have h := nativeCircleBundle_comp_cover_area_reduction a v' w'
  rw [mfderiv_comp_apply a (contMDiff_nativeCircleBundle.mdifferentiableAt (by simp))
      (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a),
    mfderiv_comp_apply a (contMDiff_nativeCircleBundle.mdifferentiableAt (by simp))
      (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a),
    mfderiv_comp_apply a (contMDiff_nativeReducedPoint.mdifferentiableAt (by simp))
      (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a),
    mfderiv_comp_apply a (contMDiff_nativeReducedPoint.mdifferentiableAt (by simp))
      (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a)] at h
  exact h

/-- The full nonpolar lift, including the independent planar coordinate. -/
def nativeWholeLift : ℂ × ((heightDomain × Circle) × Circle) → ℂ × (UnitSphere × UnitSphere) :=
  Prod.map id nativeCircleBundle

theorem nativeWholeLift_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ nativeWholeLift :=
  Manifold.IsSmoothEmbedding.id.prodMap nativeCircleBundle_isSmoothEmbedding

/-- The same planar coordinate together with the reduced native sphere point. -/
def nativeWholeReducedPoint : ℂ × ((heightDomain × Circle) × Circle) → ℂ × UnitSphere :=
  Prod.map id nativeReducedPoint

theorem contMDiff_nativeWholeReducedPoint :
    ContMDiff (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
      (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ nativeWholeReducedPoint :=
  contMDiff_id.prodMap contMDiff_nativeReducedPoint

/-- The planar coordinate does not change the reduction identity. -/
theorem nativeWholeLift_area (p : ℂ × ((heightDomain × Circle) × Circle))
    (v w : TangentSpace (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1))) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂ (nativeWholeLift p)
      (mfderiv (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
        (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) nativeWholeLift p v)
      (mfderiv (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
        (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) nativeWholeLift p w)) =
    (show ℝ from (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).eval₂
      (nativeWholeReducedPoint p)
      (mfderiv (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
        (𝓘(ℝ, ℂ).prod (𝓡 2)) nativeWholeReducedPoint p v)
      (mfderiv (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)))
        (𝓘(ℝ, ℂ).prod (𝓡 2)) nativeWholeReducedPoint p w)) := by
  change (show ℝ from nativeLiftedCollarForm.eval₂ (p.1, nativeCircleBundle p.2)
    (mfderiv _ _ (Prod.map id nativeCircleBundle) p v)
    (mfderiv _ _ (Prod.map id nativeCircleBundle) p w)) =
    (show ℝ from (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).eval₂
      (p.1, nativeReducedPoint p.2)
      (mfderiv _ _ (Prod.map id nativeReducedPoint) p v)
      (mfderiv _ _ (Prod.map id nativeReducedPoint) p w))
  rw [mfderiv_prodMap (mdifferentiable_id p.1)
      (contMDiff_nativeCircleBundle.mdifferentiableAt (by simp)),
    mfderiv_prodMap (mdifferentiable_id p.1)
      (contMDiff_nativeReducedPoint.mdifferentiableAt (by simp))]
  unfold nativeLiftedCollarForm
  erw [SmoothTwoForm.eval₂_prod stdComplexSymplecticForm.constSmooth
      (sphereAreaForm.prod sphereAreaForm),
    SmoothTwoForm.eval₂_prod stdComplexSymplecticForm.constSmooth sphereAreaForm]
  erw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  simp only [mfderiv_id]
  change (show ℝ from stdComplexSymplecticForm.constSmooth.eval₂ p.1 v.1 w.1) +
      (show ℝ from (sphereAreaForm.prod sphereAreaForm).eval₂ (nativeCircleBundle p.2)
        (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) nativeCircleBundle p.2 v.2)
        (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) nativeCircleBundle p.2 w.2)) =
    (show ℝ from stdComplexSymplecticForm.constSmooth.eval₂ p.1 v.1 w.1) +
      (show ℝ from sphereAreaForm.eval₂ (nativeReducedPoint p.2)
        (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 2) nativeReducedPoint p.2 v.2)
        (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 2) nativeReducedPoint p.2 w.2))
  exact congrArg (fun a : ℝ =>
    (show ℝ from stdComplexSymplecticForm.constSmooth.eval₂ p.1 v.1 w.1) + a)
      (nativeCircleBundle_area_reduction p.2 v.2 w.2)

/-- The nondegenerate area form on the planar factor and reduced sphere. -/
theorem nativeReducedNondegenerate :
    (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod
    isSymplectic_sphereAreaForm.isNondegenerate

section Surface

variable {W : Type*} [TopologicalSpace W] [ChartedSpace Plane W]

/-- The actual map lifting a reduced surface and its genuine circle fibre. -/
def nativeSurfaceLift (f : W → ℂ × (heightDomain × Circle))
    (p : W × Circle) : ℂ × (UnitSphere × UnitSphere) :=
  ((f p.1).1, nativeCircleBundle ((f p.1).2, p.2))

/-- Lifting an embedded reduced surface preserves embeddedness globally on the
nonpolar region, without choosing longitude branches. -/
theorem nativeSurfaceLift_isSmoothEmbedding [IsManifold 𝓘(ℝ, Plane) ∞ W] {f : W → ℂ × (heightDomain × Circle)}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, Plane)
      (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod (𝓡 1))) ∞ f) :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, Plane).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ (nativeSurfaceLift f) := by
  have ha := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓡 1)) (𝓡 1)
    ℂ (heightDomain × Circle) Circle ∞).isSmoothEmbedding_comp (by simp)
      (hf.prodMap Manifold.IsSmoothEmbedding.id)
  have he : nativeSurfaceLift f = nativeWholeLift ∘
      (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓡 1)) (𝓡 1)
        ℂ (heightDomain × Circle) Circle ∞) ∘ Prod.map f id := by
    funext p
    simp only [Function.comp_apply, Diffeomorph.prodAssocOfModels_apply]
    rfl
  rw [he]
  have hc := nativeWholeLift_isSmoothEmbedding.contMDiff.comp ha.contMDiff
  refine ⟨hc.isImmersion_of_injective_mfderiv (by simp) ?_,
    nativeWholeLift_isSmoothEmbedding.isEmbedding.comp ha.isEmbedding⟩
  intro p
  rw [mfderiv_comp p (nativeWholeLift_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (ha.contMDiff.mdifferentiableAt (by simp))]
  exact (nativeWholeLift_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _).comp
    (ha.isImmersion.mfderiv_injective (by simp) p)

/-- A reduced surface read in the native punctured sphere coordinates. -/
def nativeReducedSurface (f : W → ℂ × (heightDomain × Circle)) (p : W) : ℂ × UnitSphere :=
  ((f p).1, point (f p).2.1 (f p).2.2)

theorem contMDiff_nativeReducedSurface {f : W → ℂ × (heightDomain × Circle)}
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod (𝓡 1))) ∞ f) :
    ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (nativeReducedSurface f) :=
  hf.fst.prodMk (contMDiff_circlePoint.comp hf.snd)

/-- The actual coordinates of the lifted surface in the full bundle. -/
def nativeSurfaceCoordinates (f : W → ℂ × (heightDomain × Circle))
    (p : W × Circle) : ℂ × ((heightDomain × Circle) × Circle) :=
  ((f p.1).1, ((f p.1).2, p.2))

theorem contMDiff_nativeSurfaceCoordinates {f : W → ℂ × (heightDomain × Circle)}
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod (𝓡 1))) ∞ f) :
    ContMDiff (𝓘(ℝ, Plane).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1))) ∞ (nativeSurfaceCoordinates f) :=
  (hf.comp contMDiff_fst).fst.prodMk
    ((hf.comp contMDiff_fst).snd.prodMk contMDiff_snd)

/-- The lifted surface has exactly the area pairing of the reduced surface,
with the circle direction absent. This is a derivative identity for the actual maps. -/
theorem nativeSurfaceLift_area {f : W → ℂ × (heightDomain × Circle)}
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod (𝓡 1))) ∞ f)
    (p : W × Circle) (v w : TangentSpace (𝓘(ℝ, Plane).prod (𝓡 1)) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂ (nativeSurfaceLift f p)
      (mfderiv (𝓘(ℝ, Plane).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeSurfaceLift f) p v)
      (mfderiv (𝓘(ℝ, Plane).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
        (nativeSurfaceLift f) p w)) =
    (show ℝ from (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).eval₂
      (nativeReducedSurface f p.1)
      (mfderiv (𝓘(ℝ, Plane).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 2))
        (nativeReducedSurface f ∘ Prod.fst) p v)
      (mfderiv (𝓘(ℝ, Plane).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 2))
        (nativeReducedSurface f ∘ Prod.fst) p w)) := by
  change (show ℝ from nativeLiftedCollarForm.eval₂
    ((nativeWholeLift ∘ nativeSurfaceCoordinates f) p)
    (mfderiv _ _ (nativeWholeLift ∘ nativeSurfaceCoordinates f) p v)
    (mfderiv _ _ (nativeWholeLift ∘ nativeSurfaceCoordinates f) p w)) =
    (show ℝ from (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm).eval₂
      ((nativeWholeReducedPoint ∘ nativeSurfaceCoordinates f) p)
      (mfderiv _ _ (nativeWholeReducedPoint ∘ nativeSurfaceCoordinates f) p v)
      (mfderiv _ _ (nativeWholeReducedPoint ∘ nativeSurfaceCoordinates f) p w))
  rw [mfderiv_comp_apply p (nativeWholeLift_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_nativeSurfaceCoordinates hf).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (nativeWholeLift_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_nativeSurfaceCoordinates hf).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeWholeReducedPoint.mdifferentiableAt (by simp))
      ((contMDiff_nativeSurfaceCoordinates hf).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p (contMDiff_nativeWholeReducedPoint.mdifferentiableAt (by simp))
      ((contMDiff_nativeSurfaceCoordinates hf).mdifferentiableAt (by simp))]
  exact nativeWholeLift_area (nativeSurfaceCoordinates f p) _ _

/-- Every embedded isotropic reduced surface lifts to an embedded Lagrangian
three-manifold on the whole nonpolar region. The half-dimension condition is
proved here; the only geometric input is the displayed reduced surface. -/
theorem nativeSurfaceLift_isLagrangianEmbedding [IsManifold 𝓘(ℝ, Plane) ∞ W] {f : W → ℂ × (heightDomain × Circle)}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, Plane)
      (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod (𝓡 1))) ∞ f)
    (hi : nativeReducedNondegenerate.IsIsotropicMap 𝓘(ℝ, Plane) (nativeReducedSurface f)) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ, Plane).prod (𝓡 1)) (nativeSurfaceLift f) := by
  have hiso : nativeLiftedCollarNondegenerate.IsIsotropicMap
      (𝓘(ℝ, Plane).prod (𝓡 1)) (nativeSurfaceLift f) := by
    apply SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
    intro p v w
    apply (nativeSurfaceLift_area hf.contMDiff p v w).trans
    rw [mfderiv_comp_apply p ((contMDiff_nativeReducedSurface hf.contMDiff).mdifferentiableAt (by simp))
        (mdifferentiable_fst p),
      mfderiv_comp_apply p ((contMDiff_nativeReducedSurface hf.contMDiff).mdifferentiableAt (by simp))
        (mdifferentiable_fst p)]
    exact (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp hi) p.1 _ _
  exact hiso.isLagrangianEmbedding_of_finrank (nativeSurfaceLift_isSmoothEmbedding hf)
    (by simp [Plane, Module.finrank_prod, Complex.finrank_real_complex])

end Surface

end JainFirst.Pairwise.EdgeCircleLift
