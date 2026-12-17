module

public import JainFirst.Pairwise.NativeCircleLift

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.EdgeCircleLift

open SphereCylinder

/-- The actual global circle bundle lift, with its native circular source. -/
def nativeCircleBundle (p : (heightDomain × Circle) × Circle) : UnitSphere × UnitSphere :=
  (lift p.1 p.2).val

theorem nativeCircleBundle_isEmbedding : Topology.IsEmbedding nativeCircleBundle :=
  Topology.IsEmbedding.subtypeVal.comp bundleHomeomorph.isEmbedding

/-- Reordering height and angle gives the actual real angular-domain diffeomorphism. -/
def circleBundleRealDiffeomorph : ((heightDomain × ℝ) × ℝ) ≃ₘ⟮(𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ),
    𝓘(ℝ, AngularSpace)⟯ angularDomain where
  toEquiv :=
    { toFun := fun p => ⟨((p.1.2, p.1.1), p.2), p.1.1.property⟩
      invFun := fun p => ((⟨(p : AngularSpace).1.2, p.property⟩, (p : AngularSpace).1.1),
        (p : AngularSpace).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  contMDiff_toFun := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff angularDomain _).mp
    have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : heightDomain → ℝ) :=
      contMDiff_subtype_val
    exact (contMDiff_fst.snd.prodMk_space (hv.comp contMDiff_fst.fst)).prodMk_space contMDiff_snd
  contMDiff_invFun := by
    have hz : ContMDiff 𝓘(ℝ, AngularSpace) 𝓘(ℝ, AngularSpace) ∞
        (Subtype.val : angularDomain → AngularSpace) := contMDiff_subtype_val
    have hh : ContMDiff 𝓘(ℝ, AngularSpace) 𝓘(ℝ) ∞
        (fun p : angularDomain => (⟨(p : AngularSpace).1.2, p.property⟩ : heightDomain)) := by
      apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
      exact (contDiff_snd.comp contDiff_fst).contMDiff.comp hz
    exact (hh.prodMk ((contDiff_fst.comp contDiff_fst).contMDiff.comp hz)).prodMk
      (contDiff_snd.contMDiff.comp hz)

/-- The simultaneous standard angle coverings of the two circular coordinates. -/
def circleBundleCover : ((heightDomain × ℝ) × ℝ) → (heightDomain × Circle) × Circle :=
  Prod.map (Prod.map id Circle.exp) Circle.exp

theorem circleBundleCover_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ∞ circleBundleCover :=
  ((Diffeomorph.refl 𝓘(ℝ) heightDomain ∞).isLocalDiffeomorph.prodMap
    circleExp_isLocalDiffeomorph).prodMap circleExp_isLocalDiffeomorph

theorem circleBundleCover_surjective : Function.Surjective circleBundleCover :=
  (Function.surjective_id.prodMap Circle.exp_surjective).prodMap Circle.exp_surjective

/-- The already computed native angular lift is the exact covered global map. -/
theorem nativeCircleBundle_comp_cover :
    nativeCircleBundle ∘ circleBundleCover = nativeAngularLift ∘ circleBundleRealDiffeomorph := by
  funext p
  exact (nativeAngularLift_eq_circleLift (circleBundleRealDiffeomorph p)).symm

theorem contMDiff_nativeCircleBundle :
    ContMDiff ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ nativeCircleBundle := by
  apply (circleBundleCover_isLocalDiffeomorph.contMDiff_comp_iff
    circleBundleCover_surjective le_rfl).mp
  rw [nativeCircleBundle_comp_cover]
  exact contMDiff_nativeAngularLift.comp circleBundleRealDiffeomorph.contMDiff

theorem nativeCircleBundle_comp_cover_mfderiv_injective (p : (heightDomain × ℝ) × ℝ) :
    Function.Injective (mfderiv ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 2))
      (nativeCircleBundle ∘ circleBundleCover) p) := by
  rw [nativeCircleBundle_comp_cover, mfderiv_comp p
    (contMDiff_nativeAngularLift.mdifferentiableAt (by simp))
    (circleBundleRealDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  exact (nativeAngularLift_mfderiv_injective _).comp
    ((circleBundleRealDiffeomorph.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (by simp)).injective

/-- Native immersion holds on the entire nonpolar level, without a reduced
longitude chart restriction and with both circular coordinates genuinely circular. -/
theorem nativeCircleBundle_mfderiv_injective (p : (heightDomain × Circle) × Circle) :
    Function.Injective (mfderiv ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2))
      nativeCircleBundle p) := by
  obtain ⟨a, rfl⟩ := circleBundleCover_surjective p
  let d := (circleBundleCover_isLocalDiffeomorph a).mfderivToContinuousLinearEquiv (by simp)
  intro u w he
  obtain ⟨u', rfl⟩ := d.surjective u
  obtain ⟨w', rfl⟩ := d.surjective w
  apply congrArg d
  apply nativeCircleBundle_comp_cover_mfderiv_injective a
  rw [mfderiv_comp_apply a (contMDiff_nativeCircleBundle.mdifferentiableAt (by simp))
    (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a),
    mfderiv_comp_apply a (contMDiff_nativeCircleBundle.mdifferentiableAt (by simp))
    (circleBundleCover_isLocalDiffeomorph.mdifferentiable (by simp) a)]
  exact he

/-- The displayed global trivialization is an actual native smooth embedding
into the two native spheres; its image is the previously identified nonpolar zero level. -/
theorem nativeCircleBundle_isSmoothEmbedding :
    _root_.Manifold.IsSmoothEmbedding ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1))
      ((𝓡 2).prod (𝓡 2)) ∞ nativeCircleBundle :=
  ⟨contMDiff_nativeCircleBundle.isImmersion_of_injective_mfderiv
    (by simp) nativeCircleBundle_mfderiv_injective, nativeCircleBundle_isEmbedding⟩

/-- The native smooth embedding has exactly the actual nonpolar zero level
as its image in the ambient product of spheres. -/
theorem nativeCircleBundle_range : Set.range nativeCircleBundle = zeroLevelSet := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (lift q.1 q.2).property
  · intro hp
    obtain ⟨q, hq⟩ := lift_surjective (⟨p, hp⟩ : ZeroLevel)
    exact ⟨q, congrArg Subtype.val hq⟩

end JainFirst.Pairwise.EdgeCircleLift
