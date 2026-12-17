module

public import JainFirst.Pairwise.TrineHeightOrientation
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
import all JainFirst.TrineLagrangian
import all JainFirst.Pairwise.TrineLabelManifolds
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Physical rotation frames on the trine boundary

The diagonal rotations give a global frame of the trine tangent bundle.
Independent equatorial rotations give the upper boundary frame. In the ambient
Euclidean space their coefficients are polynomial in the sphere coordinates.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Module Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "R³" => (Fin 3 → ℝ)
local notation "Ambient" => (Vec3 × (Vec3 × Vec3))
local instance trineBoundaryRotationFramesVec3Finrank :
    Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The diagonal infinitesimal rotations in the physical tangent space. -/
def trineRotationFrame (p : TrineProduct) : R³ →L[ℝ] TangentSpace I₃ p :=
  ((trineRotationAction.eval p).comp (soThreeEquiv ℝ).toLinearMap).toContinuousLinearMap

@[simp] theorem trineRotationFrame_apply (p : TrineProduct) (a : R³) :
    trineRotationFrame p a = trineRotationAction (soThreeEquiv ℝ a) p := by
  exact trineRotationAction.eval_apply p (soThreeEquiv ℝ a)

/-- The rotation frame has no kernel at any point of the actual trine. -/
theorem trineRotationFrame_injective (p : TrineProduct) (hp : p ∈ globalTrine) :
    Injective (trineRotationFrame p) :=
  ((trineRotationAction.isotropy_eq_bot_iff p).mp
    (trineRotation_isotropy_eq_bot p ((trineMomentCoordinates_eq_zero_iff p).mp hp))).comp
      (soThreeEquiv ℝ).injective

/-- A sphere rotation expressed in the fixed ambient three-space. -/
def sphereRawRotation (p : UnitSphere) : R³ →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (crossProduct.flip (ofLp (p : Vec3))).toContinuousLinearMap

@[simp] theorem sphereRawRotation_apply (p : UnitSphere) (a : R³) :
    sphereRawRotation p a = toLp 2 (a ⨯₃ ofLp (p : Vec3)) := rfl

/-- The polynomial ambient frame of the diagonal rotation action. -/
def trineRawRotationFrame (p : TrineProduct) : R³ →L[ℝ] Ambient :=
  (sphereRawRotation p.1).prod
    ((sphereRawRotation p.2.1).prod (sphereRawRotation p.2.2))

/-- Raw sphere rotations are the actual inclusion differential of the native
rotation field. -/
theorem sphereRawRotation_eq_mvfderiv (p : UnitSphere) (a : R³) :
    sphereRawRotation p a = mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) p
      (sphereRotationAction (soThreeEquiv ℝ a) p) := by
  rw [mvfderiv_sphereRotationAction_apply, coe_soThreeEquiv, crossProductMatrix_mulVec]
  rfl

/-- The inclusion differential in product coordinates. -/
theorem globalEuclideanEmbedding_derivative (p : TrineProduct) (v : TangentSpace I₃ p) :
    mvfderiv I₃ globalEuclideanEmbedding p v =
      (mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) p.1 v.1,
       (mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) p.2.1 v.2.1,
        mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) p.2.2 v.2.2)) := by
  have h := contMDiff_globalEuclideanEmbedding.mdifferentiable (by simp)
  apply Prod.ext
  · have h₁ := (ContinuousLinearMap.fst ℝ Vec3 (Vec3 × Vec3)).mvfderiv_comp_apply (h p) v
    exact h₁.symm.trans (mvfderiv_comp_fst_apply (fun x : UnitSphere ↦ (x : Vec3)) p v)
  · apply Prod.ext
    · have h₂ := ((ContinuousLinearMap.fst ℝ Vec3 Vec3).comp
        (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × Vec3))).mvfderiv_comp_apply (h p) v
      change mvfderiv I₃ ((fun q : UnitSphere × UnitSphere ↦ (q.1 : Vec3)) ∘ Prod.snd) p v = _ at h₂
      exact h₂.symm.trans ((mvfderiv_comp_snd_apply
        (fun q : UnitSphere × UnitSphere ↦ (q.1 : Vec3)) p v).trans
          (mvfderiv_comp_fst_apply (fun x : UnitSphere ↦ (x : Vec3)) p.2 v.2))
    · have h₂ := ((ContinuousLinearMap.snd ℝ Vec3 Vec3).comp
        (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × Vec3))).mvfderiv_comp_apply (h p) v
      change mvfderiv I₃ ((fun q : UnitSphere × UnitSphere ↦ (q.2 : Vec3)) ∘ Prod.snd) p v = _ at h₂
      exact h₂.symm.trans ((mvfderiv_comp_snd_apply
        (fun q : UnitSphere × UnitSphere ↦ (q.2 : Vec3)) p v).trans
          (mvfderiv_comp_snd_apply (fun x : UnitSphere ↦ (x : Vec3)) p.2 v.2))

/-- The polynomial frame is the image of the genuine tangent frame. -/
theorem trineRawRotationFrame_eq (p : TrineProduct) :
    trineRawRotationFrame p =
      (mvfderiv I₃ globalEuclideanEmbedding p).comp (trineRotationFrame p) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [ContinuousLinearMap.comp_apply, globalEuclideanEmbedding_derivative, trineRotationFrame_apply]
  simp only [trineRawRotationFrame, ContinuousLinearMap.prod_apply, trineRotationAction,
    InfinitesimalAction.prod_apply, Manifold.prodVectorField_fst, Manifold.prodVectorField_snd]
  exact Prod.ext (sphereRawRotation_eq_mvfderiv p.1 a)
    (Prod.ext (sphereRawRotation_eq_mvfderiv p.2.1 a)
      (sphereRawRotation_eq_mvfderiv p.2.2 a))

/-- The ambient inclusion has injective differential everywhere. -/
theorem globalEuclideanEmbedding_derivative_injective (p : TrineProduct) :
    Injective (mvfderiv I₃ globalEuclideanEmbedding p) := by
  intro x y h
  rw [globalEuclideanEmbedding_derivative, globalEuclideanEmbedding_derivative] at h
  exact Prod.ext (injective_mvfderiv_subtypeVal_sphere p.1 (congrArg Prod.fst h))
    (Prod.ext (injective_mvfderiv_subtypeVal_sphere p.2.1 (congrArg (fun z : Ambient ↦ z.2.1) h))
      (injective_mvfderiv_subtypeVal_sphere p.2.2 (congrArg (fun z : Ambient ↦ z.2.2) h)))

/-- The raw global frame remains injective, including along compactified ends. -/
theorem trineRawRotationFrame_injective (p : TrineProduct) (hp : p ∈ globalTrine) :
    Injective (trineRawRotationFrame p) := by
  rw [trineRawRotationFrame_eq]
  exact (globalEuclideanEmbedding_derivative_injective p).comp (trineRotationFrame_injective p hp)

/-- Continuity uses only the explicit cross-product coefficients. -/
theorem continuous_sphereRawRotation : Continuous sphereRawRotation := by
  apply continuous_clm_apply.2
  intro a
  change Continuous (fun p : UnitSphere ↦ toLp 2 ((crossProduct a) (ofLp (p : Vec3))))
  exact (PiLp.continuous_toLp 2 _).comp
    ((crossProduct a).toContinuousLinearMap.continuous.comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))

/-- The whole trine tangent frame is continuous in the fixed Euclidean ambient space. -/
theorem continuous_trineRawRotationFrame : Continuous trineRawRotationFrame := by
  apply continuous_clm_apply.2
  intro a
  exact ((continuous_sphereRawRotation.comp continuous_fst).clm_apply continuous_const).prodMk
    (((continuous_sphereRawRotation.comp continuous_snd.fst).clm_apply continuous_const).prodMk
      ((continuous_sphereRawRotation.comp continuous_snd.snd).clm_apply continuous_const))

/-- The moment differential read in the fixed rotation basis. -/
theorem trineMomentCoordinates_derivative_apply (p : TrineProduct) (v : TangentSpace I₃ p)
    (i : Fin 3) :
    mvfderiv I₃ trineMomentCoordinates p v i =
      isMomentMap_trineMoment.differential p v (trineRotationBasis i) := by
  have h := congrArg (fun L ↦ L v)
    (mvfderiv_apply (contMDiff_trineMomentCoordinates.mdifferentiableAt (by simp)) i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h
  rw [isMomentMap_trineMoment.differential_apply]
  exact h.symm

private theorem trineMomentCoordinates_derivative_kernel (p : TrineProduct) :
    (mfderiv I₃ Iₜ trineMomentCoordinates p).ker =
      (isMomentMap_trineMoment.differential p).ker := by
  ext v
  change (mfderiv I₃ Iₜ trineMomentCoordinates p) v = 0 ↔
    isMomentMap_trineMoment.differential p v = 0
  rw [← mvfderiv_apply_eq_mfderiv_apply]
  constructor
  · intro h
    apply trineRotationBasis.ext
    intro i
    rw [← trineMomentCoordinates_derivative_apply, h]
    rfl
  · intro h
    funext i
    rw [trineMomentCoordinates_derivative_apply, h]
    rfl

/-- The diagonal rotations span the exact tangent space of the native
regular-level embedding. -/
theorem trineRotationFrame_range (p : TrineLevel) :
    (trineRotationFrame p.val).range =
      (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p).range := by
  have hp := (trineMomentCoordinates_eq_zero_iff p.val).mp p.property
  have hdim : 2 * finrank ℝ (trineRotationAction.orbitTangent p.val) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
    rw [trineRotationAction.finrank_orbitTangent_of_isotropy_eq_bot p.val
      (trineRotation_isotropy_eq_bot p.val hp)]
    simp [finrank_so_three, Module.finrank_prod]
  have hfixed : lieAnnihilator ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) (trineMoment p.val) = ⊤ := by
    rw [hp]
    exact (lieAnnihilator_eq_top_iff ℝ _).mpr (by simp)
  have hker := isMomentMap_trineMoment.ker_differential_eq_orbitTangent
    (isSymplectic_trineProductForm.isNondegenerate.nondegenerate_bilinFormAt p.val)
    (momentCocycle_trineMoment p.val) hfixed hdim
  have hrange : (trineRotationFrame p.val).range = trineRotationAction.orbitTangent p.val := by
    change ((trineRotationAction.eval p.val).comp (soThreeEquiv ℝ).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (soThreeEquiv ℝ).surjective)]
    exact (trineRotationAction.orbitTangent_eq_range p.val).symm
  rw [hrange, ← hker, ← trineMomentCoordinates_derivative_kernel]
  exact (range_mfderiv_coe_regularLevel
    (fun _ _ ↦ contMDiff_trineMomentCoordinates.contMDiffAt.of_le (by simp))
    isRegularValue_trineMomentCoordinates (by simp [Module.finrank_prod]) p).symm

/-- The global polynomial frame spans the actual Euclidean image of the
embedded trine tangent space. -/
theorem trineRawRotationFrame_range (p : TrineLevel) :
    (trineRawRotationFrame p.val).range =
      (mvfderiv Iₜ (globalEuclideanEmbedding ∘ (Subtype.val : TrineLevel → TrineProduct)) p).range := by
  rw [trineRawRotationFrame_eq, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    trineRotationFrame_range, mvfderiv_comp p
      (contMDiff_globalEuclideanEmbedding.mdifferentiableAt (by simp))
      (isLagrangianEmbedding_trineLevel.isImmersion.contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]

/-- The oriented vertical rotation axis. -/
def equatorialAxis : ℝ →L[ℝ] R³ :=
  ({ toFun := fun a ↦ ![0, 0, a]
     map_add' := by intro a b; ext i; fin_cases i <;> simp
     map_smul' := by intro a b; ext i; fin_cases i <;> simp } : ℝ →ₗ[ℝ] R³).toContinuousLinearMap

/-- The standard positive equatorial tangent, scaled by a real coordinate. -/
def equatorRawRotation (p : UnitSphere) : ℝ →L[ℝ] Vec3 :=
  (sphereRawRotation p).comp equatorialAxis

@[simp] theorem equatorRawRotation_apply (p : UnitSphere) (a : ℝ) :
    equatorRawRotation p a = toLp 2 ![-a * (p : Vec3) 1, a * (p : Vec3) 0, 0] := by
  change toLp 2 (![0, 0, a] ⨯₃ ofLp (p : Vec3)) = _
  congr 1
  simp [cross_apply]

/-- The ordered independent rotations of the three circle factors. -/
def torusRawRotationFrame (p : TrineProduct) : R³ →L[ℝ] Ambient :=
  ((equatorRawRotation p.1).comp (ContinuousLinearMap.proj 0)).prod
    (((equatorRawRotation p.2.1).comp (ContinuousLinearMap.proj 1)).prod
      ((equatorRawRotation p.2.2).comp (ContinuousLinearMap.proj 2)))

@[simp] theorem torusRawRotationFrame_apply (p : TrineProduct) (a : R³) :
    torusRawRotationFrame p a =
      (equatorRawRotation p.1 (a 0), equatorRawRotation p.2.1 (a 1),
        equatorRawRotation p.2.2 (a 2)) := rfl

/-- The polynomial upper frame is the image of the physical circle rotations. -/
theorem torusRawRotationFrame_eq (p : TrineProduct) (a : R³) :
    torusRawRotationFrame p a =
      mvfderiv I₃ globalEuclideanEmbedding p (heightTorusRotationFrame p a) := by
  rw [globalEuclideanEmbedding_derivative, torusRawRotationFrame_apply]
  exact Prod.ext (sphereRawRotation_eq_mvfderiv p.1 ![0, 0, a 0])
    (Prod.ext (sphereRawRotation_eq_mvfderiv p.2.1 ![0, 0, a 1])
      (sphereRawRotation_eq_mvfderiv p.2.2 ![0, 0, a 2]))

/-- A nonzero equatorial rotation cannot vanish at a point of the equator. -/
theorem equatorRawRotation_injective (p : UnitSphere) (hp : (p : Vec3) 2 = 0) :
    Injective (equatorRawRotation p) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  have h : equatorRawRotation p a = 0 := ha
  rw [equatorRawRotation_apply] at h
  by_contra hn
  have h₀ := congrArg (fun x : Vec3 ↦ x 0) h
  have h₁ := congrArg (fun x : Vec3 ↦ x 1) h
  change -a * (p : Vec3) 1 = 0 at h₀
  change a * (p : Vec3) 0 = 0 at h₁
  have hpx : (p : Vec3) 0 = 0 := (mul_eq_zero.mp h₁).resolve_left hn
  have hpy : (p : Vec3) 1 = 0 := by
    have hz : a * (p : Vec3) 1 = 0 := by simpa only [neg_mul, neg_eq_zero] using h₀
    exact (mul_eq_zero.mp hz).resolve_left hn
  have hp0 : (p : Vec3) = 0 := by ext i; fin_cases i <;> simp [hpx, hpy, hp]
  have hp1 := mem_sphere_zero_iff_norm.mp p.property
  rw [hp0, norm_zero] at hp1
  exact zero_ne_one hp1

/-- The polynomial upper frame has rank three on the actual torus. -/
theorem torusRawRotationFrame_injective (p : TrineProduct) (hp : p ∈ globalEquators) :
    Injective (torusRawRotationFrame p) := by
  intro a b h
  have h₀ := equatorRawRotation_injective p.1 hp.1 (congrArg Prod.fst h)
  have h₁ := equatorRawRotation_injective p.2.1 hp.2.1 (congrArg (fun x : Ambient ↦ x.2.1) h)
  have h₂ := equatorRawRotation_injective p.2.2 hp.2.2 (congrArg (fun x : Ambient ↦ x.2.2) h)
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The upper polynomial frame is globally continuous. -/
theorem continuous_torusRawRotationFrame : Continuous torusRawRotationFrame := by
  have he : Continuous equatorRawRotation :=
    continuous_sphereRawRotation.clm_comp continuous_const
  apply continuous_clm_apply.2
  intro a
  exact ((he.comp continuous_fst).clm_apply continuous_const).prodMk
    (((he.comp continuous_snd.fst).clm_apply continuous_const).prodMk
      ((he.comp continuous_snd.snd).clm_apply continuous_const))

private theorem globalEquatorParam_exp_coe (θ : ℝ) :
    (globalEquatorParam (Circle.exp θ) : Vec3) = toLp 2 ![Real.cos θ, Real.sin θ, 0] := by
  ext i
  fin_cases i <;> simp [globalEquatorParam, equatorialLinearIsometry, Circle.coe_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem hasDerivAt_equatorAngle (θ a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (globalEquatorParam (Circle.exp (θ + a * t)) : Vec3))
      (equatorRawRotation (globalEquatorParam (Circle.exp θ)) a) 0 := by
  have hθ : HasDerivAt (fun t : ℝ ↦ θ + a * t) a 0 :=
    by simpa using ((hasDerivAt_id 0).const_mul a).const_add θ
  have hp : HasDerivAt (fun t : ℝ ↦ ![Real.cos (θ + a * t), Real.sin (θ + a * t), 0])
      ![-Real.sin θ * a, Real.cos θ * a, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun t : ℝ ↦ Real.cos (θ + a * t)) (-Real.sin θ * a) 0
      simpa only [mul_zero, add_zero] using hθ.cos
    · change HasDerivAt (fun t : ℝ ↦ Real.sin (θ + a * t)) (Real.cos θ * a) 0
      simpa only [mul_zero, add_zero] using hθ.sin
    · exact hasDerivAt_const _ _
  have he := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 hp
  convert he using 1
  · funext t
    exact globalEquatorParam_exp_coe _
  · rw [equatorRawRotation_apply, globalEquatorParam_exp_coe]
    ext i
    fin_cases i <;> simp <;> ring

local instance trineBoundaryRotationFramesComplexFinrank :
    Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩

local instance trineBoundaryRotationFramesTorusChartedSpace : ChartedSpace
    (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (Circle × (Circle × Circle)) :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (Circle × (Circle × Circle)))

private theorem torusRawRotationFrame_mem_tangent_range (p : globalEquators) (a : R³) :
    let := globalEquatorCharts
    torusRawRotationFrame p.val a ∈
      (mvfderiv Iₜ (globalEuclideanEmbedding ∘ (Subtype.val : globalEquators → TrineProduct)) p).range := by
  let := globalEquatorCharts
  let : IsManifold Iₜ ∞ globalEquators := globalEquatorCharts_isManifold
  let T := Circle × (Circle × Circle)
  let W := EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  let z := torusLabelDiffeomorph.symm p
  obtain ⟨θ₀, h₀⟩ := Circle.exp_surjective z.1
  obtain ⟨θ₁, h₁⟩ := Circle.exp_surjective z.2.1
  obtain ⟨θ₂, h₂⟩ := Circle.exp_surjective z.2.2
  let c (t : ℝ) : T :=
    (Circle.exp (θ₀ + a 0 * t), Circle.exp (θ₁ + a 1 * t), Circle.exp (θ₂ + a 2 * t))
  have hc : ContMDiff 𝓘(ℝ) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞ c := by
    have h (θ r : ℝ) : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (fun t : ℝ ↦ Circle.exp (θ + r * t)) :=
      contMDiff_circleExp.comp (contMDiff_const.add (contMDiff_const.mul contMDiff_id))
    exact (h θ₀ (a 0)).prodMk ((h θ₁ (a 1)).prodMk (h θ₂ (a 2)))
  have hc' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, W) ∞ c := by
    dsimp only [W]
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact hc
  let γ : ℝ → globalEquators := torusLabelDiffeomorph ∘ c
  have hγ : ContMDiff 𝓘(ℝ) Iₜ ∞ γ := torusLabelDiffeomorph.contMDiff.comp hc'
  have hc₀ : c 0 = z := by simp [c, h₀, h₁, h₂]
  have hγ₀ : γ 0 = p := by
    change torusLabelDiffeomorph (c 0) = p
    rw [hc₀]
    exact torusLabelDiffeomorph.apply_symm_apply p
  have he (t : ℝ) : (γ t).val = globalTorusParam (c t) := by
    change (Subtype.val : globalEquators → TrineProduct) (torusLabelDiffeomorph (c t)) = _
    rw [globalEquator_val_eq, Function.comp_apply, torusLabelDiffeomorph.symm_apply_apply]
  have hp : p.val = globalTorusParam z := by
    rw [← hγ₀, he, hc₀]
  have hp₀ : p.val.1 = globalEquatorParam (Circle.exp θ₀) := by rw [hp, h₀]; rfl
  have hp₁ : p.val.2.1 = globalEquatorParam (Circle.exp θ₁) := by rw [hp, h₁]; rfl
  have hp₂ : p.val.2.2 = globalEquatorParam (Circle.exp θ₂) := by rw [hp, h₂]; rfl
  let F : globalEquators → Ambient := globalEuclideanEmbedding ∘ Subtype.val
  have hF : ContMDiff Iₜ 𝓘(ℝ, Ambient) ∞ F :=
    contMDiff_globalEuclideanEmbedding.comp globalEquator_val_isSmoothEmbedding.contMDiff
  have hder : HasDerivAt (F ∘ γ) (torusRawRotationFrame p.val a) 0 := by
    have h := (hasDerivAt_equatorAngle θ₀ (a 0)).prodMk
      ((hasDerivAt_equatorAngle θ₁ (a 1)).prodMk (hasDerivAt_equatorAngle θ₂ (a 2)))
    have heq : F ∘ γ = fun t : ℝ ↦
        ((globalEquatorParam (Circle.exp (θ₀ + a 0 * t)) : Vec3),
          ((globalEquatorParam (Circle.exp (θ₁ + a 1 * t)) : Vec3),
            (globalEquatorParam (Circle.exp (θ₂ + a 2 * t)) : Vec3))) := by
      funext t
      change globalEuclideanEmbedding (γ t).val = _
      rw [he]
      rfl
    rw [heq, torusRawRotationFrame_apply, hp₀, hp₁, hp₂]
    exact h
  have hchain := mvfderiv_comp_apply 0 (hF.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  have hval : mvfderiv 𝓘(ℝ) (F ∘ γ) 0 (1 : ℝ) = torusRawRotationFrame p.val a := by
    rw [mvfderiv_eq_fderiv_apply, hder.hasFDerivAt.fderiv]
    simp
  have hmem : torusRawRotationFrame p.val a ∈ (mvfderiv Iₜ F (γ 0)).range := by
    exact ⟨mfderiv 𝓘(ℝ) Iₜ γ 0 (1 : ℝ), hchain.symm.trans hval⟩
  rw [hγ₀] at hmem
  exact hmem

/-- The upper polynomial frame spans the differential of the actual native
equator inclusion in its retained atlas. -/
theorem torusRawRotationFrame_range (p : globalEquators) :
    let := globalEquatorCharts
    (torusRawRotationFrame p.val).range =
      (mvfderiv Iₜ (globalEuclideanEmbedding ∘ (Subtype.val : globalEquators → TrineProduct)) p).range := by
  let := globalEquatorCharts
  have hle : (torusRawRotationFrame p.val).range ≤
      (mvfderiv Iₜ (globalEuclideanEmbedding ∘ (Subtype.val : globalEquators → TrineProduct)) p).range := by
    rintro v ⟨a, rfl⟩
    exact torusRawRotationFrame_mem_tangent_range p a
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hder := globalEquator_val_isSmoothEmbedding
  have hInj : Injective
      (mvfderiv Iₜ (globalEuclideanEmbedding ∘ (Subtype.val : globalEquators → TrineProduct)) p) := by
    rw [mvfderiv_comp p (contMDiff_globalEuclideanEmbedding.mdifferentiableAt (by simp))
      (hder.contMDiff.mdifferentiableAt (by simp))]
    exact (globalEuclideanEmbedding_derivative_injective p.val).comp
      (hder.isImmersion.mfderiv_injective (by simp) p)
  rw [LinearMap.finrank_range_of_inj (torusRawRotationFrame_injective p.val p.property),
    LinearMap.finrank_range_of_inj hInj]
  rfl

end JainFirst.Pairwise.TrineAmbient
