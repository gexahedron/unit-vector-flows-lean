module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.ParamCoefficients
import all JainFirst.Pairwise.MixedStageAmbientTube
import all JainFirst.Pairwise.MixedStageBoundaryRotation
import all JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization

/-!
# The frame class and the centre of the parametric tube (package N1b, part 1)

`frameClass Λ` is the set of (jet, direction map) pairs with jet norm at most `Λ`, unit raw
positions, orthogonal frame matrices, per-dart isometric direction maps, and transported
directions tangent to the positions. It does not depend on the axes. At every point of the class
the parametric ambient tube has an injective vertical derivative at the zero displacement and its
centre lies in the ambient open set, i.e. the centre lies in the open coefficient domain.
-/

open Function Manifold Matrix Metric NormedSpace Set TauCeti WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3)

local notation "Raw" => (Dart E → Fin 3 → ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The frame class of bound `Λ`. -/
def frameClass (Λ : ℝ) : Set (Jets × Dir) :=
  {p | ‖p.1‖ ≤ Λ ∧ (∀ d, p.1.1.2.1 d ⬝ᵥ p.1.1.2.1 d = 1) ∧
    (∀ d, (p.1.1.2.2 d)ᵀ * p.1.1.2.2 d = 1) ∧
    ∀ (w : Fibre) (d : Dart E), ‖(toLp 2 (p.2 w d) : EuclideanSpace ℝ (Fin 3))‖ = ‖w d‖ ∧
      (p.1.1.2.2 d *ᵥ p.2 w d) ⬝ᵥ p.1.1.2.1 d = 0}

omit [Fintype E] in
/-- The blended rotation axis realizes any tangent raw velocity at unit raw positions. -/
theorem mixedStageBlendedAxes_cross_raw (t : ℝ) (x v : Raw) (hx : ∀ d, x d ⬝ᵥ x d = 1)
    (hv : ∀ d, v d ⬝ᵥ x d = 0) (d : Dart E) :
    mixedStageBlendedAxes G φ t x v d ⨯₃ x d = v d := by
  have hlower : graphBraneRotationAxis G φ .vertex x v d ⨯₃ x d = v d := by
    obtain ⟨⟨j, i⟩, rfl⟩ := (vertexDartEquiv G φ).surjective d
    rw [graphBraneRotationAxis, Equiv.symm_apply_apply]
    exact sphereRotationAxis_cross _ _ _ (hx _) (hv _)
  have hupper : mixedStageBoundaryAxes x v d ⨯₃ x d = v d := by
    simpa only [sphereRotationAxis, zero_smul, add_zero, mixedStageBoundaryAxes] using
      sphereRotationAxis_cross (x d) (v d) 0 (hx d) (hv d)
  simp only [mixedStageBlendedAxes, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, hlower, hupper, ← add_smul, sub_add_cancel, one_smul]

/-- The derivative of the exponential orbit of a vector. -/
theorem hasDerivAt_exp_smul_mulVec (A : M₃) (x : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • A) *ᵥ x) (A *ᵥ (exp (s • A) *ᵥ x)) s := by
  let L : M₃ →L[ℝ] (Fin 3 → ℝ) :=
    (show M₃ →ₗ[ℝ] (Fin 3 → ℝ) from
      { toFun := fun B ↦ B *ᵥ x
        map_add' := fun B C ↦ Matrix.add_mulVec B C x
        map_smul' := fun t B ↦ Matrix.smul_mulVec t B x }).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)
  change HasDerivAt (fun t : ℝ ↦ exp (t • A) *ᵥ x) ((A * exp (s • A)) *ᵥ x) s at h
  rw [Matrix.mulVec_mulVec]
  exact h

/-- The height rotation matrix is invertible on raw vectors. -/
theorem exp_height_mulVec_eq_zero {c : Fin 3 → ℝ} {t : ℝ} {y : Fin 3 → ℝ}
    (h : exp (t • crossProductMatrix ℝ c) *ᵥ y = 0) : y = 0 := by
  let R := sphereHeightRotation (toLp 2 c) t
  have hR : (R : M₃) = exp (t • crossProductMatrix ℝ c) := by
    change exp (t • (soThreeEquiv ℝ (ofLp (toLp 2 c)) : M₃)) = _
    rw [coe_soThreeEquiv, ofLp_toLp]
  have hInv : ((R⁻¹ : SO₃) : M₃) *ᵥ ((R : M₃) *ᵥ y) = y := by
    simpa only [inv_inv] using graphRotation_mulVec_inv_mulVec R⁻¹ y
  rw [hR, h, Matrix.mulVec_zero] at hInv
  exact hInv.symm

theorem paramDirection_smul (M : Dart E → M₃) (L : Dir) (s : ℝ) (w : Fibre) :
    paramDirection M L (s • w) = s • paramDirection M L w := by
  funext d
  simp only [paramDirection, map_smul, Pi.smul_apply, Matrix.mulVec_smul]

/-- The vertical derivative of the parametric tube at the zero displacement. -/
theorem paramFiberDerivative_zero_apply (f : Features) (L : Dir) (w : Fibre) (d : Dart E) :
    ofLp (fiberDerivative (paramAmbient G φ a) ((f, L), 0) w d) =
      exp (f.1 • crossProductMatrix ℝ (ofLp (a d))) *ᵥ
        (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L w) d ⨯₃ f.2.1 d) := by
  let F := paramAmbient G φ a
  let Der := fiberDerivative F ((f, L), 0)
  let C : (Dart E → Vec3) →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Vec3) d)
  have hv : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hA : HasFDerivAt (fun x : Fibre ↦ F ((f, L), x)) Der ((fun s : ℝ ↦ s • w) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative F (p := ((f, L), (0 : Fibre)))
      ((contDiff_paramAmbient G φ a).differentiable (by simp) _)
  have hline := hA.comp_hasDerivAt 0 hv
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 hline
  let b := mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L w) d
  let E₀ := exp (f.1 • crossProductMatrix ℝ (ofLp (a d)))
  have he : (C ∘ (fun x : Fibre ↦ F ((f, L), x)) ∘ fun s : ℝ ↦ s • w) =
      fun s : ℝ ↦ E₀ *ᵥ (exp (s • crossProductMatrix ℝ b) *ᵥ f.2.1 d) := by
    funext s
    have hb : mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L (s • w)) d = s • b := by
      rw [paramDirection_smul, mixedStageBlendedAxes_smul]
      rfl
    change ofLp (sphereAxisAmbient (ofLp (a d)) f.1 (sphereAxisAmbient
      (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L (s • w)) d) 1
        (toLp 2 (f.2.1 d)))) = _
    rw [hb, sphereAxisAmbient, sphereAxisAmbient, ofLp_toLp, ofLp_toLp, map_smul, one_smul]
  have h₀ := hasDerivAt_exp_smul_mulVec (crossProductMatrix ℝ b) (f.2.1 d) 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, crossProductMatrix_mulVec] at h₀
  have hformula := (E₀.mulVecLin.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 h₀
  rw [he] at hRaw
  exact hRaw.unique hformula

/-- At every point of the frame class, the vertical derivative at the zero displacement is
injective. -/
theorem paramFiberDerivative_zero_injective {Λ : ℝ} {p : Jets × Dir} (hp : p ∈ frameClass Λ) :
    Injective (fiberDerivative (paramAmbient G φ a) ((p.1.1, p.2), 0)) := by
  obtain ⟨-, hx, hM, hL⟩ := hp
  rw [injective_iff_map_eq_zero]
  intro w hw
  funext d
  have hd := congrArg (fun y : Dart E → Vec3 ↦ ofLp (y d)) hw
  simp only [Pi.zero_apply, ofLp_zero] at hd
  rw [paramFiberDerivative_zero_apply, mixedStageBlendedAxes_cross_raw G φ p.1.1.1 p.1.1.2.1
    (paramDirection p.1.1.2.2 p.2 w) hx (fun d' ↦ (hL w d').2) d] at hd
  have hv : p.1.1.2.2 d *ᵥ p.2 w d = 0 := exp_height_mulVec_eq_zero hd
  have hLw : p.2 w d = 0 := by
    have h := congrArg (fun y ↦ (p.1.1.2.2 d)ᵀ *ᵥ y) hv
    simpa only [Matrix.mulVec_mulVec, hM d, one_mulVec, Matrix.mulVec_zero] using h
  have hn := (hL w d).1
  rw [hLw, toLp_zero, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/-- At every point of the frame class, the centre of the parametric tube is in the ambient
open set. -/
theorem paramAmbient_zero_mem {Λ : ℝ} {p : Jets × Dir} (hp : p ∈ frameClass Λ) :
    paramAmbient G φ a ((p.1.1, p.2), 0) ∈ sphereProductAmbientOpen (Dart E) := by
  obtain ⟨-, hx, -, -⟩ := hp
  change ∀ d, paramAmbient G φ a ((p.1.1, p.2), 0) d ≠ 0
  intro d hzero
  have hdir : paramDirection p.1.1.2.2 p.2 (0 : Fibre) = 0 := by
    simpa only [zero_smul] using paramDirection_smul p.1.1.2.2 p.2 0 (0 : Fibre)
  have hblend : mixedStageBlendedAxes G φ p.1.1.1 p.1.1.2.1 0 = 0 := by
    simpa only [zero_smul] using mixedStageBlendedAxes_smul G φ p.1.1.1 p.1.1.2.1 0 0
  have h := congrArg (fun y : Vec3 ↦ ofLp y) hzero
  change ofLp (sphereAxisAmbient (ofLp (a d)) p.1.1.1 (sphereAxisAmbient
    (mixedStageBlendedAxes G φ p.1.1.1 p.1.1.2.1 (paramDirection p.1.1.2.2 p.2 0) d) 1
      (toLp 2 (p.1.1.2.1 d)))) = ofLp (0 : Vec3) at h
  rw [hdir, hblend, sphereAxisAmbient, sphereAxisAmbient, ofLp_toLp, ofLp_toLp, ofLp_zero,
    Pi.zero_apply, map_zero, smul_zero, NormedSpace.exp_zero, one_mulVec] at h
  have hx0 := exp_height_mulVec_eq_zero h
  simp only at hx0
  have h1 := hx d
  rw [hx0, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- The centre of every frame-class point lies in the open coefficient domain. -/
theorem frameClass_center_mem {Λ : ℝ} {p : Jets × Dir} (hp : p ∈ frameClass Λ) :
    (p, (0 : Fibre)) ∈ paramPrimary ⁻¹' paramDomain G φ a :=
  ⟨paramFiberDerivative_zero_injective G φ a hp, paramAmbient_zero_mem G φ a hp⟩

end JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz
