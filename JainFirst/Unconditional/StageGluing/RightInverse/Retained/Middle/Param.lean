module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.CompactClass
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Pairwise.MixedStageAmbientTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Middle comparison (package C2), part 1: the parametric chart family of the undone tube

`chartFamily G φ ψ b = ψ (N (paramAmbient G φ 0 b))`: the parametric ambient tube of
`Nonlinear/Lipschitz/ParamCoefficients.lean` with **zero** height axes (this is the
Hamiltonian-undone tube: the outer height rotation is the identity), normalized to the sphere
product and read in a chart `ψ`. It is smooth on an open domain. At the zero displacement:

* its value is `rawChart ψ p = ψ (N p)` (`chartFamily_zero`);
* at every point whose raw positions are unit vectors, whose matrices are orthogonal and whose
  direction map is per-dart isometric with transported directions tangent to the positions (the
  conditions of `frameClass`), the undone ambient tube is a sphere-product point
  (`paramAmbient_zero_eq_inclusion`), its vertical derivative is isometric
  (`norm_le_fiberDerivative_paramAmbient`), hence the vertical derivative of the chart family is
  bounded below by the inverse of `‖D(ι ∘ ψ⁻¹)‖` (`norm_le_mul_fiberDerivative_chartFamily`) and is
  invertible with inverse bounded by the same number (`isInvertible_of_norm_le_mul`).
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Raw" => (Dart E → Fin 3 → ℝ)
local notation "Ambient" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "Chart" => PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
  (Dart E → EuclideanSpace ℝ (Fin 2)) ∞

/-! ## Elementary facts on unit vectors and orthogonal matrices -/

theorem norm_toLp_sq (v : Fin 3 → ℝ) : ‖(toLp 2 v : Vec3)‖ ^ 2 = v ⬝ᵥ v := by
  have h := real_inner_self_eq_norm_sq (toLp 2 v : Vec3)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLp] at h
  exact h.symm

theorem norm_toLp_eq_one {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : ‖(toLp 2 v : Vec3)‖ = 1 := by
  have h := norm_toLp_sq v
  rw [hv] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_toLp_mulVec_of_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * M = 1)
    (v : Fin 3 → ℝ) : ‖(toLp 2 (M *ᵥ v) : Vec3)‖ = ‖(toLp 2 v : Vec3)‖ := by
  have hd : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
      Matrix.one_mulVec]
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_toLp_sq, norm_toLp_sq, hd]

/-- The sphere-product point with the given unit raw positions. -/
def unitPoint (p : Raw) (hp : ∀ d, p d ⬝ᵥ p d = 1) : Dart E → UnitSphere :=
  fun d ↦ ⟨toLp 2 (p d), mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one (hp d))⟩

theorem sphereAxisAmbient_zero_axis (t : ℝ) (x : Vec3) : sphereAxisAmbient 0 t x = x := by
  simp only [sphereAxisAmbient, map_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec,
    toLp_ofLp]

/-! ## The family -/

/-- Ambient coordinates of raw vectors. -/
def rawAmbient : Raw →L[ℝ] Ambient :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Fin 3 → ℝ) d)

theorem rawAmbient_apply (p : Raw) (d : Dart E) : rawAmbient p d = toLp 2 (p d) := rfl

theorem rawAmbient_raw (y : Dart E → UnitSphere) :
    rawAmbient (fun d ↦ ofLp (y d : Vec3)) = sphereProductInclusion (Dart E) y := by
  funext d
  change toLp 2 (ofLp (y d : Vec3)) = (y d : Vec3)
  exact toLp_ofLp 2 _

/-- The undone tube read in the chart `ψ`. -/
def chartFamily (ψ : Chart) (b : (Features × Dir) × Fibre) : Fibre :=
  ψ (sphereProductNormalize (Dart E) (paramAmbient G φ 0 b))

/-- Its open smoothness domain. -/
def chartFamilyDomain (ψ : Chart) : Set ((Features × Dir) × Fibre) :=
  {b | paramAmbient G φ 0 b ∈ sphereProductAmbientOpen (Dart E) ∧
    sphereProductNormalize (Dart E) (paramAmbient G φ 0 b) ∈ ψ.source}

/-- The chart read on raw positions. -/
def rawChart (ψ : Chart) (p : Raw) : Fibre :=
  ψ (sphereProductNormalize (Dart E) (rawAmbient p))

/-- Its open smoothness domain. -/
def rawChartDomain (ψ : Chart) : Set Raw :=
  {p | rawAmbient p ∈ sphereProductAmbientOpen (Dart E) ∧
    sphereProductNormalize (Dart E) (rawAmbient p) ∈ ψ.source}

/-- The inverse chart read in ambient coordinates. -/
def chartInclusion (ψ : Chart) (y : Fibre) : Ambient :=
  sphereProductInclusion (Dart E) (ψ.symm y)

theorem isOpen_normalizeSource (ψ : Chart) :
    IsOpen ((sphereProductAmbientOpen (Dart E) : Set Ambient) ∩
      sphereProductNormalize (Dart E) ⁻¹' ψ.source) :=
  (contMDiffOn_sphereProductNormalize (Dart E)).continuousOn.isOpen_inter_preimage
    (sphereProductAmbientOpen (Dart E)).isOpen ψ.open_source

theorem isOpen_chartFamilyDomain (ψ : Chart) : IsOpen (chartFamilyDomain G φ ψ) :=
  (isOpen_normalizeSource ψ).preimage (contDiff_paramAmbient G φ 0).continuous

theorem isOpen_rawChartDomain (ψ : Chart) : IsOpen (rawChartDomain (E := E) ψ) :=
  (isOpen_normalizeSource ψ).preimage (rawAmbient (E := E)).continuous

theorem contDiffOn_chartFamily (ψ : Chart) :
    ContDiffOn ℝ ∞ (chartFamily G φ ψ) (chartFamilyDomain G φ ψ) := by
  intro b hb
  have hN := ((contMDiffOn_sphereProductNormalize (Dart E)) _ hb.1).contMDiffAt
    ((sphereProductAmbientOpen (Dart E)).isOpen.mem_nhds hb.1)
  have hψ := (ψ.contMDiffOn _ hb.2).contMDiffAt (ψ.open_source.mem_nhds hb.2)
  exact (hψ.comp b (hN.comp b
    (contDiff_paramAmbient G φ 0).contDiffAt.contMDiffAt)).contDiffAt.contDiffWithinAt

theorem contDiffOn_rawChart (ψ : Chart) :
    ContDiffOn ℝ ∞ (rawChart (E := E) ψ) (rawChartDomain ψ) := by
  intro p hp
  have hN := ((contMDiffOn_sphereProductNormalize (Dart E)) _ hp.1).contMDiffAt
    ((sphereProductAmbientOpen (Dart E)).isOpen.mem_nhds hp.1)
  have hψ := (ψ.contMDiffOn _ hp.2).contMDiffAt (ψ.open_source.mem_nhds hp.2)
  exact (hψ.comp p (hN.comp p
    (rawAmbient (E := E)).contDiff.contDiffAt.contMDiffAt)).contDiffAt.contDiffWithinAt

theorem contDiffOn_chartInclusion (ψ : Chart) :
    ContDiffOn ℝ ∞ (chartInclusion (E := E) ψ) ψ.target :=
  ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn

theorem contDiffOn_fiberDerivative_chartFamily (ψ : Chart) :
    ContDiffOn ℝ ∞ (fiberDerivative (chartFamily G φ ψ)) (chartFamilyDomain G φ ψ) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_chartFamilyDomain G φ ψ)).1
    (contDiffOn_chartFamily G φ ψ)).2.clm_comp contDiffOn_const

/-! ## At the zero displacement -/

theorem paramAmbient_zero_fibre (f : Features) (L : Dir) :
    paramAmbient G φ 0 ((f, L), 0) = rawAmbient f.2.1 := by
  have hdir : paramDirection f.2.2 L 0 = 0 := by
    simpa only [zero_smul] using paramDirection_smul f.2.2 L 0 (0 : Fibre)
  have hbl : mixedStageBlendedAxes G φ f.1 f.2.1 0 = 0 := by
    simpa only [zero_smul] using mixedStageBlendedAxes_smul G φ f.1 f.2.1 0 0
  funext d
  change sphereAxisAmbient (ofLp ((0 : Ambient) d)) f.1 (sphereAxisAmbient
    (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L 0) d) 1 (toLp 2 (f.2.1 d))) =
      toLp 2 (f.2.1 d)
  rw [hdir, hbl, Pi.zero_apply, Pi.zero_apply, ofLp_zero, sphereAxisAmbient_zero_axis,
    sphereAxisAmbient_zero_axis]

theorem chartFamily_zero (ψ : Chart) (f : Features) (L : Dir) :
    chartFamily G φ ψ ((f, L), 0) = rawChart ψ f.2.1 := by
  rw [chartFamily, paramAmbient_zero_fibre, rawChart]

theorem chartFamilyDomain_zero_iff (ψ : Chart) (f : Features) (L : Dir) :
    ((f, L), 0) ∈ chartFamilyDomain G φ ψ ↔ f.2.1 ∈ rawChartDomain ψ := by
  change (paramAmbient G φ 0 ((f, L), 0) ∈ _ ∧ _) ↔ (rawAmbient f.2.1 ∈ _ ∧ _)
  rw [paramAmbient_zero_fibre]

/-- With unit raw positions the undone tube is a sphere-product point. -/
theorem paramAmbient_eq_inclusion (f : Features) (L : Dir) (x : Fibre)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1) :
    paramAmbient G φ 0 ((f, L), x) = sphereProductInclusion (Dart E)
      (graphAxisRotation (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L x)) 1
        (unitPoint f.2.1 hp)) := by
  funext d
  change sphereAxisAmbient (ofLp ((0 : Ambient) d)) f.1 (sphereAxisAmbient
    (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L x) d) 1 (toLp 2 (f.2.1 d))) =
      (graphAxisRotation (mixedStageBlendedAxes G φ f.1 f.2.1 (paramDirection f.2.2 L x)) 1
        (unitPoint f.2.1 hp) d : Vec3)
  rw [Pi.zero_apply, ofLp_zero, sphereAxisAmbient_zero_axis]
  exact sphereAxisAmbient_eq_graphAxisRotation _ 1 (unitPoint f.2.1 hp) d

theorem inclusion_normalize_paramAmbient (f : Features) (L : Dir) (x : Fibre)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1) :
    sphereProductInclusion (Dart E) (sphereProductNormalize (Dart E)
      (paramAmbient G φ 0 ((f, L), x))) = paramAmbient G φ 0 ((f, L), x) := by
  rw [paramAmbient_eq_inclusion G φ f L x hp, sphereProductNormalize_inclusion]

/-- The vertical derivative of the undone tube at the zero displacement is isometric on the
frame-class conditions. -/
theorem norm_le_fiberDerivative_paramAmbient (f : Features) (L : Dir)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1) (hM : ∀ d, (f.2.2 d)ᵀ * f.2.2 d = 1)
    (hL : ∀ (w : Fibre) (d : Dart E), ‖(toLp 2 (L w d) : EuclideanSpace ℝ (Fin 3))‖ = ‖w d‖ ∧
      (f.2.2 d *ᵥ L w d) ⬝ᵥ f.2.1 d = 0) (w : Fibre) :
    ‖w‖ ≤ ‖fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w‖ := by
  have hd (d : Dart E) : ‖fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w d‖ = ‖w d‖ := by
    have h := paramFiberDerivative_zero_apply G φ 0 f L w d
    rw [mixedStageBlendedAxes_cross_raw G φ f.1 f.2.1 (paramDirection f.2.2 L w) hp
      (fun d' ↦ (hL w d').2) d] at h
    simp only [Pi.zero_apply, ofLp_zero, map_zero, smul_zero, NormedSpace.exp_zero,
      Matrix.one_mulVec] at h
    have h' : ofLp (fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w d) =
        f.2.2 d *ᵥ L w d := h
    have he : fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w d =
        toLp 2 (f.2.2 d *ᵥ L w d) := by
      rw [← h', toLp_ofLp]
    rw [he, norm_toLp_mulVec_of_orthogonal (hM d)]
    exact (hL w d).1
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d ↦ ?_
  rw [← hd d]
  exact norm_le_pi_norm (fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w) d

/-- Near the zero displacement, `ι ∘ ψ⁻¹ ∘ chartFamily` is the undone tube (unit positions). -/
theorem chartInclusion_comp_chartFamily_eventuallyEq (ψ : Chart) (f : Features) (L : Dir)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    (chartInclusion ψ ∘ fun x : Fibre ↦ chartFamily G φ ψ ((f, L), x)) =ᶠ[𝓝 0]
      fun x ↦ paramAmbient G φ 0 ((f, L), x) := by
  have hO := isOpen_chartFamilyDomain G φ ψ
  have hcont : Continuous (fun x : Fibre ↦ ((f, L), x)) := continuous_const.prodMk continuous_id
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hb)] with x hx
  have hx' : sphereProductNormalize (Dart E) (paramAmbient G φ 0 ((f, L), x)) ∈ ψ.source := hx.2
  change sphereProductInclusion (Dart E) (ψ.symm (ψ (sphereProductNormalize (Dart E)
    (paramAmbient G φ 0 ((f, L), x))))) = paramAmbient G φ 0 ((f, L), x)
  have hl : ψ.symm (ψ (sphereProductNormalize (Dart E) (paramAmbient G φ 0 ((f, L), x)))) =
      sphereProductNormalize (Dart E) (paramAmbient G φ 0 ((f, L), x)) := ψ.left_inv hx'
  rw [hl]
  exact inclusion_normalize_paramAmbient G φ f L x hp

theorem differentiableAt_chartFamily_zero (ψ : Chart) (f : Features) (L : Dir)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    DifferentiableAt ℝ (chartFamily G φ ψ) ((f, L), 0) :=
  ((contDiffOn_chartFamily G φ ψ).contDiffAt
    ((isOpen_chartFamilyDomain G φ ψ).mem_nhds hb)).differentiableAt (by simp)

theorem chartFamily_zero_source (ψ : Chart) (f : Features) (L : Dir)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    sphereProductNormalize (Dart E) (paramAmbient G φ 0 ((f, L), 0)) ∈ ψ.source :=
  hb.2

theorem chartFamily_zero_target (ψ : Chart) (f : Features) (L : Dir)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    chartFamily G φ ψ ((f, L), 0) ∈ ψ.target := by
  have h := ψ.map_source (chartFamily_zero_source G φ ψ f L hb)
  exact h

theorem differentiableAt_chartInclusion_chartFamily (ψ : Chart) (f : Features) (L : Dir)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    DifferentiableAt ℝ (chartInclusion ψ) (chartFamily G φ ψ ((f, L), 0)) :=
  ((contDiffOn_chartInclusion ψ).contDiffAt
    (ψ.open_target.mem_nhds (chartFamily_zero_target G φ ψ f L hb))).differentiableAt (by simp)

theorem hasFDerivAt_chartFamily_fibre (ψ : Chart) (f : Features) (L : Dir)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    HasFDerivAt (fun x : Fibre ↦ chartFamily G φ ψ ((f, L), x))
      (fiberDerivative (chartFamily G φ ψ) ((f, L), 0)) 0 :=
  hasFDerivAt_fiberDerivative (chartFamily G φ ψ) (p := ((f, L), (0 : Fibre)))
    (differentiableAt_chartFamily_zero G φ ψ f L hb)

theorem hasFDerivAt_paramAmbient_fibre (f : Features) (L : Dir) :
    HasFDerivAt (fun x : Fibre ↦ paramAmbient G φ 0 ((f, L), x))
      (fiberDerivative (paramAmbient G φ 0) ((f, L), 0)) 0 :=
  hasFDerivAt_fiberDerivative (paramAmbient G φ 0) (p := ((f, L), (0 : Fibre)))
    ((contDiff_paramAmbient G φ 0).differentiable (by simp) _)

/-- The chain rule identity behind the lower bound. -/
theorem fderiv_chartInclusion_comp_fiberDerivative (ψ : Chart) (f : Features) (L : Dir)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) :
    (fderiv ℝ (chartInclusion ψ) (chartFamily G φ ψ ((f, L), 0))).comp
        (fiberDerivative (chartFamily G φ ψ) ((f, L), 0)) =
      fiberDerivative (paramAmbient G φ 0) ((f, L), 0) := by
  have hF := hasFDerivAt_chartFamily_fibre G φ ψ f L hb
  have e1 : fderiv ℝ (chartInclusion ψ ∘ fun x : Fibre ↦ chartFamily G φ ψ ((f, L), x)) 0 =
      (fderiv ℝ (chartInclusion ψ) (chartFamily G φ ψ ((f, L), 0))).comp
        (fiberDerivative (chartFamily G φ ψ) ((f, L), 0)) := by
    rw [fderiv_comp (0 : Fibre) (differentiableAt_chartInclusion_chartFamily G φ ψ f L hb)
      hF.differentiableAt, hF.fderiv]
  rw [← e1, (chartInclusion_comp_chartFamily_eventuallyEq G φ ψ f L hp hb).fderiv_eq,
    (hasFDerivAt_paramAmbient_fibre G φ f L).fderiv]

/-- **Lower bound of the vertical derivative of the chart family** on the frame-class
conditions: `ι ∘ ψ⁻¹ ∘ chartFamily` is the undone tube near the zero displacement. -/
theorem norm_le_mul_fiberDerivative_chartFamily (ψ : Chart) (f : Features) (L : Dir)
    (hp : ∀ d, f.2.1 d ⬝ᵥ f.2.1 d = 1) (hM : ∀ d, (f.2.2 d)ᵀ * f.2.2 d = 1)
    (hL : ∀ (w : Fibre) (d : Dart E), ‖(toLp 2 (L w d) : EuclideanSpace ℝ (Fin 3))‖ = ‖w d‖ ∧
      (f.2.2 d *ᵥ L w d) ⬝ᵥ f.2.1 d = 0)
    (hb : ((f, L), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ) (w : Fibre) :
    ‖w‖ ≤ ‖fderiv ℝ (chartInclusion ψ) (chartFamily G φ ψ ((f, L), 0))‖ *
      ‖fiberDerivative (chartFamily G φ ψ) ((f, L), 0) w‖ := by
  have heq := fderiv_chartInclusion_comp_fiberDerivative G φ ψ f L hp hb
  have h3 : ‖fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w‖ =
      ‖fderiv ℝ (chartInclusion ψ) (chartFamily G φ ψ ((f, L), 0))
          (fiberDerivative (chartFamily G φ ψ) ((f, L), 0) w)‖ := by
    rw [← heq, ContinuousLinearMap.comp_apply]
  calc ‖w‖ ≤ ‖fiberDerivative (paramAmbient G φ 0) ((f, L), 0) w‖ :=
        norm_le_fiberDerivative_paramAmbient G φ f L hp hM hL w
    _ = _ := h3
    _ ≤ _ := ContinuousLinearMap.le_opNorm _ _

/-- A linear endomorphism of a finite-dimensional space bounded below is invertible, with the
inverse bounded by the reciprocal constant. -/
theorem isInvertible_of_norm_le_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (K : X →L[ℝ] X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, ‖w‖ ≤ C * ‖K w‖) : K.IsInvertible ∧ ‖K.inverse‖ ≤ C := by
  have hinj : Function.Injective K := by
    intro a b hab
    have h₀ := h (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h₀
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h₀)
  have hsurj : Function.Surjective K.toLinearMap :=
    LinearMap.injective_iff_surjective.1 hinj
  let e : X ≃L[ℝ] X :=
    (LinearEquiv.ofBijective K.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hK : (e : X →L[ℝ] X) = K := by
    ext x
    rfl
  refine ⟨⟨e, hK⟩, ?_⟩
  rw [← hK, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  have h₁ := h (e.symm y)
  have h₂ : K (e.symm y) = y := by
    rw [← hK]
    exact e.apply_symm_apply y
  rw [h₂] at h₁
  exact h₁

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
