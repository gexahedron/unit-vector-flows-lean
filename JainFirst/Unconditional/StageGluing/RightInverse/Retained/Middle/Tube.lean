module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Param
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialEndFrame
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageAmbientTube
import all JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.ParamCoefficients
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Middle comparison (package C2), part 2: the actual coordinate tube is the chart family

For a compatible core `u`, a transport `T`, a datum `A` with the round Hamiltonian of the axes and a
spatial tube `S` whose compact tube is the mixed-stage compact tube, the coordinate tube `Φ` (chart
`ψ`) of the Hamiltonian-undone tube satisfies, at every point `z` of the closed strip and for every
displacement,

`Φ (z, x) = chartFamily G φ ψ ((featureMap z, coreDirection), x)`
(`coordinateTube_undoHamiltonian_eq_chartFamily`).

Consequently the rotation chart field `K` is the vertical derivative of the chart family at the
features (`rotationChartField_eq_fiberDerivative`, also as a germ), and the derivative of `K`,
of `K⁻¹`, and the fibre derivative of `(∂ₓΦ)⁻¹` at `0` (the coefficient of the readback correction)
are bounded by the parametric quantities times `‖D featureMap‖ ≤ 2 ‖jet‖`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Chart" => PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
  (Dart E → EuclideanSpace ℝ (Fin 2)) ∞
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-! ## Generic bounds -/

theorem closedStrip_mem_nhds_of_open {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

theorem isOpen_openStrip : IsOpen Floer.openStrip :=
  isOpen_Ioo.preimage continuous_snd

/-- A linear map on the plane is bounded by its two partial derivatives. -/
theorem norm_clm_plane_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : (ℝ × ℝ) →L[ℝ] X) : ‖A‖ ≤ ‖A (1, 0)‖ + ‖A (0, 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hv]
  calc ‖v.1 • A (1, 0) + v.2 • A (0, 1)‖ ≤ ‖v.1‖ * ‖A (1, 0)‖ + ‖v.2‖ * ‖A (0, 1)‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ ‖v‖ * ‖A (1, 0)‖ + ‖v‖ * ‖A (0, 1)‖ := by
        gcongr
        · exact norm_fst_le v
        · exact norm_snd_le v
    _ = _ := by ring

/-- The derivative of an inverse family: `‖D(f⁻¹)‖ ≤ ‖f⁻¹‖² ‖Df‖`. -/
theorem norm_fderiv_inverse_le {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : X → F →L[ℝ] F} {x : X}
    (hf : DifferentiableAt ℝ f x) (hx : (f x).IsInvertible) :
    ‖fderiv ℝ (fun y ↦ (f y).inverse) x‖ ≤ ‖(f x).inverse‖ ^ 2 * ‖fderiv ℝ f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hf.fderiv_clm_inverse hx v, norm_neg]
  calc ‖(f x).inverse.comp ((fderiv ℝ f x v).comp (f x).inverse)‖
      ≤ ‖(f x).inverse‖ * (‖fderiv ℝ f x v‖ * ‖(f x).inverse‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖(f x).inverse‖ * ((‖fderiv ℝ f x‖ * ‖v‖) * ‖(f x).inverse‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

theorem norm_comp_inr_le {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X × Y →L[ℝ] Z) : ‖D.comp (ContinuousLinearMap.inr ℝ X Y)‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc ‖D (0, v)‖ ≤ ‖D‖ * ‖((0 : X), v)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖D‖ * ‖v‖ := by simp [Prod.norm_def]

/-! ## The actual coordinate tube -/

variable (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

theorem paramDirection_coreDirection (M : Dart E → Matrix (Fin 3) (Fin 3) ℝ) (x : Fibre) :
    paramDirection M (coreDirection G axes u) x =
      mixedStageCompatibleCoreSpatialDirection G axes u M x := by rfl

/-- The features of the actual tube at `z`, together with the core direction map. -/
def actualParam (z : ℝ × ℝ) :
    RoundGraphSpatialFeature E × ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Dart E → Fin 3 → ℝ)) :=
  (mixedStageCompatibleCoreSpatialFeatureMap G axes u T z, coreDirection G axes u)

theorem actualParam_raw (z : ℝ × ℝ) :
    (actualParam G axes u T z).1.2.1 =
      fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3) := by rfl

/-- The undone actual tube is the undone parametric tube at the actual features. -/
theorem paramAmbient_actual (z : ℝ × ℝ) (x : Fibre) :
    paramAmbient G φ 0 (actualParam G axes u T z, x) = sphereProductInclusion (Dart E)
      (graphAxisRotation (mixedStageBlendedAxes G φ
        ((chordParameter z.2 : ChordInterval) : ℝ)
        (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3))
        (mixedStageCompatibleCoreSpatialDirection G axes u
          (T.matrixMap (stripParameter z.1, chordParameter z.2)) x)) 1
        (stripMap (u.straightened axes) z)) := by
  funext d
  change sphereAxisAmbient (ofLp ((0 : Dart E → Vec3) d))
      ((chordParameter z.2 : ChordInterval) : ℝ)
      (sphereAxisAmbient (mixedStageBlendedAxes G φ ((chordParameter z.2 : ChordInterval) : ℝ)
        (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3))
        (paramDirection (T.matrixMap (stripParameter z.1, chordParameter z.2))
          (coreDirection G axes u) x) d) 1
        (toLp 2 (ofLp (stripMap (u.straightened axes) z d : Vec3)))) = _
  rw [Pi.zero_apply, ofLp_zero, sphereAxisAmbient_zero_axis, toLp_ofLp,
    paramDirection_coreDirection]
  exact sphereAxisAmbient_eq_graphAxisRotation _ 1 (stripMap (u.straightened axes) z) d

variable {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
  {δ : ℝ}

/-- **The actual coordinate tube is the chart family** at the actual features, at every point of
the closed strip and every displacement. -/
theorem coordinateTube_undoHamiltonian_eq_chartFamily
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (ψ : Chart) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (x : Fibre) :
    (S.undoHamiltonian A hω).coordinateTube ψ (z, x) =
      chartFamily G φ ψ (actualParam G axes u T z, x) := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hY : (S.undoHamiltonian A hω).tube (z, x) =
      graphAxisRotation (mixedStageBlendedAxes G φ
        ((chordParameter z.2 : ChordInterval) : ℝ)
        (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3))
        (mixedStageCompatibleCoreSpatialDirection G axes u
          (T.matrixMap (stripParameter z.1, chordParameter z.2)) x)) 1
        (stripMap (u.straightened axes) z) := by
    rw [S.undoHamiltonian_tube A hω hz x, ← S.compactTube_pullback, hK]
    change chordFlow A z.2 0 (graphAxisRotation (fun d ↦ ofLp (axes d))
      ((chordParameter z.2 : ChordInterval) : ℝ) (graphAxisRotation (mixedStageBlendedAxes G φ
        ((chordParameter z.2 : ChordInterval) : ℝ)
        (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3))
        (mixedStageCompatibleCoreSpatialDirection G axes u
          (T.matrixMap (stripParameter z.1, chordParameter z.2)) x)) 1
        (stripMap (u.straightened axes) z))) = _
    rw [← mixedStage_chordFlow_eq_axisRotation, mixedStageCompatibleCore_chordFlow_eq axes hH, ht,
      chordFlow_trans (mixedStageRoundData axes) hω, chordFlow_self]
  change ψ ((S.undoHamiltonian A hω).tube (z, x)) =
    ψ (sphereProductNormalize (Dart E) (paramAmbient G φ 0 (actualParam G axes u T z, x)))
  rw [hY, paramAmbient_actual, sphereProductNormalize_inclusion]

/-- The centre of the chart family at the actual features is the chart value of the straightened
core. -/
theorem chartFamily_actual_zero (ψ : Chart) (z : ℝ × ℝ) :
    chartFamily G φ ψ (actualParam G axes u T z, 0) = ψ (stripMap (u.straightened axes) z) := by
  rw [chartFamily_zero, actualParam_raw, rawChart, rawAmbient_raw,
    sphereProductNormalize_inclusion]

theorem rawChart_raw (ψ : Chart) (y : Dart E → UnitSphere) :
    rawChart ψ (fun d ↦ ofLp (y d : Vec3)) = ψ y := by
  rw [rawChart, rawAmbient_raw, sphereProductNormalize_inclusion]

theorem actualParam_mem_domain (ψ : Chart) {z : ℝ × ℝ}
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    (actualParam G axes u T z, (0 : Fibre)) ∈ chartFamilyDomain G φ ψ := by
  rw [chartFamilyDomain_zero_iff, actualParam_raw]
  change rawAmbient (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3)) ∈ _ ∧
    sphereProductNormalize (Dart E) (rawAmbient
      (fun d ↦ ofLp (stripMap (u.straightened axes) z d : Vec3))) ∈ ψ.source
  rw [rawAmbient_raw, sphereProductNormalize_inclusion]
  exact ⟨sphereProductInclusion_mem_ambientOpen (Dart E) _, hψ⟩

/-- The rotation chart field is the vertical derivative of the chart family at the actual
features. -/
theorem rotationChartField_eq_fiberDerivative
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (ψ : Chart) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    mixedStageCompatibleCoreRotationChartField G axes u T ψ z =
      fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0) := by
  have h : chartFibreFDeriv ((S.undoHamiltonian A hω).coordinateTube ψ) z 0 =
      mixedStageCompatibleCoreRotationChartField G axes u T ψ z :=
    mixedStageCompatibleCore_chartFibreFDeriv_undoHamiltonian_eq G φ axes u T hH S hK ψ hz hψ
  rw [← h]
  have hfun : (fun v : Fibre ↦ (S.undoHamiltonian A hω).coordinateTube ψ (z, v)) =
      fun v ↦ chartFamily G φ ψ (actualParam G axes u T z, v) :=
    funext fun v ↦ coordinateTube_undoHamiltonian_eq_chartFamily G φ axes u T hH S hK ψ
      (Ioo_subset_Icc_self hz) v
  have hd : DifferentiableAt ℝ (chartFamily G φ ψ) (actualParam G axes u T z, 0) :=
    ((contDiffOn_chartFamily G φ ψ).contDiffAt ((isOpen_chartFamilyDomain G φ ψ).mem_nhds
      (actualParam_mem_domain G φ axes u T ψ hψ))).differentiableAt (by simp)
  have hF : HasFDerivAt (fun v : Fibre ↦ chartFamily G φ ψ (actualParam G axes u T z, v))
      (fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)) 0 :=
    hasFDerivAt_fiberDerivative (chartFamily G φ ψ) (p := (actualParam G axes u T z, (0 : Fibre))) hd
  change fderiv ℝ (fun v : Fibre ↦ (S.undoHamiltonian A hω).coordinateTube ψ (z, v)) 0 = _
  rw [hfun, hF.fderiv]

/-- The open set of the open strip where the straightened core lies in the chart source. -/
theorem isOpen_sourceSet (ψ : Chart) :
    IsOpen (Floer.openStrip ∩ stripMap (u.straightened axes) ⁻¹' ψ.source) :=
  ((u.straightened_smooth axes).continuousOn.mono (fun _ h ↦ Ioo_subset_Icc_self h)).isOpen_inter_preimage
    isOpen_openStrip ψ.open_source

/-- The same identity as a germ. -/
theorem rotationChartField_eventuallyEq
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (ψ : Chart) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    mixedStageCompatibleCoreRotationChartField G axes u T ψ =ᶠ[𝓝 z]
      fun z' ↦ fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z', 0) := by
  filter_upwards [(isOpen_sourceSet G axes u ψ).mem_nhds ⟨hz, hψ⟩] with z' hz'
  exact rotationChartField_eq_fiberDerivative G φ axes u T hH S hK ψ hz'.1 hz'.2

theorem differentiableAt_featureMap {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    DifferentiableAt ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z :=
  ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes u T).contDiffAt
    (closedStrip_mem_nhds_of_open hz)).differentiableAt (by simp)

/-- The derivative of the feature map is bounded by twice the true jet. -/
theorem norm_fderiv_featureMap_le {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    ‖fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z‖ ≤
      2 * ‖mixedStageCompatibleCoreSpatialJetAt G axes u T z‖ := by
  have hw : fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) Floer.closedStrip z =
      fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z :=
    fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open hz)
  have h₁ : ‖fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z (1, 0)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G axes u T z‖ := by
    rw [← hw]
    exact (norm_fst_le (mixedStageCompatibleCoreSpatialJetAt G axes u T z).2).trans
      (norm_snd_le _)
  have h₂ : ‖fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z (0, 1)‖ ≤
      ‖mixedStageCompatibleCoreSpatialJetAt G axes u T z‖ := by
    rw [← hw]
    exact (norm_snd_le (mixedStageCompatibleCoreSpatialJetAt G axes u T z).2).trans
      (norm_snd_le _)
  linarith [norm_clm_plane_le (fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z)]

/-- **Derivative bound of the rotation chart field.** -/
theorem norm_fderiv_rotationChartField_le
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (ψ : Chart) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    ‖fderiv ℝ (mixedStageCompatibleCoreRotationChartField G axes u T ψ) z‖ ≤
      ‖fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) (actualParam G axes u T z, 0)‖ *
        (2 * ‖mixedStageCompatibleCoreSpatialJetAt G axes u T z‖) := by
  rw [(rotationChartField_eventuallyEq G φ axes u T hH S hK ψ hz hψ).fderiv_eq]
  let g : ℝ × ℝ → (RoundGraphSpatialFeature E × ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Dart E → Fin 3 → ℝ))) × Fibre := fun z' ↦ (actualParam G axes u T z', 0)
  let D := fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) z
  have hg : HasFDerivAt g ((D.prod 0).prod 0) z :=
    (((differentiableAt_featureMap G axes u T hz).hasFDerivAt).prodMk
      (hasFDerivAt_const _ z)).prodMk (hasFDerivAt_const _ z)
  have hV : DifferentiableAt ℝ (fiberDerivative (chartFamily G φ ψ)) (g z) :=
    ((contDiffOn_fiberDerivative_chartFamily G φ ψ).contDiffAt
      ((isOpen_chartFamilyDomain G φ ψ).mem_nhds
        (actualParam_mem_domain G φ axes u T ψ hψ))).differentiableAt (by simp)
  have hcomp : HasFDerivAt
      (fun z' ↦ fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z', 0))
      ((fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) (g z)).comp ((D.prod 0).prod 0)) z :=
    hV.hasFDerivAt.comp z hg
  have hprod : ‖(D.prod (0 : (ℝ × ℝ) →L[ℝ] ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Dart E → Fin 3 → ℝ)))).prod (0 : (ℝ × ℝ) →L[ℝ] Fibre)‖ ≤
      2 * ‖mixedStageCompatibleCoreSpatialJetAt G axes u T z‖ := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk, ContinuousLinearMap.opNorm_prod,
      Prod.norm_mk, norm_zero, norm_zero, max_eq_left (norm_nonneg D),
      max_eq_left (norm_nonneg D)]
    exact norm_fderiv_featureMap_le G axes u T hz
  rw [hcomp.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

/-- **Bound of the readback correction coefficient** `D_x (∂ₓΦ)⁻¹` at the zero displacement. -/
theorem norm_fderiv_inverse_chartFibreFDeriv_le
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (ψ : Chart) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source)
    (hinv : (fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)).IsInvertible) :
    ‖fderiv ℝ (fun x : Fibre ↦ (chartFibreFDeriv ((S.undoHamiltonian A hω).coordinateTube ψ)
        z x).inverse) 0‖ ≤
      ‖(fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)).inverse‖ ^ 2 *
        ‖fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) (actualParam G axes u T z, 0)‖ := by
  let p := actualParam G axes u T z
  have hO := isOpen_chartFamilyDomain G φ ψ
  have hb := actualParam_mem_domain G φ axes u T ψ hψ
  have hfun : (fun v : Fibre ↦ (S.undoHamiltonian A hω).coordinateTube ψ (z, v)) =
      fun v ↦ chartFamily G φ ψ (p, v) :=
    funext fun v ↦ coordinateTube_undoHamiltonian_eq_chartFamily G φ axes u T hH S hK ψ hz v
  have hcont : Continuous (fun x : Fibre ↦ (p, x)) := continuous_const.prodMk continuous_id
  have hev : (fun x : Fibre ↦ (chartFibreFDeriv ((S.undoHamiltonian A hω).coordinateTube ψ)
      z x).inverse) =ᶠ[𝓝 0] fun x ↦ (fiberDerivative (chartFamily G φ ψ) (p, x)).inverse := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hb)] with x hx
    have hd : DifferentiableAt ℝ (chartFamily G φ ψ) (p, x) :=
      ((contDiffOn_chartFamily G φ ψ).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hF : HasFDerivAt (fun v : Fibre ↦ chartFamily G φ ψ (p, v))
        (fiberDerivative (chartFamily G φ ψ) (p, x)) x :=
      hasFDerivAt_fiberDerivative (chartFamily G φ ψ) (p := (p, x)) hd
    change (fderiv ℝ (fun v : Fibre ↦ (S.undoHamiltonian A hω).coordinateTube ψ (z, v)) x).inverse =
      _
    rw [hfun, hF.fderiv]
  rw [hev.fderiv_eq]
  have hV : DifferentiableAt ℝ (fiberDerivative (chartFamily G φ ψ)) (p, 0) :=
    ((contDiffOn_fiberDerivative_chartFamily G φ ψ).contDiffAt (hO.mem_nhds hb)).differentiableAt
      (by simp)
  have hVx : HasFDerivAt (fun x : Fibre ↦ fiberDerivative (chartFamily G φ ψ) (p, x))
      (fiberDerivative (fiberDerivative (chartFamily G φ ψ)) (p, 0)) 0 :=
    hasFDerivAt_fiberDerivative (fiberDerivative (chartFamily G φ ψ)) (p := (p, (0 : Fibre))) hV
  refine (norm_fderiv_inverse_le hVx.differentiableAt hinv).trans ?_
  rw [hVx.fderiv]
  exact mul_le_mul_of_nonneg_left (norm_comp_inr_le _) (by positivity)

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
