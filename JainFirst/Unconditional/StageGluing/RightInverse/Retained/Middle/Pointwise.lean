module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Small
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Round
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Defect
public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.Main
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-!
# Middle comparison (package C2), part 7: pointwise estimates on the middle patch

For one compatible core with a coefficient section (as retained by a restored preglue), at a point
of the strip whose raw straightened position is within `η₀` of the centre:

* `mem_source_of_close`: the straightened core is in the chart source;
* `chart_core_bounds`: the chart value `w = ψ ∘ core` and its derivative are bounded by the
  constant of `exists_middleBounds` times the distance and the derivative of the raw position;
* `transition_bounds`: invertibility and bounds of the rotation chart field `K`, its inverse, their
  derivatives, and of the readback correction coefficient (`exists_middleBounds`, `Tube.lean`);
* `chartField_maps_planes`: `K` maps the moving planes onto the neck model planes, and `K⁻¹` back;
* `centrePrincipal_eq_model`: at a round point the principal part at the centre is the constant
  model structure.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false


theorem mem_source_of_close {E : Type} [Fintype E] [DecidableEq E] (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {c : Dart E → UnitSphere}
    {η₀ : ℝ} (hRaw : ∀ p : Dart E → Fin 3 → ℝ, ‖p - rawPoint c‖ ≤ η₀ → p ∈ rawChartDomain ψ)
    (y : Dart E → UnitSphere) (hy : ‖rawPoint y - rawPoint c‖ ≤ η₀) : y ∈ ψ.source := by
  have h := hRaw _ hy
  change rawAmbient (rawPoint y) ∈ _ ∧
    sphereProductNormalize (Dart E) (rawAmbient (rawPoint y)) ∈ ψ.source at h
  rw [rawPoint_eq, rawAmbient_raw, sphereProductNormalize_inclusion] at h
  exact h.2

theorem contDiffOn_rawOf {E : Type} [Fintype E] [DecidableEq E]
    (y : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap y) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (rawOf y) Floer.closedStrip := by
  apply contDiffOn_pi.2
  intro d
  exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn hy).contDiffOn

/-- **The chart value of the core and its derivative.** -/
theorem chart_core_bounds {E : Type} [Fintype E] [DecidableEq E] (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {c : Dart E → UnitSphere}
    (hc0 : ψ c = 0) {η₀ B : ℝ}
    (hRaw : ∀ p : Dart E → Fin 3 → ℝ, ‖p - rawPoint c‖ ≤ η₀ →
      p ∈ rawChartDomain ψ ∧ ‖fderiv ℝ (rawChart ψ) p‖ ≤ B)
    (y : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap y) Floer.closedStrip)
    {z : ℝ × ℝ} (hzc : ‖rawOf y z - rawPoint c‖ ≤ η₀) :
    ‖ψ (stripMap y z)‖ ≤ B * ‖rawOf y z - rawPoint c‖ ∧
      (z ∈ Floer.openStrip →
        ‖fderiv ℝ (fun z' ↦ ψ (stripMap y z')) z‖ ≤ B * ‖fderiv ℝ (rawOf y) z‖) := by
  have hfun : (fun z' ↦ ψ (stripMap y z')) = rawChart ψ ∘ rawOf y := by
    funext z'
    exact (rawChart_raw ψ (stripMap y z')).symm
  have hdiff : ∀ p ∈ closedBall (rawPoint c) η₀, DifferentiableAt ℝ (rawChart ψ) p := by
    intro p hp
    exact ((contDiffOn_rawChart ψ).contDiffAt ((isOpen_rawChartDomain ψ).mem_nhds
      (hRaw p (mem_closedBall_iff_norm.1 hp)).1)).differentiableAt (by simp)
  have hη₀ : 0 ≤ η₀ := (norm_nonneg _).trans hzc
  refine ⟨?_, fun hz ↦ ?_⟩
  · have h := (convex_closedBall (rawPoint c) η₀).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun p hp ↦ (hRaw p (mem_closedBall_iff_norm.1 hp)).2) (mem_closedBall_self hη₀)
      (mem_closedBall_iff_norm.2 hzc)
    have hval : rawChart ψ (rawOf y z) = ψ (stripMap y z) := rawChart_raw ψ (stripMap y z)
    rw [hval, rawChart_rawPoint, hc0, sub_zero] at h
    exact h
  · have hp := hdiff _ (mem_closedBall_iff_norm.2 hzc)
    have hr : DifferentiableAt ℝ (rawOf y) z :=
      ((contDiffOn_rawOf y hy).contDiffAt (closedStrip_mem_nhds_of_open hz)).differentiableAt
        (by simp)
    rw [hfun, fderiv_comp z hp hr]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hRaw _ hzc).2 (norm_nonneg _))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Bounds of the transition at an interior point.** -/
theorem transition_bounds (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {c : Dart E → UnitSphere} {η₀ B Λ : ℝ} (hB : 0 ≤ B)
    (hClass : ∀ q ∈ frameClass (E := E) Λ, ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀ →
      ((q.1.1, q.2), (0 : (Dart E → EuclideanSpace ℝ (Fin 2)))) ∈ chartFamilyDomain G φ ψ ∧
      ‖fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)‖ ≤ B ∧
      ‖fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) ((q.1.1, q.2), 0)‖ ≤ B ∧
      (fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)).IsInvertible ∧
      ‖(fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)).inverse‖ ≤ B)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes))
    {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))} {δ : ℝ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CoefficientSection G φ axes u T A δ) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (hbg : ‖C.background z‖ ≤ Λ) (hzc : ‖rawOf (u.straightened axes) z - rawPoint c‖ ≤ η₀)
    (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    (mixedStageCompatibleCoreRotationChartField G axes u T ψ z).IsInvertible ∧
    ‖mixedStageCompatibleCoreRotationChartField G axes u T ψ z‖ ≤ B ∧
    ‖(mixedStageCompatibleCoreRotationChartField G axes u T ψ z).inverse‖ ≤ B ∧
    ‖fderiv ℝ (mixedStageCompatibleCoreRotationChartField G axes u T ψ) z‖ ≤ B * (2 * Λ) ∧
    ‖fderiv ℝ (fun z' ↦ (mixedStageCompatibleCoreRotationChartField G axes u T ψ z').inverse) z‖ ≤
      B ^ 2 * (B * (2 * Λ)) ∧
    ‖fderiv ℝ (fun x : (Dart E → EuclideanSpace ℝ (Fin 2)) ↦ (chartFibreFDeriv ((C.tube.undoHamiltonian A (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E)))).coordinateTube ψ)
        z x).inverse) 0‖ ≤ B ^ 2 * B := by
  have hzS := Ioo_subset_Icc_self hz
  have hbgeq := C.background_eq z hzS
  have hmem := background_mem_frameClass G φ u T C hzS hbg
  rw [hbgeq] at hmem hbg
  have hzc' : ‖(mixedStageCompatibleCoreSpatialJetAt G axes u T z, coreDirection G axes u).1.1.2.1 -
      rawPoint c‖ ≤ η₀ := by
    rw [show (mixedStageCompatibleCoreSpatialJetAt G axes u T z, coreDirection G axes u).1.1.2.1 =
      (actualParam G axes u T z).1.2.1 from rfl, actualParam_raw]
    exact hzc
  obtain ⟨-, hV, hDV, hinv, hinvB⟩ := hClass _ hmem hzc'
  have hV' : ‖fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)‖ ≤ B := hV
  have hDV' : ‖fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) (actualParam G axes u T z, 0)‖ ≤ B :=
    hDV
  have hinv' : (fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)).IsInvertible :=
    hinv
  have hinvB' : ‖(fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z, 0)).inverse‖ ≤ B :=
    hinvB
  have hK := rotationChartField_eq_fiberDerivative G φ axes u T hH C.tube C.compactTube_eq ψ hz hψ
  have hDK : ‖fderiv ℝ (mixedStageCompatibleCoreRotationChartField G axes u T ψ) z‖ ≤
      B * (2 * Λ) :=
    (norm_fderiv_rotationChartField_le G φ axes u T hH C.tube C.compactTube_eq ψ hz hψ).trans
      (mul_le_mul hDV' (by linarith) (by positivity) hB)
  have hKinv : (mixedStageCompatibleCoreRotationChartField G axes u T ψ z).IsInvertible := by
    rw [hK]
    exact hinv'
  have hKd : DifferentiableAt ℝ (mixedStageCompatibleCoreRotationChartField G axes u T ψ) z := by
    have hev := rotationChartField_eventuallyEq G φ axes u T hH C.tube C.compactTube_eq ψ hz hψ
    have hd : DifferentiableAt ℝ
        (fun z' ↦ fiberDerivative (chartFamily G φ ψ) (actualParam G axes u T z', 0)) z := by
      have hg : DifferentiableAt ℝ (fun z' ↦ (actualParam G axes u T z', (0 : (Dart E → EuclideanSpace ℝ (Fin 2))))) z :=
        ((differentiableAt_featureMap G axes u T hz).prodMk (differentiableAt_const _)).prodMk
          (differentiableAt_const _)
      exact (((contDiffOn_fiberDerivative_chartFamily G φ ψ).contDiffAt
        ((isOpen_chartFamilyDomain G φ ψ).mem_nhds
          (actualParam_mem_domain G φ axes u T ψ hψ))).differentiableAt (by simp)).comp z hg
    exact hd.congr_of_eventuallyEq hev
  refine ⟨hKinv, by rw [hK]; exact hV', by rw [hK]; exact hinvB', hDK, ?_, ?_⟩
  · refine (norm_fderiv_inverse_le hKd hKinv).trans ?_
    rw [hK]
    gcongr
  · exact (norm_fderiv_inverse_chartFibreFDeriv_le G φ axes u T hH C.tube C.compactTube_eq ψ hzS
      hψ hinv').trans (by gcongr)

/-- **Planes.** The rotation chart field maps the moving trace planes onto the neck model planes
and its inverse maps them back. -/
theorem chartField_maps_planes (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {Q₀ Q₁ : Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow (mixedStageRoundData axes) 0 1 ⁻¹' edgeStage stage) Q₁)
    (side : Bool) (s : ℝ)
    (hψ : stripMap (u.straightened axes) (s, if side then 1 else 0) ∈ ψ.source) :
    MapsTo (mixedStageCompatibleCoreRotationChartField G axes u T ψ (s, if side then 1 else 0))
        (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s)
        ((if side then Q₁ else Q₀ : Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))) :
          Set (Dart E → EuclideanSpace ℝ (Fin 2))) ∧
      MapsTo (mixedStageCompatibleCoreRotationChartField G axes u T ψ
          (s, if side then 1 else 0)).inverse
        ((if side then Q₁ else Q₀ : Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))) :
          Set (Dart E → EuclideanSpace ℝ (Fin 2)))
        (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s) := by
  have hmap : (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s).map
      (mixedStageCompatibleCoreRotationChartField G axes u T ψ
        (s, if side then 1 else 0)).toLinearMap = if side then Q₁ else Q₀ := by
    cases side
    · have hParam : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
      have hq : (u.straightened axes) (stripParameter s, chordStart) ∈ ψ.source := by
        have h : stripMap (u.straightened axes) (s, 0) ∈ ψ.source := hψ
        simpa only [stripMap, hParam] using h
      change (mixedStageCompatibleCoreSpatialPlanes G φ axes u T false s).map
        (mixedStageCompatibleCoreRotationChartTransition G axes u ψ
          (mixedStageCompatibleCoreRotationChartParameter G axes u T
            (stripParameter s, chordParameter 0))).toLinearMap = Q₀
      rw [hParam]
      exact mixedStageCompatibleCoreRotationChartTransition_maps_planes G φ axes u T ψ h₀ h₁ false s hq
    · have hParam : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
      have hq : (u.straightened axes) (stripParameter s, chordFinish) ∈ ψ.source := by
        have h : stripMap (u.straightened axes) (s, 1) ∈ ψ.source := hψ
        simpa only [stripMap, hParam] using h
      change (mixedStageCompatibleCoreSpatialPlanes G φ axes u T true s).map
        (mixedStageCompatibleCoreRotationChartTransition G axes u ψ
          (mixedStageCompatibleCoreRotationChartParameter G axes u T
            (stripParameter s, chordParameter 1))).toLinearMap = Q₁
      rw [hParam]
      exact mixedStageCompatibleCoreRotationChartTransition_maps_planes G φ axes u T ψ h₀ h₁ true s hq
  have hInv := mixedStageCompatibleCoreRotationChartField_inverse G axes u T ψ hψ
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · change (mixedStageCompatibleCoreRotationChartField G axes u T ψ (s, if side then 1 else 0)) a ∈
      (if side then Q₁ else Q₀ : Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    rw [← hmap]
    exact Submodule.mem_map.2 ⟨a, ha, rfl⟩
  · have ha2 : a ∈ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s).map
        (mixedStageCompatibleCoreRotationChartField G axes u T ψ
          (s, if side then 1 else 0)).toLinearMap := by
      rw [hmap]
      exact ha
    obtain ⟨a', ha', hEq⟩ := Submodule.mem_map.1 ha2
    have hEq' : mixedStageCompatibleCoreRotationChartField G axes u T ψ
        (s, if side then 1 else 0) a' = a := hEq
    rw [← hEq', hInv.1 a']
    exact ha'

/-- **The principal part at the centre** of a coefficient section is the constant model structure
wherever the stage structure is round at the centre. -/
theorem centrePrincipal_eq_model (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))} {δ : ℝ}
    (C : CoefficientSection G φ axes u T A δ) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hRound : A.complexStructure.tangentEndomorphism (z.2, C.tube.tube (z, 0)) =
      (potentialProductStructure (Dart E)).toEndomorphism (C.tube.tube (z, 0))) :
    mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure (C.background z, 0) =
      StripProductTransport.modelStructure (u := u.straightened axes) := by
  let q : ChordInterval × ChordInterval := (stripParameter z.1, chordParameter z.2)
  have hCentre : C.tube.tube (z, 0) = u.map q := by
    rw [← C.tube.compactTube_pullback, C.compactTube_eq, mixedStageCompatibleCoreSpatialCompactTube_zero]
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hRound' : A.complexStructure.tangentEndomorphism (((q.2 : ChordInterval) : ℝ), u.map q) =
      (potentialProductStructure (Dart E)).toEndomorphism (u.map q) := by
    change A.complexStructure.tangentEndomorphism
      (((chordParameter z.2 : ChordInterval) : ℝ), u.map q) = _
    rw [ht, ← hCentre]
    exact hRound
  rw [C.background_eq z hz]
  have h1 := mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet G φ axes u T A q
    (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) Floer.closedStrip z (1, 0))
    (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes u T) Floer.closedStrip z (0, 1))
  rw [mixedStageCompatibleCoreSpatialCompactCentreComplex_of_round G axes u T A q hRound',
    mixedStageCompatibleCoreSpatialReferenceComplex_matrix] at h1
  exact h1

/-- The centre of the tube, flowed back, is the chart tube over the chart value of the straightened
core. -/
theorem tube_zero_eq_chordFlowChartTube (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))} {δ : ℝ}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CoefficientSection G φ axes u T A δ) (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞) {z : ℝ × ℝ}
    (hz : z ∈ Floer.closedStrip) (hψ : stripMap (u.straightened axes) z ∈ ψ.source) :
    C.tube.tube (z, 0) = chordFlowChartTube (I := sphereProductModel (Dart E)) A ψ
      (z.2, ψ (stripMap (u.straightened axes) z)) := by
  let q : ChordInterval × ChordInterval := (stripParameter z.1, chordParameter z.2)
  have hCentre : C.tube.tube (z, 0) = u.map q := by
    rw [← C.tube.compactTube_pullback, C.compactTube_eq, mixedStageCompatibleCoreSpatialCompactTube_zero]
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  rw [hCentre]
  change u.map q = chordFlow A 0 z.2 (ψ.symm (ψ (stripMap (u.straightened axes) z)))
  have hl : ψ.symm (ψ (stripMap (u.straightened axes) z)) = stripMap (u.straightened axes) z :=
    ψ.left_inv hψ
  rw [hl]
  rw [mixedStageCompatibleCore_chordFlow_eq axes hH, ← ht]
  exact (MixedStageCompatibleCoreMap.straightened_forward u axes q).symm

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
