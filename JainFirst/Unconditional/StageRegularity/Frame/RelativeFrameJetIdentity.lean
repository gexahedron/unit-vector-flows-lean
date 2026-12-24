module

public import JainFirst.Unconditional.StageRegularity.Frame.SpatialOffCentre
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The geometric jet identity of the off-centre frame change (package T2)

Mixed-stage analogue of `RoundGraphRelativeFrameJetIdentity.lean` (second model
`TrineSpatialOffCenterFrameJetIdentity.lean`).

* `mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair`: in a tube with the
  canonical compact tube of a compatible core `m`, the first jet of the finite coefficients
  (principal and zeroth residual of a datum `B` with the height vector field of the axes), read at
  the true background jet, is the native shifted first jet of `B` in that tube.
* `mixedStageOffCentre_frameChange_geometricJet`: in exactly the data of `FrameConjugacy`
  (`Interfaces.lean:343`), the frame change `M` from the off-centre state `b` of `S₀` to the centre
  `0` of the retained tube `C.tube` intertwines the two geometric first-jet symbols at every point
  of the open strip and for every raw jet slot. The height input is
  `mixedStageCompatibleCore_chordVectorField axes hH`; the zero residual at both states is the
  equation of the strip `u`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Coefficient first jet = native shifted first jet.** In a tube `S` with the canonical compact
tube of a compatible core `m` and a transport `T`, for a datum `B` whose chord vector field is the
height field of the axes, the first jet of the finite principal and zeroth-residual coefficients of
`B`, read at the true background jet, is the native shifted first jet of `B` in `S`. -/
theorem mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes)) {δ : ℝ}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (B : StripData (sphereProductForm (Dart E)))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (hHeight : chordVectorField B =
      fun _ ↦ (sphereProductForm (Dart E)).hamiltonianVectorField (sphereProductHeight axes))
    (ξ : (ℝ × ℝ) → (Dart E → EuclideanSpace ℝ (Fin 2))) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (hx : ξ z ∈ ball 0 S.radius)
    (hd : (mixedStageCompatibleCoreSpatialFeatureMap G axes m T z, ξ z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m)
    (j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2))) :
    spatialCoefficientFirstJet
        (mixedStageCompatibleCoreSpatialPrincipal G φ axes m B.complexStructure)
        (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m B.complexStructure)
        (mixedStageCompatibleCoreSpatialJetAt G axes m T z) (ξ z)
        (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) j = S.shiftedPairFirstJet B ξ z j := by
  let q := mixedStageCompatibleCoreSpatialJetAt G axes m T z
  let U := roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m
  have hU : IsOpen U :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m).preimage
    (contDiff_roundGraphSpatialPrimary (E := E) (n := ∞)).continuous
  have hq : (q, ξ z) ∈ U := hd
  have hG := (((contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes m B.complexStructure)
      _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hF₀ := (((contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes m
      B.complexStructure) _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hag : DifferentiableAt ℝ (fun x : (Dart E → EuclideanSpace ℝ (Fin 2)) ↦ (q, x)) (ξ z) :=
    ((hasFDerivAt_const q (ξ z)).prodMk (hasFDerivAt_id (ξ z))).differentiableAt
  have hF : DifferentiableAt ℝ (fun x : (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes m B.complexStructure (q, x)) (ξ z) :=
    hF₀.comp (ξ z) hag
  have hNear : ∀ᶠ x : (Dart E → EuclideanSpace ℝ (Fin 2)) in 𝓝 (ξ z),
      (mixedStageCompatibleCoreSpatialFeatureMap G axes m T z, x) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m).mem_nhds hd)
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hPG : (fun x : (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
      mixedStageCompatibleCoreSpatialPrincipal G φ axes m B.complexStructure (q, x)) =ᶠ[𝓝 (ξ z)]
        S.pairPrincipalInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes m T S hTube B z hzC x hxb hxd
  have hPF : (fun x : (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes m B.complexStructure (q, x))
        =ᶠ[𝓝 (ξ z)] S.pairZerothResidualInFrame B z := by
    filter_upwards [isOpen_ball.mem_nhds hx, hNear] with x hxb hxd
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes m T S hTube B hHeight z hz
      x hxb hxd
  exact S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet B ξ z _ _ q hG hF hPG hPF j

/-- **Off-centre geometric jet identity.** In exactly the data of `FrameConjugacy` (plus nothing),
the frame change `M` from the off-centre state `b` of `S₀` (core `m₀`, transport `T₀`) to the centre
`0` of the retained tube `C.tube` (core of `u`, frame `C.frame`) intertwines the two geometric
first-jet symbols of the coefficients of `A` at every point of the open strip and for every raw
variation slot: the new symbol, read at the retained background and the centre, applied to the
product-rule jet of `M`, is `M` applied to the old symbol at `(bg₀, b)`. -/
theorem mixedStageOffCentre_frameChange_geometricJet
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {A : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {stage : Finset E} (m₀ : MixedStageCompatibleCoreMap G stage)
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (T₀ : StripProductTransport (m₀.straightened axes))
    (bg₀ : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hbg₀ : ∀ w ∈ Floer.closedStrip, bg₀ w = mixedStageCompatibleCoreSpatialJetAt G axes m₀ T₀ w)
    (S₀ : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀))
    (hS₀ : S₀.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T₀)
    (W₀ : Set (RoundGraphSpatialJetFeatures E))
    (hDom₀ : W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S₀.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m₀)
    (hBg₀ : bg₀ ∈ boundedCompositionDomain W₀)
    (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) 4)
    (hb : b ∈ S₀.core) (hMap : S₀.map b = u.map)
    (C : CompletedPhysicalSection G φ axes u δ)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip)
    (j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2))) :
    spatialCoefficientFirstJet
        (mixedStageCompatibleCoreSpatialPrincipal G φ axes
          (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
        (mixedStageCompatibleCoreSpatialZerothResidual G φ axes
          (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
        (C.background z) 0 0
        (stripFibreJetField (mixedStageCompatibleCoreSpatialFrameChange G φ axes m₀
          (MixedStageCompatibleCoreMap.ofStrip G u) T₀ C.frame (S₀.fullBoundedValue b)
          (C.tube.fullBoundedValue 0)) z j) =
      mixedStageCompatibleCoreSpatialFrameChange G φ axes m₀
          (MixedStageCompatibleCoreMap.ofStrip G u) T₀ C.frame
          (S₀.fullBoundedValue b) (C.tube.fullBoundedValue 0) z
        (spatialCoefficientFirstJet
          (mixedStageCompatibleCoreSpatialPrincipal G φ axes m₀ A.complexStructure)
          (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m₀ A.complexStructure)
          (bg₀ z) (S₀.fullBoundedValue b z)
          (fderivWithin ℝ (S₀.fullBoundedValue b) Floer.closedStrip z (0, 1)) j) := by
  set ξ := S₀.fullBoundedValue b with hξdef
  set η := C.tube.fullBoundedValue 0 with hηdef
  set M := mixedStageCompatibleCoreSpatialFrameChange G φ axes m₀
    (MixedStageCompatibleCoreMap.ofStrip G u) T₀ C.frame ξ η with hMdef
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  obtain ⟨hDom, hDom', ⟨hSmooth, _, _⟩, _⟩ :=
    mixedStageOffCentre_frameChange_memLp G φ axes m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀ hDom₀ hBg₀ b hb
      hMap C
  have hR := S₀.core_subset_region hb
  have hR' := C.tube.zero_mem_region
  have hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue G φ axes m₀ T₀ S₀ b hb
  have hη0 : η = 0 := map_zero _
  have hη : ContDiffOn ℝ ∞ η Floer.closedStrip := by
    rw [hη0]
    exact contDiff_const.contDiffOn
  have hBall (w : Point) (_ : w ∈ Floer.closedStrip) : ξ w ∈ ball 0 S₀.radius := by
    rw [hξdef, S₀.fullBoundedValue_apply]
    exact S₀.value_ball hR _
  have hBall' (w : Point) (_ : w ∈ Floer.closedStrip) : η w ∈ ball 0 C.tube.radius := by
    rw [hηdef, C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hR' _
  have hMap' : S₀.map b = C.tube.map 0 := hMap.trans C.map_zero.symm
  have hPhysical (w : Point) (hw : w ∈ Floer.closedStrip) :
      S₀.tube (w, ξ w) = C.tube.tube (w, η w) := by
    rw [hξdef, hηdef, ← S₀.stripMap_eq_tube_fullBoundedValue hR hw,
      ← C.tube.stripMap_eq_tube_fullBoundedValue hR' hw, hMap']
  have hFrames (w : Point) (hw : w ∈ Floer.closedStrip) :
      M w = (C.tube.tube_frame w (η w) (hBall' w hw) :
          (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
        ).toContinuousLinearMap.comp
        (S₀.tube_frame w (ξ w) (hBall w hw) :
          (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
        ).symm.toContinuousLinearMap := by
    let F := Dart E → EuclideanSpace ℝ (Fin 2)
    let compose (L R : F ≃L[ℝ] F) := L.toContinuousLinearMap.comp R.symm.toContinuousLinearMap
    have h : M w = compose (C.tube.frame 0 w) (S₀.frame b w) :=
      mixedStageCompatibleCoreSpatialFrameChange_eq_frames G φ axes m₀
        (MixedStageCompatibleCoreMap.ofStrip G u) T₀ C.frame S₀ C.tube hS₀ C.compactTube_eq b 0 hR hR'
        hMap' hw (hDom' w hw)
    rw [S₀.frame_eq_tubeFrame_fullBoundedValue hR hw (hBall w hw),
      C.tube.frame_eq_tubeFrame_fullBoundedValue hR' hw (hBall' w hw)] at h
    exact h
  have hResidual : stripResidual A (S₀.map b) z = 0 := by
    rw [hMap]
    exact u.equation z hz
  have hResidual' : stripResidual A (C.tube.map 0) z = 0 := by
    rw [C.map_zero]
    exact u.equation z hz
  have hZero : S₀.shiftedPairResidual ξ A z 0 = 0 := by
    rw [hξdef, S₀.shiftedPairResidual_fullBoundedValue_zero A hb hz, hResidual, map_zero]
  have hZero' : C.tube.shiftedPairResidual η A z 0 = 0 := by
    rw [hηdef, C.tube.shiftedPairResidual_fullBoundedValue_zero A C.tube.zero_mem_core hz,
      hResidual', map_zero]
  have hSmoothAt := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt
    (by simp)
  have hInter := S₀.shiftedPairFirstJet_intertwines C.tube A ξ η
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate hξ hη hBall hBall' hPhysical M
    hz hSmoothAt hFrames hZero hZero' j
  have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
  have hOld := mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair G φ axes m₀ T₀
    S₀ A hS₀ hHeight ξ hz (hBall z hzC) (hDom z hzC) j
  have hNew := mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame C.tube A C.compactTube_eq hHeight η hz
    (hBall' z hzC) (hDom' z hzC)
    (stripFibreJetField M z j)
  rw [C.background_eq z hzC, hbg₀ z hzC, hOld, ← hInter, ← hNew]
  simp [hη0]

end JainFirst.Unconditional.StageRegularity
