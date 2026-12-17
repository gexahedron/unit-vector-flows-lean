module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Frame.RelativeFrameJetIdentity
public import JainFirst.Floer.V4.PairExistence.SpatialStripFrameConjugacy
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# Frame conjugacy with the retained section (package T2)

Mixed-stage analogue of `RoundGraphRelativeCenteredRegularity.lean` (with
`RoundGraphRelativeFrameMaps.lean`), upgraded from "onto" to an actual conjugacy by continuous
linear isomorphisms.

* `mixedStageOffCentre_fderiv_conjugate`: in exactly the data of `FrameConjugacy`, the derivative
  at the off-centre state `b` of the `A`-section of the tube `S₀` and the linearization of the
  completed physical section `C` are conjugate: `C.linearization ∘ e = t ∘ D_b`, with
  `e = forward.sourceEquiv reverse …` (the weighted source map of the frame change, both
  derivative slots and the moving trace planes) and `t = forward.targetEquiv reverse …` (the
  multiplication by the frame change on `L⁴`), where `forward`, `reverse` are T1's mutually inverse
  frame maps (`exists_mixedStageOffCentre_frameMaps`). The symbol identity is
  `mixedStageOffCentre_frameChange_geometricJet`; the completed identity is the general
  `SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap`; `C.linearization` is the actual
  Fréchet derivative of the retained section at its centre (`spatialSection_hasFDerivAt_zero`).
* `frameConjugacy : FrameConjugacy G φ` (package statement of `Interfaces.lean:343`, unchanged).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection
open NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Off-centre frame conjugacy.** In exactly the data of `FrameConjugacy`: the derivative at the
off-centre state `b` of the `A`-section of `S₀` and the linearization of any completed physical
section `C` of the represented strip `u` are conjugate by continuous linear isomorphisms of the
weighted domains and of `L⁴`. -/
theorem mixedStageOffCentre_fderiv_conjugate
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {A : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {stage : Finset E} (m₀ : MixedStageCompatibleCoreMap G stage)
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ} (hδ : 0 < δ)
    (T₀ : StripProductTransport (m₀.straightened axes))
    (bg₀ : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hbg₀ : ∀ w ∈ Floer.closedStrip, bg₀ w = mixedStageCompatibleCoreSpatialJetAt G axes m₀ T₀ w)
    (S₀ : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀))
    (hS₀ : S₀.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T₀)
    (W₀ : Set (RoundGraphSpatialJetFeatures E)) (hW₀ : IsOpen W₀)
    (hDom₀ : W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S₀.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m₀)
    (hg₀ : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes m₀ A.complexStructure)
      (W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S₀.radius))
    (hf₀ : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m₀ A.complexStructure)
      (W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S₀.radius))
    (hBg₀ : bg₀ ∈ boundedCompositionDomain W₀)
    (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) 4)
    (hb : b ∈ S₀.core) (hMap : S₀.map b = u.map)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ (e : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) 4 ≃L[ℝ]
        StripW1p δ C.planes 4)
      (t : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 ≃L[ℝ]
        StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4),
      C.linearization.comp e.toContinuousLinearMap =
        t.toContinuousLinearMap.comp (fderiv ℝ (S₀.spatialSection bg₀ W₀ hW₀ _ _ hg₀ hf₀) b) := by
  obtain ⟨forward, reverse, hForward, _, hLeft, hRight⟩ :=
    exists_mixedStageOffCentre_frameMaps G φ axes m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀ hDom₀ hBg₀ b hb
      hMap C
  have hξ := contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue G φ axes m₀ T₀ S₀ b hb
  have hξi : ContDiffOn ℝ 1 (S₀.fullBoundedValue b : Point → Dart E → EuclideanSpace ℝ (Fin 2))
      Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hη0 : C.tube.fullBoundedValue
      (0 : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) 4) = 0 := map_zero _
  have hηi : ContDiffOn ℝ 1 (C.tube.fullBoundedValue
      (0 : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) 4) :
        Point → Dart E → EuclideanSpace ℝ (Fin 2)) Floer.openStrip := by
    rw [hη0]
    exact contDiff_const.contDiffOn
  have hSymbol : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
      ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
        (Dart E → EuclideanSpace ℝ (Fin 2)),
      spatialCoefficientFirstJet
          (mixedStageCompatibleCoreSpatialPrincipal G φ axes
            (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
          (mixedStageCompatibleCoreSpatialZerothResidual G φ axes
            (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
          (C.background z) (C.tube.fullBoundedValue 0 z)
          (coordinateWeakDerivative
            (0 : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
              (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) 4) z (0, 1))
          (stripFibreJetField forward.toFun z j) =
        forward.toFun z (spatialCoefficientFirstJet
          (mixedStageCompatibleCoreSpatialPrincipal G φ axes m₀ A.complexStructure)
          (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m₀ A.complexStructure)
          (bg₀ z) (S₀.fullBoundedValue b z) (coordinateWeakDerivative b z (0, 1)) j) := by
    filter_upwards [S₀.coordinateWeakDerivative_ae_fderiv hδ.le b hξi,
      C.tube.coordinateWeakDerivative_ae_fderiv hδ.le 0 hηi,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hd hd' hz
    intro j
    have hZero : coordinateWeakDerivative
        (0 : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
          (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) 4) z (0, 1) = 0 := by
      rw [hd', hη0]
      simp
    rw [hForward, hd, hZero]
    have h := mixedStageOffCentre_frameChange_geometricJet G φ axes hH m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀
      hDom₀ hBg₀ b hb hMap C hz j
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at h
    simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply] using h
  have hConj := S₀.spatialSection_fderiv_intertwines_fibreMap C.tube bg₀ W₀ hW₀
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes m₀ A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m₀ A.complexStructure) hg₀ hf₀
    C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
    C.principal_smooth C.residual_smooth hBg₀ C.background_mem
    b (S₀.core_subset_region hb) 0 C.tube.zero_mem_region forward hSymbol
  have hLeftAE : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
      ∀ x, reverse.toFun z (forward.toFun z x) = x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hLeft z (Ioo_subset_Icc_self hz)
  have hRightAE : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
      ∀ x, forward.toFun z (reverse.toFun z x) = x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hRight z (Ioo_subset_Icc_self hz)
  have hD := (C.tube.spatialSection_hasFDerivAt_zero C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure)
    C.principal_smooth C.residual_smooth C.background_mem).fderiv
  refine ⟨forward.sourceEquiv reverse hLeftAE hRightAE δ hδ.le 4,
    forward.targetEquiv reverse hLeftAE hRightAE 4, ?_⟩
  change C.linearization.comp (forward.sourceMap δ 4) =
    (forward.targetMap 4).comp (fderiv ℝ (S₀.spatialSection bg₀ W₀ hW₀ _ _ hg₀ hf₀) b)
  rw [← hConj, hD]
  rfl

/-- **Package T2: `FrameConjugacy`.** For any datum `A` with the height Hamiltonian, any tube `S₀`
on the moving planes of a compatible core of the stage (canonical compact tube, true jet background,
coefficient domain and smoothness for `A`), any state `b` of its smooth core representing the strip
`u` of `A`, and any completed physical section `C` of `u`, the derivative at `b` of the `A`-section
of `S₀` and `C.linearization` are conjugate by continuous linear isomorphisms. -/
theorem frameConjugacy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FrameConjugacy G φ := by
  intro a A hH s m₀ i o u δ hδ T₀ bg₀ hbg₀ S₀ hS₀ W₀ hW₀ hDom₀ hg₀ hf₀ hBg₀ b hb hMap C
  exact mixedStageOffCentre_fderiv_conjugate G φ a hH m₀ u hδ T₀ bg₀ hbg₀ S₀ hS₀ W₀ hW₀ hDom₀
    hg₀ hf₀ hBg₀ b hb hMap C

end JainFirst.Unconditional.StageRegularity
