module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameChange
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameJetBound
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameTrace
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialAmbientJetBound
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialCoordinateJets
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialOffCentre

/-!
# Audit of package T1 (mixed-stage recovery, frame change, coordinate jets)

T1 has no `Prop` of its own. Every public declaration of `Frame/Spatial*.lean` depends only on the
three standard axioms. The final `example` takes **exactly the binders of `FrameConjugacy`**
(`Interfaces.lean:343`, in the same order) and produces the off-centre coordinate bound and the two
inverse frame maps: the T1 base of package T2 needs no field beyond those of `FrameConjugacy`.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery

/-- info: 'JainFirst.Unconditional.StageRegularity.norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialRecovery_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialRecovery_comp

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery_firstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery_firstJet_bound

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialFrameChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialFrameChange

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_eq_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_eq_frames

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_leftInverse

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialFrameChange_firstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialFrameChange_firstJet_bound

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_memLp

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_maps_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_maps_planes

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_centreAmbient_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_centreAmbient_deriv_bound

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain

/-- info: 'JainFirst.Unconditional.StageRegularity.fderivWithin_mixedStageCompatibleCoreSpatial_fullBoundedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.fderivWithin_mixedStageCompatibleCoreSpatial_fullBoundedValue

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_deriv_bound

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_coordinateFirstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_coordinateFirstJet_bound

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_frameChange_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_frameChange_memLp

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageOffCentre_frameMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageOffCentre_frameMaps

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The T1 base of package T2 needs only the binders of `FrameConjugacy`.** With exactly the
quantified data of `FrameConjugacy` (same order), the off-centre coordinate is smooth with bounded
derivative, and the two frame changes between `(S₀, b)` and `(C.tube, 0)` are mutually inverse
bounded fibre maps between the planes of `S₀` and the retained planes `C.planes`. -/
example : ∀ (a : D → Vec3) (A : StripData σ), A.hamiltonian = (mixedStageRoundData a).hamiltonian →
    ∀ {s : Finset E} (m₀ : MixedStageCompatibleCoreMap G s) {i o : mixedStageChord G A s}
      (u : Strip A i o) {δ : ℝ}, 0 < δ →
    ∀ (T₀ : StripProductTransport (m₀.straightened a)) (bg₀ : Point →ᵇ Jets),
      (∀ w ∈ Floer.closedStrip, bg₀ w = mixedStageCompatibleCoreSpatialJetAt G a m₀ T₀ w) →
    ∀ S₀ : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a m₀ T₀),
      S₀.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a m₀ T₀ →
    ∀ (W₀ : Set Jets) (_hW₀ : IsOpen W₀),
      W₀ ×ˢ ball (0 : Fibre) S₀.radius ⊆
        roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a m₀ →
    ∀ (_hg₀ : ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialPrincipal G φ a m₀ A.complexStructure)
        (W₀ ×ˢ ball (0 : Fibre) S₀.radius))
      (_hf₀ : ContDiffOn ℝ ∞
        (mixedStageCompatibleCoreSpatialZerothResidual G φ a m₀ A.complexStructure)
        (W₀ ×ˢ ball (0 : Fibre) S₀.radius)),
      bg₀ ∈ boundedCompositionDomain W₀ →
    ∀ b ∈ S₀.core, S₀.map b = u.map →
    ∀ C : CompletedPhysicalSection G φ a u δ,
      (ContDiffOn ℝ ∞ (S₀.fullBoundedValue b) Floer.closedStrip ∧
        ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
          ‖fderivWithin ℝ (S₀.fullBoundedValue b) Floer.closedStrip z‖ ≤ K) ∧
      ∃ forward : StripFibreMap (mixedStageCompatibleCoreSpatialPlanes G φ a m₀ T₀) C.planes,
      ∃ reverse : StripFibreMap C.planes (mixedStageCompatibleCoreSpatialPlanes G φ a m₀ T₀),
        forward.toFun = mixedStageCompatibleCoreSpatialFrameChange G φ a m₀ (core u) T₀ C.frame
          (S₀.fullBoundedValue b) (C.tube.fullBoundedValue 0) ∧
        reverse.toFun = mixedStageCompatibleCoreSpatialFrameChange G φ a (core u) m₀ C.frame T₀
          (C.tube.fullBoundedValue 0) (S₀.fullBoundedValue b) ∧
        (∀ z ∈ Floer.closedStrip, ∀ x, reverse.toFun z (forward.toFun z x) = x) ∧
        (∀ z ∈ Floer.closedStrip, ∀ x, forward.toFun z (reverse.toFun z x) = x) := by
  intro a A _ s m₀ i o u δ _ T₀ bg₀ hbg₀ S₀ hS₀ W₀ _ hDom₀ _ _ hBg₀ b hb hMap C
  exact ⟨mixedStageOffCentre_coordinateFirstJet_bound G φ a m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀ hDom₀ hBg₀
      b hb hMap C,
    exists_mixedStageOffCentre_frameMaps G φ a m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀ hDom₀ hBg₀ b hb hMap C⟩

end JainFirst.Unconditional.StageRegularity
