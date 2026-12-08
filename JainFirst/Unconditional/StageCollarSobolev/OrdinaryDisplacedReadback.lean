module

public import JainFirst.Pairwise.OrdinaryStagePreglueSection
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-! Recover smoothness of the very same completed displacement from
the genuine physical corrected strip in its retained ordinary stage tube.
The physical map is not re-centered and the proof includes both traces. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise
open JainFirst.Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))
  {δ : ℝ} {D : StripData (sphereProductForm (Dart E))}

local notation "Ix" => sphereProductModel (Dart E)
local notation "Pt" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Plans" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T
local notation "hphys" => mixedStageCompatibleCoreSpatialAmbient G φ axes m
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem ordinary_actual_displaced_domain (C : CoefficientSection G φ axes m T D δ)
    {b : StripW1p δ Plans 4} (hb : b ∈ C.tube.region) {q : Point} (_hq : q ∈ closedStrip) :
    (χ q, C.tube.fullBoundedValue b q) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m := by
  let x := C.tube.fullBoundedValue b q
  have hx : x ∈ ball 0 C.tube.radius := by
    change C.tube.fullBoundedValue b q ∈ _
    rw [C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hb (closedStripValuePoint q)
  change Injective (fiberDerivative hphys (χ q,x)) ∧ hphys (χ q,x) ∈ sphereProductAmbientOpen (Dart E)
  refine ⟨?_, ?_⟩
  · intro v w h
    change fiberDerivative hphys (χ q,x) v = fiberDerivative hphys (χ q,x) w at h
    simp only [mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T C.tube C.compactTube_eq q x hx] at h
    exact (C.tube.tube_frame q x hx).symm.injective
      (injective_sphereProductInclusion_mfderiv (C.tube.tube (q,x)) h)
  ·
    rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T C.tube C.compactTube_eq q x]
    exact sphereProductInclusion_mem_ambientOpen (Dart E) _

/-- Smoothness up to the two original boundary edges of the *actual*
displacement in the original weighted source. The raw jet readback
then follows by the original completed-strip derivative theorem. -/
theorem ordinary_actual_displaced_smooth (C : CoefficientSection G φ axes m T D δ)
    {b : StripW1p δ Plans 4} (hb : b ∈ C.tube.region)
    (hs : ContMDiffOn 𝓘(ℝ,Point) Ix ∞ (stripMap (C.tube.map b)) closedStrip) :
    ContDiffOn ℝ ∞ (C.tube.fullBoundedValue b : Point → Fibre) closedStrip := by
  let x : Point → Fibre := C.tube.fullBoundedValue b
  let y : Point → Ambient := sphereProductInclusion (Dart E) ∘ stripMap (C.tube.map b)
  have hy : ContDiffOn ℝ ∞ y closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hs).contDiffOn
  have he : EqOn y (fun q ↦ hphys (χ q,x q)) closedStrip := by
    intro q hq
    change sphereProductInclusion (Dart E) (stripMap (C.tube.map b) q) = hphys (χ q,x q)
    rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T C.tube C.compactTube_eq q (x q)]
    apply congrArg (sphereProductInclusion (Dart E))
    change stripMap (C.tube.map b) q = C.tube.tube (q, C.tube.fullBoundedValue b q)
    rw [C.tube.stripMap_eq_tube hb hq, C.tube.fullBoundedValue_apply]
    exact congrArg (fun z : ClosedStripDomain ↦ C.tube.tube (q, C.tube.value b z))
      (Subtype.ext (closedStripValuePoint_coe hq)).symm
  intro q hq
  have hdom := ordinary_actual_displaced_domain G φ axes m T C hb hq
  exact contDiffWithinAt_of_parametricImage
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m) hq
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T q hq)
    (C.tube.fullBoundedValue b).continuous.continuousWithinAt (hy q hq) he
    (mixedStageCompatibleCoreSpatialRead G φ axes m (χ q,x q)) (by
      intro v
      simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        using mixedStageCompatibleCoreSpatialRead_apply G φ axes m _ hdom v)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinary_actual_displaced_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinary_actual_displaced_smooth
