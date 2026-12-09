module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain

/-!
# Actual bounds for fixed moving continuation feature jets

The feature map retains the full original ambient position, including the
planar coordinate, and the same certified sphere transports. The ambient
first-jet bound therefore supplies every sphere derivative needed by the
certified transport theorem, while retaining the planar derivative for the
eventual physical gauge readout.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Rot" => (Bool ⊕ D) → M₃
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

/-- Full original ambient position together with the same sphere transport.
The planar coordinate is retained for the physical inverse shear readout. -/
def movingTransportFeatures (m : C(Square, Target))
    (T : StripProductTransport (sphereCoordsC m)) : C(Square, Amb × Rot) :=
  ⟨fun q ↦ (incl (m q), T.matrixMap q),
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp m.continuous).prodMk
      T.matrixMap.continuous⟩

theorem contDiffOn_movingTransportFeatures (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀)
    (T : StripProductTransport (sphereCoordsC m)) :
    ContDiffOn ℝ ∞ (stripMap (movingTransportFeatures m T)) S₀ :=
  (((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn).prodMk
    T.matrixMap_smooth

/-- The literal full ambient feature and certified transports have a common
derivative bound. Every transport estimate is derived from the supplied
physical ambient derivative bound by its actual linear sphere projection. -/
theorem exists_movingTransportFeatures_derivative_bound
    (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀)
    (hAmbient : ∃ B, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap m z)) S₀ z‖ ≤ B)
    (T : StripProductTransport (sphereCoordsC m))
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC m) i)
      (T.coords i).matrix) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (movingTransportFeatures m T)) S₀ z‖ ≤ B := by
  obtain ⟨Ba, hBa⟩ := hAmbient
  let Br := sphereProjBound D * max Ba 0
  have hBr : 0 ≤ Br := mul_nonneg (sphereProjBound_nonneg D) (le_max_right _ _)
  have hRaw (i : Bool ⊕ D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z))
        S₀ z‖ ≤ Br :=
    (norm_fderivWithin_raw_sphereCoordsC_le m hm i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBa z hz).trans (le_max_left _ _))
        (norm_nonneg _) (sphereProjBound_nonneg D))
  have hTransport (i : Bool ⊕ D) : ∃ B, 0 ≤ B ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (T.coords i).matrix) S₀ z‖ ≤ B :=
    (hCert i).exists_globalFirstJetBound (B := Br)
      (raw_sphereCoordsC_smooth m hm i) (T.coords i).smooth hBr (hRaw i)
  choose Bt hBt₀ hBt using hTransport
  let Bm := ∑ i, Bt i
  have hBm : 0 ≤ Bm := Finset.sum_nonneg fun i _ ↦ hBt₀ i
  refine ⟨max (max Ba 0) Bm, le_max_of_le_left (le_max_right _ _), fun z hz ↦ ?_⟩
  have ha : ContDiffOn ℝ ∞ (fun z ↦ incl (stripMap m z)) S₀ :=
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
  have htd : ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ z‖ ≤ Bm := by
    apply norm_fderivWithin_pi_le'
      (fun i ↦ (T.coords i).smooth.differentiableOn (by simp) z hz) hz hBm
    intro i
    exact (hBt i z hz).trans
      (Finset.single_le_sum (fun j _ ↦ hBt₀ j) (Finset.mem_univ i))
  have hts : ContDiffOn ℝ ∞ (stripMap T.matrixMap) S₀ := T.matrixMap_smooth
  have hD := ((ha.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
    (hts.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)
  change ‖fderivWithin ℝ (fun z ↦ (incl (stripMap m z), stripMap T.matrixMap z)) S₀ z‖ ≤ _
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max ((hBa z hz).trans (le_max_left _ _)) htd

/-- The full value-and-derivative jet is bounded for the same fixed moving
continuation component. No global compactness of the ambient manifold enters:
only the image of this already compactified strip is compact. -/
theorem exists_movingTransportFeatures_jet_bound
    (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀)
    (hAmbient : ∃ B, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap m z)) S₀ z‖ ≤ B)
    (T : StripProductTransport (sphereCoordsC m))
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC m) i)
      (T.coords i).matrix) :
    ∃ B, ∀ z ∈ S₀, ‖featureJet (movingTransportFeatures m T) z‖ ≤ B := by
  obtain ⟨Bd, -, hBd⟩ := exists_movingTransportFeatures_derivative_bound m hm hAmbient T hCert
  obtain ⟨Bv, hBv⟩ := (isCompact_range (movingTransportFeatures m T).continuous).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  refine ⟨max Bv Bd, fun z hz ↦ norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (hBv _ (mem_range_self (stripParameter z.1, chordParameter z.2))).trans
      (le_max_left _ _)
  · exact (hBd z hz).trans (le_max_right _ _)

end JainFirst.Unconditional.ContinuationEquationContinuity
