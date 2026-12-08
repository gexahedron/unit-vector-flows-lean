module

public import JainFirst.Unconditional.DiscSliceCoordinates.Decay
public import JainFirst.Unconditional.DiscSliceCoordinates.Completion
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryExactBackground
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceBackground
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Pairwise.TrineSpatialWeightedCoverage

/-!
# First-jet decay of the same original inverse coordinates

The uniformly selected coordinate field need not be given by a single
finite-feature inverse on its whole domain. At each fixed face and scale,
the actual old compact-feature inverse works on sufficiently late tails.
Original tube injectivity identifies those local coordinates with the
supplied field. This transfers end decay without changing that field,
the tube, the retained weight, or the completed source.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeBaseStage OrdinaryStage SelectedWeight DiscNonlinear NativeDiscFacePreglue
open StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ rate : ℝ}

local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- Every field recovering the original same-ended strip in its original
ordinary tube has the required weighted first-jet decay. The original
packet supplies the empty-stage case as well. -/
theorem ordinary_coordinate_firstJet_decay
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) (w : Strip (P.data s) c.1 c.1)
    (ξ : Point → OF)
    (hξBall : ∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : OF)
      (W.ordinaryMeasured s c node ε hε).native.tube.radius)
    (hξTube : ∀ z ∈ Floer.closedStrip,
      (W.ordinaryMeasured s c node ε hε).native.tube.tube (z, ξ z) = stripMap w.map z) :
    ∃ γ > δ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
        ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
          fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
            C * Real.exp (-(γ * |z.1|)) := by
  let A := retainedNativeDiscAxes G φ axes εL s
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let T := ((W.ordinary s).frames c).transport node ε hε
  let S := (W.ordinaryMeasured s c node ε hε).native.tube
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T
  let κ := mixedStageCompatibleCoreSpatialFeatures G A m T
  let d : Point → (Dart E → Vec3) := fun z ↦
    sphereProductInclusion (Dart E) (stripMap w.map z) -
      sphereProductInclusion (Dart E) (stripMap m.map z)
  have hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ A m T :=
    ((W.ordinary s).rows c node ε hε).property.2.2.1
  obtain ⟨bg, _, hbg⟩ := exists_ordinaryDisc_native_background
    (retainedNativeDiscAxes_hamiltonian hw c.1) c.2.2 node hε T
  obtain ⟨ρ, O, Q, hρ, hO, hRange, hQ, hZero, hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ A m T S.radius_pos
  obtain ⟨γ, hγ, C, R, hC, _, hDecay⟩ :=
    ordinary_preglue_difference_decay hw hPacket s c node ε hε w
  have hd : ContDiffOn ℝ ∞ d Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn w.smooth).contDiffOn.sub
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn m.smooth).contDiffOn
  refine ⟨γ, hγ, ?_⟩
  apply coordinate_firstJet_decay_of_compact_readback S w.map ξ hξBall hξTube
    hO (isCompact_range κ.continuous) hRange hρ
    (show 0 ≤ 2 * ‖bg‖ by positivity) Q hQ χ d
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G A m T) hd
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2))
    (fun z hz ↦ norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le
      G A m T bg hbg hz)
    (fun z _ ↦ hZero (stripParameter z.1, chordParameter z.2))
    ?_ (hw.1.trans hγ) hC hDecay
  intro z hz hNear
  obtain ⟨hBall, hMap⟩ :=
    hRecover (stripParameter z.1, chordParameter z.2) (stripMap w.map z) hNear
  refine ⟨hBall, ?_⟩
  rw [← S.compactTube_pullback, hTube]
  exact hMap

/-- The local-S version uses the same original packet, original frame,
and the actual full preglue at the supplied marked disc and scale. -/
theorem trine_coordinate_firstJet_decay
    (W : RetainedJointOriginalDiscW P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (j : RetainedOriginalTrineDiscCarrier F aL)
    (node ε : ℝ) (hε : 0 < ε) (w : Strip (F.data aL) j.1 j.1)
    (ξ : Point → TrineArcFibre)
    (hξBall : ∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : TrineArcFibre)
      (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube.radius)
    (hξTube : ∀ z ∈ Floer.closedStrip,
      (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube.tube (z, ξ z) = stripMap w.map z) :
    ∃ γ > δ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
        ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
          fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
            C * Real.exp (-(γ * |z.1|)) := by
  let f := TrineFace.preglue j.2.2 node hε
  let T := (W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε
  let S := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube
  let χ := trineSpatialResidualFeatureMap f T
  let κ := trineSpatialFeatures f T
  let d : Point → (Fin 3 → Vec3) := fun z ↦
    trineSpatialInclusion (stripMap w.map z) - trineSpatialInclusion (stripMap f z)
  have hTube : S.compactTube = trineSpatialCompactTube f T :=
    (W.trine j.1 j.2.1 j.2.2 node ε hε).property.2.2.1
  obtain ⟨bg, hbg, _⟩ := exists_completedTrineFaceJetBackground
    P.local_pos P.local_lt_pi j.2.2 node hε T
  obtain ⟨ρ, O, Q, hρ, hO, hRange, hQ, hZero, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates f T S.radius_pos
  obtain ⟨γ, hγ, C, R, hC, _, hDecay⟩ :=
    trine_preglue_difference_decay hPacket j node ε hε w
  have hδ : 0 < δ := (TrineFace.originalEnd (x := j.1) hPacket).1
  have hd : ContDiffOn ℝ ∞ d Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn w.smooth).contDiffOn.sub
      (contMDiff_trineSpatialInclusion.comp_contMDiffOn
        (TrineFace.preglue_smooth j.2.2 node hε)).contDiffOn
  refine ⟨γ, hγ, ?_⟩
  apply coordinate_firstJet_decay_of_compact_readback S w.map ξ hξBall hξTube
    hO (isCompact_range κ.continuous) hRange hρ
    (show 0 ≤ 2 * ‖bg‖ by positivity) Q hQ χ d
    (contDiffOn_trineSpatialResidualFeatureMap f T (TrineFace.preglue_smooth j.2.2 node hε)) hd
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2))
    (fun z hz ↦ norm_fderivWithin_trineSpatialResidualFeatureMap_le f T bg hbg hz)
    (fun z _ ↦ hZero (stripParameter z.1, chordParameter z.2))
    ?_ (hδ.trans hγ) hC hDecay
  intro z hz hNear
  obtain ⟨hBall, hMap⟩ :=
    hRecover (stripParameter z.1, chordParameter z.2) (stripMap w.map z) hNear
  refine ⟨hBall, ?_⟩
  rw [← S.compactTube_pullback, hTube]
  exact hMap

end JainFirst.Unconditional.DiscSliceCoordinates
