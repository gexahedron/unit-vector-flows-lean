module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingExterior
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingReadout
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsFixed
public import JainFirst.Unconditional.ContinuationEquationContinuity.FrameJointSmooth
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesRawJoint

/-!
# Uniform full first jets of the actual moving core

Joint smoothness supplies the finite-window estimate for the actual physical
preglue and its literal normalized splice matrices. The two exact exterior
identities use the same fixed component strips, with endpoint translation
continuity proved from the original zero-Hamiltonian end jets. The resulting
whole-strip theorem assumes no jet continuity of a moving feature family.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Rot" => (Bool ⊕ D) → M₃
local notation "Core" => Amb × Rot
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

variable {r : ℝ}
  {hr : 0 < r}
  {W : NativeCylindricalTestWindow hr}
  {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val}
  {u : Strip P x y} (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

def negativeMovingCoreJoint (p : ℝ × Point) : Core :=
  (incl (stripMap (negativeBreakingPreglue C w u p.1) p.2), fun i ↦ jointSplicedMatrix
    (fun R ↦ sphereCoordsC (negativeBreakingPreglue C w u R)) (fun R ↦ -(R / 2))
    T.Tu T.Tw (sphereCoords (x.val chordStart)) (idRotationFamily (Bool ⊕ D)) i p)

theorem contDiffOn_negativeMovingCoreJoint (hT : NegativeMovingFormula W forward T) :
    ContDiffOn ℝ ∞ (negativeMovingCoreJoint T) (Ici T.start ×ˢ Floer.closedStrip) := by
  have hRaw := contDiffOn_negativeMovingRaw_joint C w u T.preglue_at
  have hPos := ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_negativeBreakingPreglue_joint C w u T.preglue_at)).contDiffOn
  apply hPos.prodMk
  apply contDiffOn_pi.2
  intro i
  exact contDiffOn_jointSplicedMatrix
    (fun R ↦ sphereCoordsC (negativeBreakingPreglue C w u R)) (fun R ↦ -(R / 2))
    T.Tu T.Tw (sphereCoords (x.val chordStart)) ((contDiff_id.div_const 2).neg)
    (fun i ↦ contDiffOn_pi.1 hRaw i) (fun R hR ↦ (hT R hR).neck)
    (fun R hR i ↦ (hT R hR).good i) (idRotationFamily (Bool ⊕ D)) i

theorem negativeMovingCoreJoint_eq (hT : NegativeMovingFormula W forward T)
    (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (negativeMovingCoreFeatures T R) z = negativeMovingCoreJoint T (R,z) := by
  apply Prod.ext
  · rfl
  · funext i
    change (T.field R R.property).matrix i (stripParameter z.1,chordParameter z.2) = _
    rw [(hT R R.property).matrix_eq i]
    have hJoint := jointSplicedMatrix_eq
      (a := sphereCoordsC u.map) (b := sphereCoordsC w.map)
      (fun r ↦ sphereCoordsC (negativeBreakingPreglue C w u r)) (fun r ↦ -(r / 2))
      T.Tu T.Tw (sphereCoords (x.val chordStart)) (idRotationFamily (Bool ⊕ D))
      (R := (R : ℝ)) (hT R R.property).neck
      (hT R R.property).fixed (hT R R.property).good i (z := z) hz
    exact hJoint

theorem contDiffOn_negativeMovingCoreFeatures (hT : NegativeMovingFormula W forward T)
    (R : Ici T.start) :
    ContDiffOn ℝ ∞ (stripMap (negativeMovingCoreFeatures T R)) Floer.closedStrip := by
  have h := (contDiffOn_negativeMovingCoreJoint T hT).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨R.property,hz⟩)
  exact h.congr fun z hz ↦ negativeMovingCoreJoint_eq T hT R hz

/-- Whole-strip first-jet convergence of the same original negative core,
from actual zero-H end jets and the original fixed continuation bound. -/
theorem tendstoUniformlyOn_negativeMovingCoreFeatureJet
    (hT : NegativeMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R ↦ featureJet (negativeMovingCoreFeatures T R))
      (featureJet (negativeMovingCoreFeatures T a)) (𝓝 a) Floer.closedStrip := by
  apply tendstoUniformlyOn_of_exteriors _ (negativeMovingBeyondJet T) (negativeMovingCentralJet T)
    (fun R : Ici T.start ↦ -((R : ℝ) / 2) - 1)
    (fun R : Ici T.start ↦ -((R : ℝ) / 2) + 1)
    ((continuous_subtype_val.div_const 2).neg.sub continuous_const)
    ((continuous_subtype_val.div_const 2).neg.add continuous_const) a
    (fun R z hz hfar ↦ negativeMovingCoreJet_beyond T R hz hfar)
    (fun R z hz hfar ↦ negativeMovingCoreJet_central T R hz hfar)
    (tendstoUniformlyOn_negativeMovingBeyondJet T hT
      (movingTransportFeatures_jet_bound hH u ⟨T.Tu⟩ T.Tu_certified hEnds)
      (movingTransportFeatures_jet_translation hH u ⟨T.Tu⟩ T.Tu_certified hEnds) a)
    (tendstoUniformlyOn_negativeMovingCentralJet T hT hBw a)
  intro l r
  exact tendstoUniformlyOn_featureJet_window a (negativeMovingCoreFeatures T)
    ((contDiffOn_negativeMovingCoreJoint T hT).of_le (by simp))
    (fun R z hz ↦ negativeMovingCoreJoint_eq T hT R hz) l r

/-- A bound for the actual base-neck core jet is produced by those same
exterior readouts and the smooth finite middle, before physical readout. -/
theorem exists_negativeMovingCoreFeatureJet_bound
    (hT : NegativeMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (negativeMovingCoreFeatures T a) z‖ ≤ B := by
  obtain ⟨Bu,hBu⟩ := movingTransportFeatures_jet_bound hH u ⟨T.Tu⟩ T.Tu_certified hEnds
  have hBw' := exists_movingTransportFeatures_jet_bound w.map w.smooth hBw ⟨T.Tw⟩ T.Tw_certified
  apply exists_featureJet_bound_of_exteriors _ (contDiffOn_negativeMovingCoreFeatures T hT a)
    (negativeMovingBeyondJet T a) (negativeMovingCentralJet T a)
    (-((a : ℝ) / 2) - 1) (-((a : ℝ) / 2) + 1)
    (fun z hz hfar ↦ negativeMovingCoreJet_beyond T a hz hfar)
    (fun z hz hfar ↦ negativeMovingCoreJet_central T a hz hfar)
  · exact exists_readoutFirstJet_bound movingExteriorReadout contDiff_movingExteriorReadout
      (T.leftAlign a a.property) (fun z ↦ featureJet (movingTransportFeatures u.map ⟨T.Tu⟩)
        (z.1 + a,z.2)) ⟨Bu,fun z hz ↦ hBu _ hz⟩
  · exact exists_readoutFirstJet_bound movingExteriorReadout contDiff_movingExteriorReadout
      (T.rightAlign a a.property) _ hBw'

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output}
  {u : Strip P y x} (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

def positiveMovingCoreJoint (p : ℝ × Point) : Core :=
  (incl (stripMap (positiveBreakingPreglue C w u p.1) p.2), fun i ↦ jointSplicedMatrix
    (fun R ↦ sphereCoordsC (positiveBreakingPreglue C w u R)) (fun R ↦ R / 2)
    T.Tw T.Tu (sphereCoords (x.val chordStart)) (idRotationFamily (Bool ⊕ D)) i p)

theorem contDiffOn_positiveMovingCoreJoint (hT : PositiveMovingFormula W forward T) :
    ContDiffOn ℝ ∞ (positiveMovingCoreJoint T) (Ici T.start ×ˢ Floer.closedStrip) := by
  have hRaw := contDiffOn_positiveMovingRaw_joint C w u T.preglue_at
  have hPos := ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_positiveBreakingPreglue_joint C w u T.preglue_at)).contDiffOn
  apply hPos.prodMk
  apply contDiffOn_pi.2
  intro i
  exact contDiffOn_jointSplicedMatrix
    (fun R ↦ sphereCoordsC (positiveBreakingPreglue C w u R)) (fun R ↦ R / 2)
    T.Tw T.Tu (sphereCoords (x.val chordStart)) (contDiff_id.div_const 2)
    (fun i ↦ contDiffOn_pi.1 hRaw i) (fun R hR ↦ (hT R hR).neck)
    (fun R hR i ↦ (hT R hR).good i) (idRotationFamily (Bool ⊕ D)) i

theorem positiveMovingCoreJoint_eq (hT : PositiveMovingFormula W forward T)
    (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (positiveMovingCoreFeatures T R) z = positiveMovingCoreJoint T (R,z) := by
  apply Prod.ext
  · rfl
  · funext i
    change (T.field R R.property).matrix i (stripParameter z.1,chordParameter z.2) = _
    rw [(hT R R.property).matrix_eq i]
    have hJoint := jointSplicedMatrix_eq
      (a := sphereCoordsC w.map) (b := sphereCoordsC u.map)
      (fun r ↦ sphereCoordsC (positiveBreakingPreglue C w u r)) (fun r ↦ r / 2)
      T.Tw T.Tu (sphereCoords (x.val chordStart)) (idRotationFamily (Bool ⊕ D))
      (R := (R : ℝ)) (hT R R.property).neck
      (hT R R.property).fixed (hT R R.property).good i (z := z) hz
    exact hJoint

theorem contDiffOn_positiveMovingCoreFeatures (hT : PositiveMovingFormula W forward T)
    (R : Ici T.start) :
    ContDiffOn ℝ ∞ (stripMap (positiveMovingCoreFeatures T R)) Floer.closedStrip := by
  have h := (contDiffOn_positiveMovingCoreJoint T hT).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨R.property,hz⟩)
  exact h.congr fun z hz ↦ positiveMovingCoreJoint_eq T hT R hz

theorem tendstoUniformlyOn_positiveMovingCoreFeatureJet
    (hT : PositiveMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then x.val else y.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R ↦ featureJet (positiveMovingCoreFeatures T R))
      (featureJet (positiveMovingCoreFeatures T a)) (𝓝 a) Floer.closedStrip := by
  apply tendstoUniformlyOn_of_exteriors _ (positiveMovingCentralJet T) (positiveMovingBeyondJet T)
    (fun R : Ici T.start ↦ (R : ℝ) / 2 - 1) (fun R : Ici T.start ↦ (R : ℝ) / 2 + 1)
    ((continuous_subtype_val.div_const 2).sub continuous_const)
    ((continuous_subtype_val.div_const 2).add continuous_const) a
    (fun R z hz hfar ↦ positiveMovingCoreJet_central T R hz hfar)
    (fun R z hz hfar ↦ positiveMovingCoreJet_beyond T R hz hfar)
    (tendstoUniformlyOn_positiveMovingCentralJet T hT hBw a)
    (tendstoUniformlyOn_positiveMovingBeyondJet T hT
      (movingTransportFeatures_jet_bound hH u ⟨T.Tu⟩ T.Tu_certified hEnds)
      (movingTransportFeatures_jet_translation hH u ⟨T.Tu⟩ T.Tu_certified hEnds) a)
  intro l r
  exact tendstoUniformlyOn_featureJet_window a (positiveMovingCoreFeatures T)
    ((contDiffOn_positiveMovingCoreJoint T hT).of_le (by simp))
    (fun R z hz ↦ positiveMovingCoreJoint_eq T hT R hz) l r

theorem exists_positiveMovingCoreFeatureJet_bound
    (hT : PositiveMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then x.val else y.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (positiveMovingCoreFeatures T a) z‖ ≤ B := by
  obtain ⟨Bu,hBu⟩ := movingTransportFeatures_jet_bound hH u ⟨T.Tu⟩ T.Tu_certified hEnds
  have hBw' := exists_movingTransportFeatures_jet_bound w.map w.smooth hBw ⟨T.Tw⟩ T.Tw_certified
  apply exists_featureJet_bound_of_exteriors _ (contDiffOn_positiveMovingCoreFeatures T hT a)
    (positiveMovingCentralJet T a) (positiveMovingBeyondJet T a)
    ((a : ℝ) / 2 - 1) ((a : ℝ) / 2 + 1)
    (fun z hz hfar ↦ positiveMovingCoreJet_central T a hz hfar)
    (fun z hz hfar ↦ positiveMovingCoreJet_beyond T a hz hfar)
  · exact exists_readoutFirstJet_bound movingExteriorReadout contDiff_movingExteriorReadout
      (T.leftAlign a a.property) _ hBw'
  · exact exists_readoutFirstJet_bound movingExteriorReadout contDiff_movingExteriorReadout
      (T.rightAlign a a.property) (fun z ↦ featureJet (movingTransportFeatures u.map ⟨T.Tu⟩)
        (z.1 - a,z.2)) ⟨Bu,fun z hz ↦ hBu _ hz⟩

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
