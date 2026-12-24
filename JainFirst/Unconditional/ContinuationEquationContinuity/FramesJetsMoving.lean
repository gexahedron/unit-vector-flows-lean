module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingCore
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFeature

/-!
# Uniform full first jets of the original physical moving features

The original bounded clock, width and taper are fixed before the neck. The
physical retained feature is exactly one smooth readout of those clocks and
the actual ungauged core: apply the inverse planar motion to its full ambient
position and assemble the same original matrices at the unchanged midpoint.
Uniform convergence of the complete original first jets follows, including
the derivative of the taper and both physical boundary lines.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

section Clocks

/-- The original three physical clock slots, fixed before neck length. -/
def movingFixedClocks (c : C(ChordInterval,ℝ)) (forward : Bool) : C(Square, Point × ℝ) :=
  ((⟨fun q ↦ c q.1, c.continuous.comp continuous_fst⟩ : C(Square,ℝ)).prodMk
    ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩).prodMk
      ⟨taperedGaugeClock forward,continuous_taperedGaugeClock forward⟩

theorem contDiffOn_movingFixedClocks (c : C(ChordInterval,ℝ)) (forward : Bool)
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s) :
    ContDiffOn ℝ ∞ (stripMap (movingFixedClocks c forward)) Floer.closedStrip := by
  have hL : ContDiffOn ℝ ∞ (fun z : Point ↦ c (stripParameter z.1)) Floer.closedStrip := by
    simp only [hc]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun z : Point ↦ (chordParameter z.2 : ℝ)) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  exact (hL.prodMk ht).prodMk (contDiffOn_taperedGaugeClock forward)

/-- Both the fixed clock values and their true physical first derivative
are bounded. This includes the taper's horizontal and vertical derivatives. -/
theorem exists_movingFixedClocks_jet_bound (c : C(ChordInterval,ℝ)) (forward : Bool)
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (movingFixedClocks c forward) z‖ ≤ B := by
  let t : C(Square,ℝ) := ⟨fun q ↦ (q.2 : ℝ),continuous_subtype_val.comp continuous_snd⟩
  let ℓ : C(Square,ℝ) := ⟨fun q ↦ c q.1,c.continuous.comp continuous_fst⟩
  let τ : C(Square,ℝ) := ⟨taperedGaugeClock forward,continuous_taperedGaugeClock forward⟩
  have ht : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have heq : stripMap ℓ = fun z : Point ↦ continuationBoundedLength 1 z.1 :=
    funext fun z ↦ hc z.1
  have hℓ : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [heq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hτ : ContDiffOn ℝ ∞ (stripMap τ) Floer.closedStrip := contDiffOn_taperedGaugeClock forward
  have hBDt : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap t) Floer.closedStrip z‖ ≤ B := by
    refine ⟨‖ContinuousLinearMap.snd ℝ ℝ ℝ‖,fun z hz ↦ ?_⟩
    have hD : HasFDerivWithinAt (stripMap t) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        Floer.closedStrip z :=
      hasFDerivAt_snd.hasFDerivWithinAt.congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
  obtain ⟨BL,-,hBL⟩ := exists_continuationBoundedLength_firstJetBound
  obtain ⟨Bτ,-,hBτ⟩ := exists_taperedGaugeClock_firstJetBound forward
  have hBℓ : ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet ℓ z‖ ≤ B :=
    exists_featureJet_bound_of_derivative_bound ℓ ⟨BL,by rwa [heq]⟩
  have hBt := exists_featureJet_bound_of_derivative_bound t hBDt
  have hBτ' := exists_featureJet_bound_of_derivative_bound τ ⟨Bτ,hBτ⟩
  exact exists_featureJet_prodMk_bound (ℓ.prodMk t) (hℓ.prodMk ht) τ hτ
    (exists_featureJet_prodMk_bound ℓ hℓ t ht hBℓ hBt) hBτ'

end Clocks

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Rot" => (Bool ⊕ D) → M₃
local notation "Core" => Amb × Rot
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => Point × (ℝ × Base)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

variable {r : ℝ} {hr : 0 < r} (W : NativeCylindricalTestWindow hr)

/-- Exact original physical feature readout. Its derivative includes the
inverse shear and taper through the full paired-clock input. -/
def movingPhysicalFeatureReadout (p : Bool ⊕ D → UnitSphere)
    (v : (Point × ℝ) × Core) : Feature :=
  (v.1.1,(v.1.2,(v.1.1.2,planarGaugeAmbientMotion W (-v.1.2) v.2.1,movingAssemble p v.2.2)))

theorem contDiff_movingPhysicalFeatureReadout (p : Bool ⊕ D → UnitSphere) :
    ContDiff ℝ ∞ (movingPhysicalFeatureReadout W p) := by
  have hPos : ContDiff ℝ ∞ (fun v : (Point × ℝ) × Core ↦
      planarGaugeAmbientMotion W (-v.1.2) v.2.1) :=
    (contDiff_planarGaugeAmbientMotion W).comp
      ((contDiff_snd.comp contDiff_fst).neg.prodMk (contDiff_fst.comp contDiff_snd))
  exact (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
        (hPos.prodMk ((contDiff_movingAssemble p).comp (contDiff_snd.comp contDiff_snd)))))

variable {W}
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

variable {input : C(ChordInterval,(CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val}
  {u : Strip P x y} (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- Equality to the same original features at every compactified point;
the original midpoint and original frame matrix are retained exactly. -/
theorem negativeMovingFeatures_eq_smoothReadout (R : Ici T.start) :
    (T.frames R R.property).features =
      smoothReadoutMap (movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
        (contDiff_movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
        ((movingFixedClocks T.clock forward).prodMk (negativeMovingCoreFeatures T R)) := by
  refine (T.features_eq R R.property).trans ?_
  rewrite [← T.preglue_mid R R.property]
  apply ContinuousMap.ext
  intro q
  let v := negativeBreakingPreglue C w u R
  let m := movingAssemble (sphereCoords (v (mid, mid))) ((T.field R R.property).matrixMap q)
  exact congrArg (fun y : Amb ↦
    (((T.clock q.1, q.2.val), (taperedGaugeClock forward q, (q.2.val, y, m))) : Feature))
    (planarGaugeAmbientMotion_inclusion W (-taperedGaugeClock forward q) (v q)).symm

/-- Uniform first-jet convergence of the actual retained physical negative
moving family. All geometric regularity is supplied by the existing end jets
and actual formula, not by an assumed moving-family continuity statement. -/
theorem tendstoUniformlyOn_negativeMovingFeatureJet
    (hT : NegativeMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip := by
  let clock := movingFixedClocks T.clock forward
  have hc := contDiffOn_movingFixedClocks T.clock forward T.clock_eq
  have hb (R : Ici T.start) := contDiffOn_negativeMovingCoreFeatures T hT R
  have hj := tendstoUniformlyOn_featureJet_prodMk_fixed clock hc (negativeMovingCoreFeatures T) hb a
    (tendstoUniformlyOn_negativeMovingCoreFeatureJet T hT hH hEnds hBw a)
  have hBound := exists_featureJet_prodMk_bound clock hc (negativeMovingCoreFeatures T a) (hb a)
    (exists_movingFixedClocks_jet_bound T.clock forward T.clock_eq)
    (exists_negativeMovingCoreFeatureJet_bound T hT hH hEnds hBw a)
  have h := tendstoUniformlyOn_featureJet_smoothReadout
    (movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
    (contDiff_movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
    (fun R ↦ clock.prodMk (negativeMovingCoreFeatures T R)) (fun R ↦ hc.prodMk (hb R)) a hBound hj
  simpa only [negativeMovingFeatures_eq_smoothReadout,clock] using h

end Negative

section Positive

variable {output : C(ChordInterval,(CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output}
  {u : Strip P y x} (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

theorem positiveMovingFeatures_eq_smoothReadout (R : Ici T.start) :
    (T.frames R R.property).features =
      smoothReadoutMap (movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
        (contDiff_movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
        ((movingFixedClocks T.clock forward).prodMk (positiveMovingCoreFeatures T R)) := by
  refine (T.features_eq R R.property).trans ?_
  rewrite [← T.preglue_mid R R.property]
  apply ContinuousMap.ext
  intro q
  let v := positiveBreakingPreglue C w u R
  let m := movingAssemble (sphereCoords (v (mid, mid))) ((T.field R R.property).matrixMap q)
  exact congrArg (fun y : Amb ↦
    (((T.clock q.1, q.2.val), (taperedGaugeClock forward q, (q.2.val, y, m))) : Feature))
    (planarGaugeAmbientMotion_inclusion W (-taperedGaugeClock forward q) (v q)).symm

theorem tendstoUniformlyOn_positiveMovingFeatureJet
    (hT : PositiveMovingFormula W forward T) (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then x.val else y.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip := by
  let clock := movingFixedClocks T.clock forward
  have hc := contDiffOn_movingFixedClocks T.clock forward T.clock_eq
  have hb (R : Ici T.start) := contDiffOn_positiveMovingCoreFeatures T hT R
  have hj := tendstoUniformlyOn_featureJet_prodMk_fixed clock hc (positiveMovingCoreFeatures T) hb a
    (tendstoUniformlyOn_positiveMovingCoreFeatureJet T hT hH hEnds hBw a)
  have hBound := exists_featureJet_prodMk_bound clock hc (positiveMovingCoreFeatures T a) (hb a)
    (exists_movingFixedClocks_jet_bound T.clock forward T.clock_eq)
    (exists_positiveMovingCoreFeatureJet_bound T hT hH hEnds hBw a)
  have h := tendstoUniformlyOn_featureJet_smoothReadout
    (movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
    (contDiff_movingPhysicalFeatureReadout W (sphereCoords (w.map (mid,mid))))
    (fun R ↦ clock.prodMk (positiveMovingCoreFeatures T R)) (fun R ↦ hc.prodMk (hb R)) a hBound hj
  simpa only [positiveMovingFeatures_eq_smoothReadout,clock] using h

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
