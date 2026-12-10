module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsExterior
public import JainFirst.Unconditional.ContinuationEquationContinuity.FrameJointSmooth
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesRawJoint
public import JainFirst.Unconditional.ContinuationEquationContinuity.JointStripJets
import all JainFirst.Floer.StripDomain

/-!
# Uniform full first jets of the actual compact continuation families

The middle of the strip uses the literal jointly smooth preglue and normalized
canonical matrix formula. Both exteriors use the actual first-jet identities
and estimates of `FramesJetsExterior`. A local three-region argument gives
uniform convergence on the entire original closed strip. Finally the original
fixed bounded clock is adjoined without changing that convergence.

The inputs are the canonical formula certificate, the original endpoint
nondegeneracy, and the already-proved ambient first-jet bound of the fixed
continuation component. No continuity of a feature jet, gauge, or section is
assumed in the signed compact conclusions.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint

section Gluing

variable {A Z : Type} [TopologicalSpace A] [PseudoMetricSpace Z]

/-- Uniform exterior convergence and uniform convergence on every finite
window give uniform convergence on the whole closed strip. The moving seams
are controlled by their actual continuous positions near the base neck. -/
theorem tendstoUniformlyOn_of_exteriors
    (J JL JR : A → Point → Z) (left right : A → ℝ)
    (hl : Continuous left) (hr : Continuous right) (a : A)
    (hLeft : ∀ a z, z ∈ Floer.closedStrip → z.1 < left a → J a z = JL a z)
    (hRight : ∀ a z, z ∈ Floer.closedStrip → right a < z.1 → J a z = JR a z)
    (hJL : TendstoUniformlyOn JL (JL a) (𝓝 a) Floer.closedStrip)
    (hJR : TendstoUniformlyOn JR (JR a) (𝓝 a) Floer.closedStrip)
    (hMiddle : ∀ l r : ℝ, TendstoUniformlyOn J (J a) (𝓝 a)
      (Icc l r ×ˢ Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn J (J a) (𝓝 a) Floer.closedStrip := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let l := left a - 1
  let r := right a + 1
  have hl' : l < left a := by dsimp [l]; linarith
  have hr' : right a < r := by dsimp [r]; linarith
  have hlNear : ∀ᶠ a' in 𝓝 a, l < left a' := (hl.tendsto a).eventually (lt_mem_nhds hl')
  have hrNear : ∀ᶠ a' in 𝓝 a, right a' < r := (hr.tendsto a).eventually (gt_mem_nhds hr')
  filter_upwards [hlNear, hrNear, Metric.tendstoUniformlyOn_iff.1 hJL ε hε,
    Metric.tendstoUniformlyOn_iff.1 hJR ε hε,
    Metric.tendstoUniformlyOn_iff.1 (hMiddle l r) ε hε] with a' hla' hra' hL hR hM z hz
  by_cases hzL : z.1 < l
  · rw [hLeft a z hz (hzL.trans hl'), hLeft a' z hz (hzL.trans hla')]
    exact hL z hz
  by_cases hzR : r < z.1
  · rw [hRight a z hz (hr'.trans hzR), hRight a' z hz (hra'.trans hzR)]
    exact hR z hz
  exact hM z ⟨⟨le_of_not_gt hzL, le_of_not_gt hzR⟩, hz⟩

end Gluing

section FixedClock

variable {A X Y : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Adjoining the same fixed smooth clock preserves full-operator jet
convergence in the original product norm. -/
theorem tendstoUniformlyOn_featureJet_prodMk_fixed
    (clock : C(Square, X)) (hc : ContDiffOn ℝ ∞ (stripMap clock) Floer.closedStrip)
    (f : A → C(Square, Y)) (hf : ∀ a, ContDiffOn ℝ ∞ (stripMap (f a)) Floer.closedStrip)
    (a : A) (hj : TendstoUniformlyOn (fun a' ↦ featureJet (f a')) (featureJet (f a))
      (𝓝 a) Floer.closedStrip) :
    TendstoUniformlyOn (fun a' ↦ featureJet (clock.prodMk (f a')))
      (featureJet (clock.prodMk (f a))) (𝓝 a) Floer.closedStrip := by
  have hD (a' : A) (z : Point) (hz : z ∈ Floer.closedStrip) :
      fderivWithin ℝ (stripMap (clock.prodMk (f a'))) Floer.closedStrip z =
        (fderivWithin ℝ (stripMap clock) Floer.closedStrip z).prod
          (fderivWithin ℝ (stripMap (f a')) Floer.closedStrip z) :=
    (((hc.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
      (((hf a').differentiableOn (by simp)) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hj (ε / 2) (half_pos hε)] with a' ha' z hz
  have hbase : ‖featureJet (f a) z - featureJet (f a') z‖ ≤ ε / 2 := by
    simpa only [dist_eq_norm] using (ha' z hz).le
  have hv : ‖stripMap (f a) z - stripMap (f a') z‖ ≤ ε / 2 :=
    (norm_fst_le (featureJet (f a) z - featureJet (f a') z)).trans hbase
  have hd : ‖fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z -
      fderivWithin ℝ (stripMap (f a')) Floer.closedStrip z‖ ≤ ε / 2 :=
    (norm_snd_le (featureJet (f a) z - featureJet (f a') z)).trans hbase
  have hSplit :
      (fderivWithin ℝ (stripMap clock) Floer.closedStrip z).prod
          (fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z) -
        (fderivWithin ℝ (stripMap clock) Floer.closedStrip z).prod
          (fderivWithin ℝ (stripMap (f a')) Floer.closedStrip z) =
      (0 : Point →L[ℝ] X).prod
        (fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z -
          fderivWithin ℝ (stripMap (f a')) Floer.closedStrip z) := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hBound : ‖featureJet (clock.prodMk (f a)) z -
      featureJet (clock.prodMk (f a')) z‖ ≤ ε / 2 := by
    apply norm_prod_le_iff.2
    constructor
    · change ‖(stripMap clock z, stripMap (f a) z) -
        (stripMap clock z, stripMap (f a') z)‖ ≤ ε / 2
      rw [Prod.mk_sub_mk, sub_self]
      exact norm_prod_le_iff.2 ⟨by simpa using (half_pos hε).le, hv⟩
    · change ‖fderivWithin ℝ (stripMap (clock.prodMk (f a))) Floer.closedStrip z -
        fderivWithin ℝ (stripMap (clock.prodMk (f a'))) Floer.closedStrip z‖ ≤ ε / 2
      rw [hD a z hz, hD a' z hz, hSplit, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
      exact max_le (half_pos hε).le hd
  rw [dist_eq_norm]
  exact hBound.trans_lt (half_lt_self hε)

end FixedClock

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "M" => D → UnitSphere
local notation "σ" => sphereProductForm D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

attribute [local instance] JainFirst.Unconditional.ContinuationBreakingFrames.assemblyJetProper

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (Dart E → UnitSphere))}
  {w : ContinuationStrip K lower upper input x.val}
  {u : Strip P x y} (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- Joint formula for the actual negative base feature. -/
def negativeCompactBaseJoint (p : ℝ × Point) : Base :=
  (p.2.2, cobordismFixedBoundary_sphereProductInclusion D
    (stripMap (negativeBreakingPreglue C w u p.1) p.2),
    RotationField.readMap (w.map (mid, mid)) (fun d ↦ jointSplicedMatrix
      (fun R ↦ C.straightC (negativeBreakingPreglue C w u R)) (fun R ↦ -(R / 2))
      T.spliced.Tu T.spliced.Tw (x.val chordStart) T.flow.toRotationFamily d p))

theorem contDiffOn_negativeCompactBaseJoint (hT : NegativeSplicedFormula T.spliced) :
    ContDiffOn ℝ ∞ (negativeCompactBaseJoint T) (Ici T.start ×ˢ Floer.closedStrip) := by
  have hRaw := contDiffOn_negativeRawStraight_joint C w u T.preglue_at
  have hPos := ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_negativeBreakingPreglue_joint C w u T.preglue_at)).contDiffOn
  have hMatrix := contDiffOn_pi.2 fun d ↦ contDiffOn_jointSplicedMatrix
    (fun R ↦ C.straightC (negativeBreakingPreglue C w u R)) (fun R ↦ -(R / 2))
    T.spliced.Tu T.spliced.Tw (x.val chordStart) ((contDiff_id.div_const 2).neg)
    (fun d ↦ contDiffOn_pi.1 hRaw d)
    (fun R hR ↦ hT.neck R (T.spliced_le R hR))
    (fun R hR d ↦ hT.good R (T.spliced_le R hR) d) T.flow.toRotationFamily d
  exact (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
    (hPos.prodMk ((RotationField.readMap (w.map (mid, mid))).contDiff.comp_contDiffOn hMatrix))

theorem negativeCompactBaseJoint_eq (hT : NegativeSplicedFormula T.spliced)
    (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (negativeCompactBaseFeatures T R) z = negativeCompactBaseJoint T (R, z) := by
  have hwidth : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hMatrix :
      (T.spliced.field R (T.spliced_le R R.property)).matrixMap
          (stripParameter z.1, chordParameter z.2) =
        fun d ↦ jointSplicedMatrix
          (fun R ↦ C.straightC (negativeBreakingPreglue C w u R)) (fun R ↦ -(R / 2))
          T.spliced.Tu T.spliced.Tw (x.val chordStart) T.flow.toRotationFamily d (R, z) := by
    funext d
    have h := DFunLike.congr_fun (hT.matrix_eq R (T.spliced_le R R.property) d)
      (stripParameter z.1, chordParameter z.2)
    have hJoint := jointSplicedMatrix_eq
      (a := C.straightC u.map) (b := C.straightC w.map)
      (fun r ↦ C.straightC (negativeBreakingPreglue C w u r)) (fun r ↦ -(r / 2))
      T.spliced.Tu T.spliced.Tw (x.val chordStart) T.flow.toRotationFamily
      (R := (R : ℝ)) (hT.neck R (T.spliced_le R R.property)) hT.fixed
      (hT.good R (T.spliced_le R R.property)) d (z := z) hz
    simpa only [RotationField.matrixMap, ContinuousMap.coe_mk] using h.trans hJoint
  simp only [negativeCompactBaseFeatures, stripMap, cobordismFixedBoundaryFeature,
    ContinuousMap.coe_mk, negativeCompactBaseJoint]
  apply Prod.ext
  · exact hwidth
  · apply Prod.ext
    · rfl
    · rw [RotationField.ambientFrame_matrix, T.preglue_mid R R.property,
        ← RotationField.readMap_apply]
      exact congrArg (RotationField.readMap (w.map (mid, mid))) hMatrix

theorem contDiffOn_negativeCompactBaseFeatures (hT : NegativeSplicedFormula T.spliced)
    (R : Ici T.start) :
    ContDiffOn ℝ ∞ (stripMap (negativeCompactBaseFeatures T R)) Floer.closedStrip := by
  have h := (contDiffOn_negativeCompactBaseJoint T hT).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨R.property, hz⟩)
  exact h.congr fun z hz ↦ negativeCompactBaseJoint_eq T hT R hz

/-- Entire closed-strip convergence of the actual negative base feature jet. -/
theorem tendstoUniformlyOn_negativeCompactBaseFeatureJet
    (hT : NegativeSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R ↦ featureJet (negativeCompactBaseFeatures T R))
      (featureJet (negativeCompactBaseFeatures T a)) (𝓝 a) Floer.closedStrip := by
  apply tendstoUniformlyOn_of_exteriors _ (negativeBeyondJet T) (negativeCentralJet T)
    (fun R : Ici T.start ↦ -((R : ℝ) / 2) - 1)
    (fun R : Ici T.start ↦ -((R : ℝ) / 2) + 1)
    ((continuous_subtype_val.div_const 2).neg.sub continuous_const)
    ((continuous_subtype_val.div_const 2).neg.add continuous_const) a
    (fun R z hz hfar ↦ negativeFeatureJet_beyond T R hz hfar)
    (fun R z hz hfar ↦ negativeFeatureJet_central T R hz hfar)
    (tendstoUniformlyOn_negativeBeyondJet T hT endD a)
    (tendstoUniformlyOn_negativeCentralJet T hT hBw a)
  intro l r
  exact tendstoUniformlyOn_featureJet_window a (negativeCompactBaseFeatures T)
    ((contDiffOn_negativeCompactBaseJoint T hT).of_le (by simp))
    (fun R z hz ↦ negativeCompactBaseJoint_eq T hT R hz) l r

/-- The complete original retained negative feature, including its fixed
bounded clock, has uniform first-jet convergence at every base neck. -/
theorem tendstoUniformlyOn_negativeCompactFeatureJet
    (hT : NegativeSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip := by
  have hClock : ContDiffOn ℝ ∞ (stripMap T.clock) Floer.closedStrip := by
    rw [T.clock_eq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have h := tendstoUniformlyOn_featureJet_prodMk_fixed T.clock hClock
    (negativeCompactBaseFeatures T) (contDiffOn_negativeCompactBaseFeatures T hT) a
    (tendstoUniformlyOn_negativeCompactBaseFeatureJet T hT endD hBw a)
  simpa only [T.features_eq, negativeCompactBaseFeatures] using h

end Negative

section Positive

variable {output : C(ChordInterval, (Dart E → UnitSphere))}
  {w : ContinuationStrip K lower upper x.val output}
  {u : Strip P y x} (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

def positiveCompactBaseJoint (p : ℝ × Point) : Base :=
  (p.2.2, cobordismFixedBoundary_sphereProductInclusion D
    (stripMap (positiveBreakingPreglue C w u p.1) p.2),
    RotationField.readMap (w.map (mid, mid)) (fun d ↦ jointSplicedMatrix
      (fun R ↦ C.straightC (positiveBreakingPreglue C w u R)) (fun R ↦ R / 2)
      T.spliced.Tw T.spliced.Tu (x.val chordStart) T.flow.toRotationFamily d p))

theorem contDiffOn_positiveCompactBaseJoint (hT : PositiveSplicedFormula T.spliced) :
    ContDiffOn ℝ ∞ (positiveCompactBaseJoint T) (Ici T.start ×ˢ Floer.closedStrip) := by
  have hRaw := contDiffOn_positiveRawStraight_joint C w u T.preglue_at
  have hPos := ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn
    (contMDiffOn_positiveBreakingPreglue_joint C w u T.preglue_at)).contDiffOn
  have hMatrix := contDiffOn_pi.2 fun d ↦ contDiffOn_jointSplicedMatrix
    (fun R ↦ C.straightC (positiveBreakingPreglue C w u R)) (fun R ↦ R / 2)
    T.spliced.Tw T.spliced.Tu (x.val chordStart) (contDiff_id.div_const 2)
    (fun d ↦ contDiffOn_pi.1 hRaw d)
    (fun R hR ↦ hT.neck R (T.spliced_le R hR))
    (fun R hR d ↦ hT.good R (T.spliced_le R hR) d) T.flow.toRotationFamily d
  exact (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
    (hPos.prodMk ((RotationField.readMap (w.map (mid, mid))).contDiff.comp_contDiffOn hMatrix))

theorem positiveCompactBaseJoint_eq (hT : PositiveSplicedFormula T.spliced)
    (R : Ici T.start) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (positiveCompactBaseFeatures T R) z = positiveCompactBaseJoint T (R, z) := by
  have hwidth : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hMatrix :
      (T.spliced.field R (T.spliced_le R R.property)).matrixMap
          (stripParameter z.1, chordParameter z.2) =
        fun d ↦ jointSplicedMatrix
          (fun R ↦ C.straightC (positiveBreakingPreglue C w u R)) (fun R ↦ R / 2)
          T.spliced.Tw T.spliced.Tu (x.val chordStart) T.flow.toRotationFamily d (R, z) := by
    funext d
    have h := DFunLike.congr_fun (hT.matrix_eq R (T.spliced_le R R.property) d)
      (stripParameter z.1, chordParameter z.2)
    have hJoint := jointSplicedMatrix_eq
      (a := C.straightC w.map) (b := C.straightC u.map)
      (fun r ↦ C.straightC (positiveBreakingPreglue C w u r)) (fun r ↦ r / 2)
      T.spliced.Tw T.spliced.Tu (x.val chordStart) T.flow.toRotationFamily
      (R := (R : ℝ)) (hT.neck R (T.spliced_le R R.property)) hT.fixed
      (hT.good R (T.spliced_le R R.property)) d (z := z) hz
    simpa only [RotationField.matrixMap, ContinuousMap.coe_mk] using h.trans hJoint
  simp only [positiveCompactBaseFeatures, stripMap, cobordismFixedBoundaryFeature,
    ContinuousMap.coe_mk, positiveCompactBaseJoint]
  apply Prod.ext
  · exact hwidth
  · apply Prod.ext
    · rfl
    · rw [RotationField.ambientFrame_matrix, T.preglue_mid R R.property,
        ← RotationField.readMap_apply]
      exact congrArg (RotationField.readMap (w.map (mid, mid))) hMatrix

theorem contDiffOn_positiveCompactBaseFeatures (hT : PositiveSplicedFormula T.spliced)
    (R : Ici T.start) :
    ContDiffOn ℝ ∞ (stripMap (positiveCompactBaseFeatures T R)) Floer.closedStrip := by
  have h := (contDiffOn_positiveCompactBaseJoint T hT).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨R.property, hz⟩)
  exact h.congr fun z hz ↦ positiveCompactBaseJoint_eq T hT R hz

theorem tendstoUniformlyOn_positiveCompactBaseFeatureJet
    (hT : PositiveSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R ↦ featureJet (positiveCompactBaseFeatures T R))
      (featureJet (positiveCompactBaseFeatures T a)) (𝓝 a) Floer.closedStrip := by
  apply tendstoUniformlyOn_of_exteriors _ (positiveCentralJet T) (positiveBeyondJet T)
    (fun R : Ici T.start ↦ (R : ℝ) / 2 - 1)
    (fun R : Ici T.start ↦ (R : ℝ) / 2 + 1)
    ((continuous_subtype_val.div_const 2).sub continuous_const)
    ((continuous_subtype_val.div_const 2).add continuous_const) a
    (fun R z hz hfar ↦ positiveFeatureJet_central T R hz hfar)
    (fun R z hz hfar ↦ positiveFeatureJet_beyond T R hz hfar)
    (tendstoUniformlyOn_positiveCentralJet T hT hBw a)
    (tendstoUniformlyOn_positiveBeyondJet T hT endD a)
  intro l r
  exact tendstoUniformlyOn_featureJet_window a (positiveCompactBaseFeatures T)
    ((contDiffOn_positiveCompactBaseJoint T hT).of_le (by simp))
    (fun R z hz ↦ positiveCompactBaseJoint_eq T hT R hz) l r

theorem tendstoUniformlyOn_positiveCompactFeatureJet
    (hT : PositiveSplicedFormula T.spliced) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (a : Ici T.start) :
    TendstoUniformlyOn (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip := by
  have hClock : ContDiffOn ℝ ∞ (stripMap T.clock) Floer.closedStrip := by
    rw [T.clock_eq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have h := tendstoUniformlyOn_featureJet_prodMk_fixed T.clock hClock
    (positiveCompactBaseFeatures T) (contDiffOn_positiveCompactBaseFeatures T hT) a
    (tendstoUniformlyOn_positiveCompactBaseFeatureJet T hT endD hBw a)
  simpa only [T.features_eq, positiveCompactBaseFeatures] using h

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
