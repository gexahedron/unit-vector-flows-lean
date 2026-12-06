module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceBoundary
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseAnalysis
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain

/-! Bounded sup-continuous exact projector profiles of the literal spliced
frames. The original full-strip jet bound and norm continuity suffice,
because the twisted projector and its derivative are smooth functions of
finitely many fixed-frame features on a compact ball. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport (norm_le_three_of_mem)
open Unconditional.StageGluing.Frames.BaseNeck (uniqueDiffOn_closedStrip)
open JainFirst.Native.StripAnalysis (hasDerivAt_closedStrip_horizontal)
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "Raw" => D → Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Rot" => D → M₃
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Feature" => Raw × Rot
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "f" R:max => mixedStageCompatibleCoreSpatialFeatureMap G W.axes (neckCore W R) (T R)
local notation "fixedAnchor" => output.val chordStart

local instance compactJetSpace : ProperSpace (Jet × Rot) := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ Rot := inferInstance
  let : FiniteDimensional ℝ Raw := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × (Raw × Rot))
    infer_instance
  let : FiniteDimensional ℝ Jet := by
    change FiniteDimensional ℝ (Features × (Features × Features))
    infer_instance
  exact FiniteDimensional.proper ℝ (Jet × Rot)

/-- Longitudinal profile of the chosen edge of the closed strip. -/
def edgeLine (b : Bool) (t : ℝ) : ℝ × ℝ := (t, if b then 1 else 0)

theorem edgeLine_mem (b : Bool) (t : ℝ) : edgeLine b t ∈ Floer.closedStrip := by
  cases b <;> simp [edgeLine, Floer.closedStrip]

/-- Matrix at the fixed compactified exterior corner, independent of the
longitudinal strip variable. -/
def cornerMatrices (R : NeckRay W) : Rot := (T R).matrixMap q₀

theorem continuous_cornerMatrices (hW : NeckContinuousFrames W) :
    Continuous (cornerMatrices G φ W) := by
  apply continuous_pi
  intro d
  exact (hW.matrix d).eval continuous_const

theorem norm_cornerMatrices_le (R : NeckRay W) : ‖cornerMatrices G φ W R‖ ≤ 3 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun d ↦
    norm_le_three_of_mem (((T R).coords d).orthogonal q₀)

/-- Formula using the original value slots and a separate constant corner
matrix, defined on arbitrary finite raw input features. -/
def edgeReadFeatures (b : Bool) (x : Features × Rot) : Feature :=
  let Q : Rot := fun d ↦ (edgeRotation W.axes b d).val
  (applyRawMatrices Q x.1.2.1, fun d ↦ Q d * (x.1.2.2 d * (x.2 d)ᵀ))

theorem contDiff_edgeReadFeatures (b : Bool) :
    ContDiff ℝ ∞ (edgeReadFeatures G φ W b) := by
  refine (contDiff_applyRawMatrices.comp (contDiff_const.prodMk
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).prodMk ?_
  apply contDiff_pi.2
  intro d
  have ha : ContDiff ℝ ∞ (fun x : Features × Rot ↦ x.1.2.2 d) := by fun_prop
  have ht := (contDiff_transposeRawMatrices (E := E)).comp
    (show ContDiff ℝ ∞ (fun x : Features × Rot ↦ x.2) from contDiff_snd)
  exact contDiff_const.mul (ha.mul ((show ContDiff ℝ ∞ (fun m : Rot ↦ m d) by fun_prop).comp ht))

theorem edgeReadFeatures_eq (R : NeckRay W) (b : Bool) (t : ℝ) :
    edgeReadFeatures G φ W b ((f R) (edgeLine b t), cornerMatrices G φ W R) =
      twistedEdgeFeature G φ W R b t := by
  cases b
  · have h₀ : chordParameter 0 = chordStart :=
      projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by simp)
    apply Prod.ext
    · funext d
      change ((1 : M₃) *ᵥ ofLp
        (((neckCore W R).straightened W.axes) (stripParameter t, chordParameter 0) d : Vec3)) =
        ofLp (((neckCore W R).straightened W.axes) (stripParameter t, chordStart) d : Vec3)
      rw [h₀, Matrix.one_mulVec]
    · funext d
      exact congrArg (fun z : ChordInterval ↦ (edgeRotation W.axes false d).val *
        ((T R).matrixMap (stripParameter t, z) d * ((T R).matrixMap q₀ d)ᵀ)) h₀
  · have h₁ : chordParameter 1 = chordFinish :=
      projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by simp)
    apply Prod.ext
    · funext d
      change (sphereHeightRotation (W.axes d) 1).val *ᵥ ofLp
        (((neckCore W R).straightened W.axes) (stripParameter t, chordParameter 1) d : Vec3) =
          ofLp (TiltedTorus.sphereRotation (sphereHeightRotation (W.axes d) 1)
            (((neckCore W R).straightened W.axes) (stripParameter t, chordFinish) d) : Vec3)
      rw [h₁, TiltedTorus.sphereRotation_coordinates]
    · funext d
      exact congrArg (fun z : ChordInterval ↦ (edgeRotation W.axes true d).val *
        ((T R).matrixMap (stripParameter t, z) d * ((T R).matrixMap q₀ d)ᵀ)) h₁

/-- Projector as a smooth finite-feature map, prior to restriction to the
actual retained trace. -/
def projectorInFeatures (b : Bool) (x : Features × Rot) : Endo :=
  featureProjector G φ stage b fixedAnchor (edgeReadFeatures G φ W b x)

/-- Apply its true derivative to the exact longitudinal slot. The corner
matrix is constant along the strip. -/
def projectorDerivativeInJet (b : Bool) (x : Jet × Rot) : Endo :=
  fderiv ℝ (projectorInFeatures G φ W b) (x.1.1, x.2) (x.1.2.1, 0)

theorem contDiff_projectorInFeatures (b : Bool) :
    ContDiff ℝ ∞ (projectorInFeatures G φ W b) :=
  (contDiff_featureProjector G φ stage b fixedAnchor).comp (contDiff_edgeReadFeatures G φ W b)

theorem continuous_projectorDerivativeInJet (b : Bool) :
    Continuous (projectorDerivativeInJet G φ W b) :=
  (((contDiff_projectorInFeatures G φ W b).continuous_fderiv (by simp)).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).clm_apply
    (((continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_const)

/-- Original value and longitudinal jet slots restricted to a literal
boundary together with the constant corner rotation. -/
def combinedEdgeJet (R : NeckRay W) (b : Bool) (t : ℝ) : Jet × Rot :=
  (neckJet W R (edgeLine b t), cornerMatrices G φ W R)

theorem continuous_combinedEdgeJet (R : NeckRay W) (b : Bool) :
    Continuous (combinedEdgeJet G φ W R b) := by
  have hf := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G W.axes (neckCore W R) (T R)
  have hd := hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  have h : ContinuousOn (neckJet W R) Floer.closedStrip :=
    (hf.continuousOn.prodMk ((hd.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))).prodMk
      (hd.clm_apply (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))))).congr (fun _ _ ↦ rfl)
  have hl : Continuous (edgeLine b) := continuous_id.prodMk continuous_const
  exact (h.comp_continuous hl (edgeLine_mem b)).prodMk continuous_const

theorem norm_combinedEdgeJet_le (R : NeckRay W) (b : Bool) (t : ℝ) :
    ‖combinedEdgeJet G φ W R b t‖ ≤ max W.frames.bound 3 :=
  norm_prod_le_iff.2 ⟨(W.frames.jet_le R.val R.property _ (edgeLine_mem b t)).trans (le_max_left _ _),
    (norm_cornerMatrices_le G φ W R).trans (le_max_right _ _)⟩

theorem tendstoUniformly_combinedEdgeJet (hW : NeckContinuousFrames W)
    (a : NeckRay W) (b : Bool) :
    TendstoUniformly (fun R : NeckRay W ↦ combinedEdgeJet G φ W R b)
      (combinedEdgeJet G φ W a b) (𝓝 a) := by
  apply Metric.tendstoUniformly_iff.2
  intro e he
  have hJ := Metric.tendstoUniformlyOn_iff.1 (hW.jet a) e he
  have hC := Metric.tendsto_nhds.1
    (show ContinuousAt (cornerMatrices G φ W) a from (continuous_cornerMatrices G φ W hW).continuousAt) e he
  filter_upwards [hJ, hC] with R hR hRC t
  change max (dist (neckJet W a (edgeLine b t)) (neckJet W R (edgeLine b t)))
    (dist (cornerMatrices G φ W a) (cornerMatrices G φ W R)) < e
  exact max_lt (hR _ (edgeLine_mem b t)) (by rw [dist_comm]; exact hRC)

/-- Compose the entire full-line profile with a genuine continuous raw
feature map, using the same compact ball for every neck length. -/
def boundedJetProfile (b : Bool) (H : Jet × Rot → Endo) (hH : Continuous H)
    (R : NeckRay W) : ℝ →ᵇ Endo := by
  let K := closedBall (0 : Jet × Rot) (max W.frames.bound 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  let hbound := hK.bddAbove_image hH.norm.continuousOn
  let B := Classical.choose hbound
  have hB := Classical.choose_spec hbound
  have hm (t : ℝ) : combinedEdgeJet G φ W R b t ∈ K := by
    simpa only [K, mem_closedBall, dist_zero_right] using (norm_combinedEdgeJet_le G φ W R b t)
  exact BoundedContinuousFunction.ofNormedAddCommGroup (H ∘ combinedEdgeJet G φ W R b)
    (hH.comp (continuous_combinedEdgeJet G φ W R b)) B (fun t ↦ hB (mem_image_of_mem _ (hm t)))

@[simp] theorem boundedJetProfile_apply (b : Bool) (H : Jet × Rot → Endo) (hH : Continuous H)
    (R : NeckRay W) (t : ℝ) :
    boundedJetProfile G φ W b H hH R t = H (combinedEdgeJet G φ W R b t) := rfl

theorem continuous_boundedJetProfile (hW : NeckContinuousFrames W)
    (b : Bool) (H : Jet × Rot → Endo) (hH : Continuous H) :
    Continuous (boundedJetProfile G φ W b H hH) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
  apply Metric.tendstoUniformly_iff.2
  intro e he
  let K := closedBall (0 : Jet × Rot) (max W.frames.bound 3)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hm (R : NeckRay W) (t : ℝ) : combinedEdgeJet G φ W R b t ∈ K := by
    simpa only [K, mem_closedBall, dist_zero_right] using norm_combinedEdgeJet_le G φ W R b t
  obtain ⟨η, hη, hsmall⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hH.continuousOn) e he
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_combinedEdgeJet G φ W hW a b) η hη]
    with R hR t
  simpa only [boundedJetProfile_apply] using hsmall _ (hm a t) _ (hm R t) (hR t)

/-- Literal bounded value profile. -/
def projectorProfile (R : NeckRay W) (b : Bool) : ℝ →ᵇ Endo :=
  boundedJetProfile G φ W b (fun x ↦ projectorInFeatures G φ W b (x.1.1, x.2))
    ((contDiff_projectorInFeatures G φ W b).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) R

/-- Literal bounded first derivative profile. -/
def projectorDerivativeProfile (R : NeckRay W) (b : Bool) : ℝ →ᵇ Endo :=
  boundedJetProfile G φ W b (projectorDerivativeInJet G φ W b)
    (continuous_projectorDerivativeInJet G φ W b) R

@[simp] theorem projectorProfile_apply (R : NeckRay W) (b : Bool) (t : ℝ) :
    projectorProfile G φ W R b t = twistedEdgeProjector G φ W R b t := by
  rw [projectorProfile, boundedJetProfile_apply]
  change featureProjector G φ stage b fixedAnchor
    (edgeReadFeatures G φ W b ((f R) (edgeLine b t), cornerMatrices G φ W R)) = _
  exact congrArg (featureProjector G φ stage b fixedAnchor) (edgeReadFeatures_eq G φ W R b t)

theorem projectorProfile_eq_function (R : NeckRay W) (b : Bool) :
    ⇑(projectorProfile G φ W R b) = fun t : ℝ ↦
      projectorInFeatures G φ W b ((f R) (edgeLine b t), cornerMatrices G φ W R) := by
  funext t
  exact boundedJetProfile_apply G φ W b _ _ R t

theorem contDiff_projectorProfile (R : NeckRay W) (b : Bool) :
    ContDiff ℝ ∞ (projectorProfile G φ W R b) := by
  rw [projectorProfile_eq_function]
  have hf := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G W.axes (neckCore W R) (T R)
  have hLine : ContDiff ℝ ∞ (edgeLine b) := contDiff_id.prodMk contDiff_const
  have hf' : ContDiff ℝ ∞ (f R ∘ edgeLine b) :=
    contDiffOn_univ.mp (hf.comp hLine.contDiffOn (fun t _ ↦ edgeLine_mem b t))
  have h := (contDiff_projectorInFeatures G φ W b).comp
    (hf'.prodMk (contDiff_const (c := cornerMatrices G φ W R)))
  simpa only [Function.comp_def] using h

theorem projectorDerivativeProfile_apply (R : NeckRay W) (b : Bool) (t : ℝ) :
    projectorDerivativeProfile G φ W R b t = deriv (projectorProfile G φ W R b) t := by
  rw [projectorDerivativeProfile, boundedJetProfile_apply, projectorProfile_eq_function]
  let β := if b then (1 : ℝ) else 0
  have hβ : β ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [β]
  have hf := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G W.axes (neckCore W R) (T R)
  have hd := hasDerivAt_closedStrip_horizontal (s := t) hβ
    ((hf (edgeLine b t) (edgeLine_mem b t)).differentiableWithinAt (by simp))
  have hD := ((contDiff_projectorInFeatures G φ W b).differentiable (by simp)
    ((f R) (edgeLine b t), cornerMatrices G φ W R)).hasFDerivAt.comp_hasDerivAt t
    (hd.prodMk (hasDerivAt_const t (cornerMatrices G φ W R)))
  have he := hD.deriv.symm
  rw [Function.comp_def] at he
  exact he

/-- The selected relatively open gauge neighborhood of every base neck.
All six bounded coefficient fields, original trace planes, and identity
at the base are in this exact generic gauge certificate. -/
def retainedTwistedSourceGauge (hW : NeckContinuousFrames W) (a : NeckRay W) :
    ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a :=
  projectionContinuousWeightedSourceGaugeFamily (twistedPlanes W)
    (projectorProfile G φ W) (projectorDerivativeProfile G φ W)
    (fun b ↦ continuous_boundedJetProfile G φ W hW b _ _)
    (fun b ↦ continuous_boundedJetProfile G φ W hW b _ _)
    (contDiff_projectorProfile G φ W) (projectorDerivativeProfile_apply G φ W)
    (fun R b t ↦ by simpa only [projectorProfile_apply] using
      twistedEdgeProjector_idempotent G φ W R b t)
    (fun R b t w ↦ by simpa only [projectorProfile_apply] using
      twistedEdgeProjector_fixes_iff G φ W R b t w) a

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.retainedTwistedSourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.retainedTwistedSourceGauge
