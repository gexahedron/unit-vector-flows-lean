module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationContinuity
public import JainFirst.Unconditional.StageGluing.Frames.Sections.Radius
public import JainFirst.Unconditional.StageGluing.Frames.Main
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.ParamCoefficients

/-!
# Joint continuity of the twisted restored equation at a state of a uniform cylinder

Step 4(iii) of the coherent correction family `strip-gluing--stage-coherent-corrections`.

The published `exists_uniformC1_pulledRestoredEquation` (`NativeOrdinaryTwistedEquationContinuity.lean`) gives
parameter continuity of the twisted restored equation on a state ball whose radius depends on the base neck (it comes
from a tube lemma around the zero state, `exists_fixedReferenceCoefficientCylinder`). Here the same proof is run with a
cylinder whose fibre radius does not depend on the base neck:

* `exists_uniformCylinder`: one fibre radius `r > 0` for the retained framed family `W` such that at every base neck
  `a` some open `U ∋` (closed range of the fixed-reference background at `a`) has `U ×ˢ ball 0 r` inside the
  fixed-reference coefficient domain. Source of the uniformity: the frame-class constants
  `exists_uniformFrameConstants G φ W.axes W.frames.bound` (`StageGluing/Frames/Sections/Radius.lean`), the true jet
  bound `W.frames.jet_le` and the parametric coefficient domain at the core direction (`paramAmbient_core`,
  `fiberDerivative_paramAmbient_core`).
* `continuousAt_pulledRestoredEquation`: for every cylinder `(U, r)` and every region radius `ρ` valid at all necks,
  the pulled restored equation `pulledRestoredEquation W a A` is jointly continuous at every `(R₀, x₀)` with the
  background at `R₀` in the composition domain of `U`, the bounded value of `x₀` of sup norm `< r` and the literal
  state of norm `< ρ`. Ingredients: `ordinaryRestoredEquation_eq_banach`, `contDiffOn_restoredBanachEquation`,
  `continuousOn_ordinaryRestoredParameter`, `continuousOn_literalTwistedOffset`.
* `norm_gaugedTwistedValue_base_le`: at the base of a gauge family the bounded value is the base reader of the tube,
  so its sup norm is at most `c ‖x‖` for any bound `c` of the tube's value reader (`base_forward`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "Jets" => Lp (Fibre × Fibre × Fibre) 4 (volume.restrict Floer.openStrip)

local instance stageCoherentProperJet : ProperSpace Jet := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ (D → M₃) := inferInstance
  let : FiniteDimensional ℝ (D → Fin 3 → ℝ) := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × ((D → Fin 3 → ℝ) × (D → M₃)))
    infer_instance
  let : FiniteDimensional ℝ Jet := by
    change FiniteDimensional ℝ (Features × (Features × Features))
    infer_instance
  exact FiniteDimensional.proper ℝ Jet

/-! ## The uniform cylinder -/

/-- **One fibre radius for every base neck.** For the retained framed family `W` there is `r > 0` such that at every
base neck `a` an open set `U` of finite jets contains the closed range of the fixed-reference background at `a` and
`U ×ˢ ball 0 r` lies in the fixed-reference coefficient domain at `a`. -/
theorem exists_uniformCylinder :
    ∃ r > (0 : ℝ), ∀ a : NeckRay W, ∃ U : Set Jet, IsOpen U ∧
      fixedReferenceBackground φ W a a ∈ boundedCompositionDomain U ∧
      U ×ˢ ball (0 : Fibre) r ⊆ fixedReferenceCoefficientDomain φ W a := by
  obtain ⟨r, hr, -, -, U₀, hU₀, hKU, hUr, -⟩ :=
    JainFirst.Unconditional.StageGluing.Frames.Sections.exists_uniformFrameConstants G φ W.axes W.frames.bound
  refine ⟨r, hr, fun a ↦ ?_⟩
  let L : Dir := JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.coreDirection G W.axes (neckCore W a)
  let ι : Jet → Jet × Dir := fun q ↦ (q, L)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  refine ⟨ι ⁻¹' U₀, hU₀.preimage hι, ?_, ?_⟩
  · have hSlice : IsClosed (ι ⁻¹'
        JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.frameClass W.frames.bound) :=
      (JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.isClosed_frameClass _).preimage hι
    have hrange : range (fixedReferenceBackground φ W a a) ⊆
        ι ⁻¹' JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.frameClass W.frames.bound := by
      rintro _ ⟨z, rfl⟩
      change (fixedReferenceBackground φ W a a z, L) ∈
        JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.frameClass W.frames.bound
      rw [fixedReferenceBackground_self]
      exact JainFirst.Unconditional.StageGluing.Frames.Sections.jetAt_mem_frameClass G W.axes (neckCore W a)
        (W.frames.transport a.val a.property)
        (W.frames.jet_le a.val a.property _ (closedStripValuePoint z).property)
    exact fun x hx ↦ hKU (closure_minimal hrange hSlice hx)
  · rintro ⟨q, x⟩ ⟨hq, hx⟩
    let Θ := cornerTwist (W.frames.transport a.val a.property)
    have hx' : Θ x ∈ ball (0 : Fibre) r := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 hx
    have hmem : ((q, L), Θ x) ∈ U₀ ×ˢ ball (0 : Fibre) r := ⟨hq, hx'⟩
    have hP := hUr hmem
    have hinj : Injective (fiberDerivative
        (JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramAmbient G φ W.axes) ((q.1, L), Θ x)) :=
      hP.1
    have hamb : JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramAmbient G φ W.axes ((q.1, L), Θ x) ∈
        sphereProductAmbientOpen (Dart E) := hP.2
    show Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a)) (q.1, Θ x)) ∧
      mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a) (q.1, Θ x) ∈ sphereProductAmbientOpen (Dart E)
    refine ⟨?_, ?_⟩
    · rw [← JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.fiberDerivative_paramAmbient_core G φ W.axes
        (neckCore W a)]
      exact hinj
    · rw [← JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramAmbient_core G φ W.axes (neckCore W a)]
      exact hamb

/-! ## Joint continuity on the cylinder -/

section Gauge

variable (a : NeckRay W) (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "Src" => StripW1p δ (twistedPlanes W a) 4
local notation "Parameters" => RestoredBanachParameter Src Jet Fibre

/-- The norm of the literal state reached through the gauge is jointly continuous (it is the norm of the forward
ambient reader in the fixed raw-jet completion). -/
theorem continuous_norm_intoLiteral :
    Continuous (fun q : A.neighborhood × Src ↦ ‖intoLiteral W a A q.1 q.2‖) := by
  have h1 : Continuous (fun q : A.neighborhood × Src ↦ A.forwardAmbient 4 q.1 (q.2 : Jets)) :=
    ((A.continuous_ambient 4).1.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  refine h1.norm.congr fun q ↦ ?_
  rw [intoLiteral, ContinuousLinearEquiv.trans_apply, norm_literalSourceTwist]
  have h := DFunLike.congr_fun (A.sourceEquiv_forwardAmbient q.1 δ hw.1.le 4) q.2
  change (((A.gauge q.1).sourceEquiv δ hw.1.le 4 q.2 : StripW1p δ (twistedPlanes W q.1.val) 4) : Jets) =
    A.forwardAmbient 4 q.1 (q.2 : Jets) at h
  change ‖A.forwardAmbient 4 q.1 (q.2 : Jets)‖ =
    ‖(((A.gauge q.1).sourceEquiv δ hw.1.le 4 q.2 : StripW1p δ (twistedPlanes W q.1.val) 4) : Jets)‖
  rw [h]

section Cylinder

variable {U : Set (RoundGraphSpatialJetFeatures E)} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
  (hCylinder : U ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r ⊆ fixedReferenceCoefficientDomain φ W a)

/-- The jointly smooth Banach form of the restored equation on the cylinder `U ×ˢ ball 0 r`. -/
def cylinderEquation : Parameters × Src → StripLp (E := Fibre) 4 :=
  restoredBanachEquation (fixedReferencePrincipal φ W a) (fiberHadamardFactor (fixedReferenceResidual φ W a)) U r
    ((contDiffOn_fixedReferencePrincipal φ W a).mono hCylinder).continuousOn
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr)
      ((contDiffOn_fixedReferenceResidual φ W a).mono hCylinder)).continuousOn

theorem continuousAt_cylinderEquation (q₀ : Parameters × Src)
    (hq₀ : q₀ ∈ restoredParameterDomain (X := Src) (V := Fibre) U r) :
    ContinuousAt (cylinderEquation φ W a hU hr hCylinder) q₀ :=
  (contDiffOn_restoredBanachEquation (X := Src) hU ((contDiffOn_fixedReferencePrincipal φ W a).mono hCylinder)
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr)
      ((contDiffOn_fixedReferenceResidual φ W a).mono hCylinder))).continuousOn.continuousAt
    ((isOpen_restoredParameterDomain (X := Src) (V := Fibre) hU r).mem_nhds hq₀)

theorem pulledRestoredEquation_eq_cylinderEquation (R : A.neighborhood) (x : Src)
    (hx : intoLiteral W a A R x ∈ (W.restored R.val.val R.val.property).nativeChart.region)
    (hD : (ordinaryRestoredParameter φ W a A R, x) ∈ restoredParameterDomain (X := Src) (V := Fibre) U r) :
    pulledRestoredEquation W a A R x =
      cylinderEquation φ W a hU hr hCylinder (ordinaryRestoredParameter φ W a A R, x) :=
  ordinaryRestoredEquation_eq_banach φ W a A hU hr hCylinder R x hx hD

end Cylinder

theorem mem_restoredParameterDomain_of_value {U : Set Jet} {r : ℝ} (R₀ : A.neighborhood) (x₀ : Src)
    (hBg : fixedReferenceBackground φ W a R₀.val ∈ boundedCompositionDomain U)
    (hValue : ‖gaugedTwistedValue W a A R₀ x₀‖ < r) :
    (ordinaryRestoredParameter φ W a A R₀, x₀) ∈ restoredParameterDomain (X := Src) (V := Fibre) U r := by
  change spatialGluingParameterPair (fixedReferenceBackground φ W a R₀.val)
    (gaugedTwistedValue W a A R₀ x₀) ∈ boundedCompositionDomain (U ×ˢ ball (0 : Fibre) r)
  exact spatialGluingParameterPair_mem_domain hBg (mem_ball_zero_iff.2 hValue)

theorem continuousAt_ordinaryRestoredParameter (hW : NeckContinuousFrames W)
    {U : Set Jet} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    (hCylinder : U ×ˢ ball (0 : Fibre) r ⊆ fixedReferenceCoefficientDomain φ W a)
    (R₀ : A.neighborhood) (hBg : fixedReferenceBackground φ W a R₀.val ∈ boundedCompositionDomain U) :
    ContinuousAt (ordinaryRestoredParameter φ W a A) R₀ := by
  have hN₀ : IsOpen ((fixedReferenceBackground φ W a) ⁻¹' boundedCompositionDomain U) :=
    (isOpen_boundedCompositionDomain hU).preimage (continuous_fixedReferenceBackground φ W hW a)
  have hOffset := continuousOn_literalTwistedOffset φ W a hW
    (N := (fixedReferenceBackground φ W a) ⁻¹' boundedCompositionDomain U) (fun R hR ↦
    (fiberFeatureBackground_mem_domain (V := Fibre) (fixedReferenceBackground φ W a R) hR hr).trans hCylinder)
  have hN₁ : IsOpen ((Subtype.val : A.neighborhood → NeckRay W) ⁻¹'
      ((fixedReferenceBackground φ W a) ⁻¹' boundedCompositionDomain U)) :=
    hN₀.preimage continuous_subtype_val
  have hp : ContinuousOn (ordinaryRestoredParameter φ W a A) ((Subtype.val : A.neighborhood → NeckRay W) ⁻¹'
      ((fixedReferenceBackground φ W a) ⁻¹' boundedCompositionDomain U)) :=
    continuousOn_ordinaryRestoredParameter φ W a A hW
      (hOffset.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx))
  exact hp.continuousAt (hN₁.mem_nhds hBg)

/-- **Joint continuity at a state of a cylinder.** For a cylinder `U ×ˢ ball 0 r` in the fixed-reference coefficient
domain at `a` and a radius `ρ` whose closed ball lies in the coordinate region at every neck, the pulled restored
equation is jointly continuous in `(R, x)` at every `(R₀, x₀)` whose background lies in the composition domain of `U`,
whose bounded value has sup norm `< r` and whose literal state has norm `< ρ`. -/
theorem continuousAt_pulledRestoredEquation (hW : NeckContinuousFrames W)
    {U : Set Jet} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    (hCylinder : U ×ˢ ball (0 : Fibre) r ⊆ fixedReferenceCoefficientDomain φ W a)
    {ρ : ℝ} (hRegion : ∀ R : NeckRay W,
      closedBall (0 : StripW1p δ (literalPlanes W R) 4) ρ ⊆ (W.restored R.val R.property).nativeChart.region)
    (R₀ : A.neighborhood) (x₀ : Src)
    (hBg : fixedReferenceBackground φ W a R₀.val ∈ boundedCompositionDomain U)
    (hValue : ‖gaugedTwistedValue W a A R₀ x₀‖ < r)
    (hState : ‖intoLiteral W a A R₀ x₀‖ < ρ) :
    ContinuousAt (fun q : A.neighborhood × Src ↦ pulledRestoredEquation W a A q.1 q.2) (R₀, x₀) := by
  have hpc : ContinuousAt (ordinaryRestoredParameter φ W a A) R₀ :=
    continuousAt_ordinaryRestoredParameter φ W a A hW hU hr hCylinder R₀ hBg
  have hP₀ := mem_restoredParameterDomain_of_value φ W a A (r := r) R₀ x₀ hBg hValue
  have hΦ₁ : ContinuousAt (fun q : A.neighborhood × Src ↦ ordinaryRestoredParameter φ W a A q.1) (R₀, x₀) :=
    ContinuousAt.comp (g := ordinaryRestoredParameter φ W a A) (f := Prod.fst) hpc continuousAt_fst
  have hΦ : ContinuousAt (fun q : A.neighborhood × Src ↦ (ordinaryRestoredParameter φ W a A q.1, q.2))
      (R₀, x₀) :=
    hΦ₁.prodMk continuousAt_snd
  have hLΦ : ContinuousAt (fun q : A.neighborhood × Src ↦
      cylinderEquation φ W a hU hr hCylinder (ordinaryRestoredParameter φ W a A q.1, q.2)) (R₀, x₀) :=
    ContinuousAt.comp (g := cylinderEquation φ W a hU hr hCylinder)
      (f := fun q : A.neighborhood × Src ↦ (ordinaryRestoredParameter φ W a A q.1, q.2))
      (continuousAt_cylinderEquation φ W a hU hr hCylinder _ hP₀) hΦ
  have h2 : ∀ᶠ q in 𝓝 (R₀, x₀),
      (ordinaryRestoredParameter φ W a A q.1, q.2) ∈ restoredParameterDomain (X := Src) (V := Fibre) U r :=
    hΦ.preimage_mem_nhds ((isOpen_restoredParameterDomain (X := Src) (V := Fibre) hU r).mem_nhds hP₀)
  have h3 : ∀ᶠ q in 𝓝 (R₀, x₀), ‖intoLiteral W a A q.1 q.2‖ < ρ :=
    ((continuous_norm_intoLiteral φ W a A).continuousAt (x := (R₀, x₀))).eventually (gt_mem_nhds hState)
  have hEv : ∀ᶠ q in 𝓝 (R₀, x₀),
      cylinderEquation φ W a hU hr hCylinder (ordinaryRestoredParameter φ W a A q.1, q.2) =
        pulledRestoredEquation W a A q.1 q.2 := by
    filter_upwards [h2, h3] with q hq2 hq3
    exact (pulledRestoredEquation_eq_cylinderEquation φ W a A hU hr hCylinder q.1 q.2
      (hRegion q.1.val (mem_closedBall_zero_iff.2 hq3.le)) hq2).symm
  exact hLΦ.congr hEv

/-- **The bounded value at the base of a gauge family.** The base gauge is the identity, so the gauged twisted value
at the base is the base reader of the same tube; its sup norm is at most `c ‖x‖` for every bound `c` of that tube's
value reader. -/
theorem norm_gaugedTwistedValue_base_le {c : ℝ}
    (hc : ‖(W.restored a.val a.property).coefficientSection.tube.fullBoundedValue‖ ≤ c) (x : Src) :
    ‖gaugedTwistedValue W a A ⟨a, A.base_mem⟩ x‖ ≤ c * ‖x‖ := by
  have hc0 : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans hc
  have hnorm : ‖literalCoefficientState W a (literalSourceTwist W a x)‖ = ‖x‖ := by
    have h1 : ‖literalCoefficientState W a (literalSourceTwist W a x)‖ = ‖literalSourceTwist W a x‖ := by
      change ‖((literalCoefficientState W a (literalSourceTwist W a x)).val : Jets)‖ =
        ‖((literalSourceTwist W a x).val : Jets)‖
      rw [literalCoefficientState_val]
    rw [h1, norm_literalSourceTwist]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hc0 (norm_nonneg _))).2 fun z ↦ ?_
  have hfw : A.forwardField ⟨a, A.base_mem⟩ z = 1 := by
    rw [A.forward_apply, A.base_forward]
  simp only [gaugedTwistedValue, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.applyCLM_apply]
  rw [hfw, one_apply_eq_self]
  change ‖(cornerTwist (W.frames.transport a.val a.property)).symm
    ((W.restored a.val a.property).coefficientSection.tube.fullBoundedValue
      (literalCoefficientState W a (literalSourceTwist W a x)) z)‖ ≤ c * ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  calc ‖(W.restored a.val a.property).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState W a (literalSourceTwist W a x)) z‖
      ≤ ‖(W.restored a.val a.property).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState W a (literalSourceTwist W a x))‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ z
    _ ≤ ‖(W.restored a.val a.property).coefficientSection.tube.fullBoundedValue‖ *
          ‖literalCoefficientState W a (literalSourceTwist W a x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ c * ‖x‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end Gauge

end JainFirst.Unconditional.StageCoherentCorrections

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.exists_uniformCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.exists_uniformCylinder

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.continuousAt_pulledRestoredEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.continuousAt_pulledRestoredEquation
