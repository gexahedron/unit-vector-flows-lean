module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout
import all JainFirst.Pairwise.NativeTrineRestoredEquationModel
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes

/-!
The jointly smooth Banach equation agrees with the literal pullback of
the original restored-offset equation on its actual moving region. The
constant real twist is applied to every raw jet, both coefficient
functions, the offset, and the final L⁴ output.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "D" => Dart E
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => volume.restrict Floer.openStrip
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

local instance : ProperSpace (Jet × Fibre) := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ (D → M₃) := inferInstance
  let : FiniteDimensional ℝ (D → Fin 3 → ℝ) := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × ((D → Fin 3 → ℝ) × (D → M₃)))
    infer_instance
  let : FiniteDimensional ℝ Jet := by
    change FiniteDimensional ℝ (Features × (Features × Features))
    infer_instance
  exact FiniteDimensional.proper ℝ (Jet × Fibre)

theorem ordinaryRestoredEquation_eq_banach
    {U : Set Jet} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    (hCylinder : U ×ˢ ball (0 : Fibre) r ⊆ fixedReferenceCoefficientDomain φ W a)
    (R : A.neighborhood) (x : X)
    (hx : intoLiteral W a A R x ∈ (B R.val).nativeChart.region)
    (hDomain : (ordinaryRestoredParameter φ W a A R, x) ∈ restoredParameterDomain U r) :
    let g := fixedReferencePrincipal φ W a
    let f := fixedReferenceResidual φ W a
    let hg := (contDiffOn_fixedReferencePrincipal φ W a).mono hCylinder
    let hf := (contDiffOn_fixedReferenceResidual φ W a).mono hCylinder
    let hH := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r)
      (mem_ball_self hr) hf
    pulledRestoredEquation W a A R x =
      restoredBanachEquation g (fiberHadamardFactor f) U r hg.continuousOn hH.continuousOn
        (ordinaryRestoredParameter φ W a A R, x) := by
  dsimp only
  let N := B R.val
  let C := N.coefficientSection
  let q := FullPhysicalPreglue.core G (N.construction.physical G φ P)
  let G₀ := mixedStageCompatibleCoreSpatialPrincipal G φ N.auxiliaryAxes q (P.data stage).complexStructure
  let F₀ := mixedStageCompatibleCoreSpatialZerothResidual G φ N.auxiliaryAxes q (P.data stage).complexStructure
  let Θ := cornerTwist (T R.val)
  let w := intoLiteral W a A R x
  let w₀ := literalCoefficientState W R.val w
  let p := fixedReferenceBackground φ W a R.val
  let ξ := gaugedTwistedValue W a A R x
  let e := (literalTargetTwist W R.val).symm N.offset
  let g := fixedReferencePrincipal φ W a
  let f := fixedReferenceResidual φ W a
  have hg := (contDiffOn_fixedReferencePrincipal φ W a).mono hCylinder
  have hf := (contDiffOn_fixedReferenceResidual φ W a).mono hCylinder
  have hH := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r)
      (mem_ball_self hr) hf
  have hModel := NativeTrineRestoredEquation.equation_ae
    (fun p : RestoredBanachParameter X Jet Fibre ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) g (fiberHadamardFactor f) U r hg.continuousOn hH.continuousOn
    (ordinaryRestoredParameter φ W a A R) x hDomain
  change _ =ᵐ[ν] fun z ↦ e z + gaugedTwistedDs W a A R x z +
    g (p z, ξ z) (gaugedTwistedDt W a A R x z) +
      fiberHadamardFactor f (p z, ξ z) (gaugedTwistedD0 W a A R x z) at hModel
  have hx₀ : w₀ ∈ C.tube.region := (literalCoefficientState_mem_region W R.val w).2 hx
  have hSec := C.tube.spatialOffsetSection_ae C.background C.domain C.domain_open G₀ F₀
    C.principal_smooth C.residual_smooth N.offset N.offset_ae C.background_mem w₀ hx₀
  change (C.equation N.offset w₀ : Point → Fibre) =ᵐ[ν] fun z ↦
    (w₀.val z).2.1 + G₀ (C.background z, C.tube.fullBoundedValue w₀ z) (w₀.val z).2.2 +
      Real.exp (δ * |z.1|) • F₀ (C.background z, C.tube.fullBoundedValue w₀ z) at hSec
  rw [show C.equation N.offset w₀ = N.nativeChart.sectionMap w from
    literalCoefficientState_equation W R.val w, show w₀.val = w.val from
    literalCoefficientState_val W R.val w] at hSec
  apply Lp.ext
  filter_upwards [pulledRestoredEquation_ae W a A R x, hSec, hModel, gaugedTwistedValue_ae W a A R x,
    gaugedTwistedWeightedReaders_ae W a A R x, C.tube.fullBoundedValue_ae w₀,
    literalTargetTwist_symm_ae W R.val N.offset, N.offset_ae, Floer.openStrip_ae]
    with z hPull hRaw hM hVal hJets hUnweight hTwOff hOff hz
  rw [show w₀.val = w.val from literalCoefficientState_val W R.val w] at hUnweight
  change _ = Θ.symm (N.nativeChart.sectionMap w z) at hPull
  change ξ z = Θ.symm (C.tube.fullBoundedValue w₀ z) at hVal
  have hVal' : C.tube.fullBoundedValue w₀ z = Θ (ξ z) := by
    rw [hVal, LinearIsometryEquiv.apply_symm_apply]
  have hAd : (p z, ξ z) ∈ U ×ˢ ball (0 : Fibre) r := by
    have h := hDomain (subset_closure (mem_range_self z))
    simp only [restoredParameterFeatures, spatialGluingParameterPair_apply, ordinaryRestoredParameter] at h
    exact h
  have hAd₀ : (p z, (0 : Fibre)) ∈ U ×ˢ ball (0 : Fibre) r :=
    ⟨hAd.1, mem_ball_self hr⟩
  have hBg := fixedReferenceBackground_apply φ W a R.val z (Ioo_subset_Icc_self hz)
  have heBg := restoredCoefficients_eq_neckCore φ W R.val z (Ioo_subset_Icc_self hz) (Θ (ξ z))
  have he₀ := restoredCoefficients_eq_neckCore φ W R.val z (Ioo_subset_Icc_self hz) 0
  have heG := heBg.2.1
  have heF := heBg.2.2
  have heF₀ := he₀.2.2
  change G₀ (C.background z, Θ (ξ z)) = _ at heG
  change F₀ (C.background z, Θ (ξ z)) = _ at heF
  change F₀ (C.background z, 0) = _ at heF₀
  have hp : Θ.symm (G₀ (C.background z, C.tube.fullBoundedValue w₀ z) (w.val z).2.2) =
      g (p z, ξ z) (Θ.symm (w.val z).2.2) := by
    rw [hVal', heG, hBg]
    convert fixedReferencePrincipal_exact φ W a R.val (neckJet W R.val z) (ξ z)
      (Θ.symm (w.val z).2.2) (hBg ▸ hCylinder hAd) using 1
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hfVal : Θ.symm (F₀ (C.background z, C.tube.fullBoundedValue w₀ z)) = f (p z, ξ z) := by
    rw [hVal', heF, hBg]
    exact fixedReferenceResidual_exact φ W a R.val (neckJet W R.val z) (ξ z) (hBg ▸ hCylinder hAd)
  have hf0 : Θ.symm (F₀ (C.background z, 0)) = f (p z, 0) := by
    rw [heF₀, hBg]
    simpa only [map_zero] using fixedReferenceResidual_exact φ W a R.val (neckJet W R.val z) 0
      (hBg ▸ hCylinder hAd₀)
  have hOffset : e z = Real.exp (δ * |z.1|) • f (p z, 0) := by
    change e z = Θ.symm (N.offset z) at hTwOff
    rw [hTwOff, hOff, map_smul, hf0]
  have hξ : ξ z = Real.exp (-δ * |z.1|) • gaugedTwistedD0 W a A R x z := by
    rw [hVal, hUnweight, map_smul, hJets.2.2]
  have hMul : Real.exp (δ * |z.1|) * Real.exp (-δ * |z.1|) = 1 := by
    rw [← Real.exp_add, show δ * |z.1| + -δ * |z.1| = 0 by ring, Real.exp_zero]
  have hLower : fiberHadamardFactor f (p z, ξ z) (gaugedTwistedD0 W a A R x z) =
      Real.exp (δ * |z.1|) • (f (p z, ξ z) - f (p z, 0)) := by
    rw [sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : Fibre) r)
      (mem_ball_self hr) hf hAd.1 hAd.2, hξ, map_smul, smul_smul, hMul, one_smul]
  rw [hPull, hRaw, map_add, map_add, map_smul, hp, hfVal, ← hJets.1, ← hJets.2.1,
    restoredBanachEquation, hM, hOffset, hLower, smul_sub]
  abel

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ordinaryRestoredEquation_eq_banach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ordinaryRestoredEquation_eq_banach
