module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The same recovered original weighted state satisfies the unchanged
completed equation when the represented map is an actual zero-H strip.
No new equation or nonlinear chart is substituted. -/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology JainFirst.NativeInterface.V2
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

local notation "feature" => (cobordismFixedBoundaryFeature i u.map F.matrix)
local notation "centre" => (fun q : Square ↦ i (u.map q))

local notation "Point" => (ℝ × ℝ)
local notation "planes[" h₀ "," h₁ "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u.map F.matrix

local instance mixedStageCobordismRelativePhaseWeightedZeroExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

open MeasureTheory
open scoped BoundedContinuousFunction

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance mixedStageCobordismRelativePhaseWeightedZeroOperatorFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseWeightedZeroFeatureFinite : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseWeightedZeroJetsProper : ProperSpace Jets :=
  FiniteDimensional.proper ℝ Jets

omit [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] in
private theorem mixedStageCobordismRelativePhase_physicalResidual_fibre
    (Λ : Features × E → W) (J : ℝ × W → W →L[ℝ] W)
    (b : Jets × E) (Dξ : Point →L[ℝ] E)
    (hb : cobordismFixedBoundary_valueFeature b ∈ cobordismFixedBoundary_readoutDomain Λ) :
    Dξ ds + cobordismFixedBoundary_principal Λ J b (Dξ dt) +
      cobordismFixedBoundary_zerothResidual Λ J b =
    cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature b)
      (fderiv ℝ Λ (cobordismFixedBoundary_valueFeature b) (b.1.2 ds,Dξ ds) +
        J (cobordismFixedBoundary_timedValue Λ b)
          (fderiv ℝ Λ (cobordismFixedBoundary_valueFeature b) (b.1.2 dt,Dξ dt))) := by
  let p := cobordismFixedBoundary_valueFeature b
  let L := cobordismFixedBoundary_globalReadout Λ p
  let V := fiberDerivative Λ p
  let d := fderiv ℝ Λ p
  let j := J (cobordismFixedBoundary_timedValue Λ b)
  have hL (v : E) : L (V v) = v :=
    cobordismFixedBoundary_globalReadout_left hb v
  have hSplit (q : Features) (v : E) : d (q,v) = d (q,0) + V v := by
    have hh : (q,v) = ((q,0) : Features × E) + (0,v) := by simp
    rw [hh,map_add]
    rfl
  change Dξ ds + L (j (V (Dξ dt))) +
    L (d (b.1.2 ds,0) + j (d (b.1.2 dt,0))) =
      L (d (b.1.2 ds,Dξ ds) + j (d (b.1.2 dt,Dξ dt)))
  rw [hSplit (b.1.2 ds) (Dξ ds),hSplit (b.1.2 dt) (Dξ dt)]
  simp only [map_add,hL]
  abel

omit [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- An already recovered smooth coordinate field of a genuine actual
strip is an exact zero of the original completed fixed-boundary section. -/
theorem mixedStageCobordismRelativePhase_sectionZero_of_actualWeightedMap
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {P : Bool → ℝ → Submodule ℝ E}
    (C : CobordismFixedBoundarySpatialSectionData A T δ P)
    (v : Strip A input output)
    (b : StripW1p δ P 4) (hb : b ∈ C.S.region)
    (hSmooth : ContDiffOn ℝ ∞ (C.S.fullBoundedValue b : Point → E) closedStrip)
    (hValue : ∀ z ∈ closedStrip, C.S.fullBoundedValue b z ∈ ball (0 : E) T.radius ∧
      T.tube ((stripParameter z.1,chordParameter z.2),C.S.fullBoundedValue b z) = stripMap v.map z) :
    C.sectionMap b = 0 := by
  let ξ := (C.S.fullBoundedValue b : Point → E)
  let Λ := T.smoothReadout
  let J := spatialAmbientStructure i C.normalize A.complexStructure
  have hRaw := C.S.fullBoundedValue_rawJet_of_contDiffOn hδ b hSmooth
  have hBase (z : Point) (hz : z ∈ closedStrip) : C.zerothResidual (C.background z,0) = 0 := by
    rw [C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hAE := C.S.spatialSection_smoothCore C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth C.background_mem hBase ξ b hb hSmooth hRaw
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hAE,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hClosed : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hNear : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hy ↦ Ioo_subset_Icc_self hy)
  have hΛ (w : Point) (hw : w ∈ closedStrip) : Λ (χ w,ξ w) = i (stripMap v.map w) := by
    have he := (T.exact_readout (stripParameter w.1,chordParameter w.2) (ξ w) (hValue w hw).1).symm
    rw [(hValue w hw).2] at he
    exact he
  have he : (Λ ∘ (fun w : Point ↦ (χ w,ξ w))) =ᶠ[𝓝 z] i ∘ stripMap v.map := by
    filter_upwards [hNear] with w hw
    exact hΛ w hw
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hχd := ((hχ z hClosed).contDiffAt hNear).differentiableAt (by simp)
  have hξd := ((hSmooth z hClosed).contDiffAt hNear).differentiableAt (by simp)
  have hOpen (a : Point) :
      fderiv ℝ (i ∘ stripMap v.map) z a =
        fderiv ℝ Λ (χ z,ξ z) (fderivWithin ℝ χ closedStrip z a,fderivWithin ℝ ξ closedStrip z a) := by
    have hf := (T.readout_smooth.differentiable (by simp) (χ z,ξ z)).hasFDerivAt.comp z
      (hχd.hasFDerivAt.prodMk hξd.hasFDerivAt)
    have hcomp := he.fderiv_eq.symm.trans hf.fderiv
    calc
      _ = ((fderiv ℝ Λ (χ z,ξ z)).comp ((fderiv ℝ χ z).prod (fderiv ℝ ξ z))) a :=
        DFunLike.congr_fun hcomp a
      _ = _ := by
        simp only [fderivWithin_of_mem_nhds hNear,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  have hPhys (a : Point) :
      fderiv ℝ (i ∘ stripMap v.map) z a =
        mfderiv I 𝓘(ℝ, W) i (stripMap v.map z) (mfderiv 𝓘(ℝ, Point) I (stripMap v.map) z a) := by
    have hh := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (((v.smooth z hClosed).contMDiffAt hNear).mdifferentiableAt (by simp)) a
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hPhysZero :
      fderiv ℝ (i ∘ stripMap v.map) z ds +
        J (z.2,i (stripMap v.map z)) (fderiv ℝ (i ∘ stripMap v.map) z dt) = 0 := by
    have hEq := v.equation z hz
    rw [stripTimeDerivative,show (fun y ↦ A.hamiltonian (z.2,y)) = fun _ ↦ 0 from funext (hZero z.2),
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero] at hEq
    let m := stripMap v.map z
    let d : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap v.map) z
    let pAmbient : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i m
    let J₀ : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2,m)
    have hJ : J (z.2,i m) (pAmbient (d dt)) = pAmbient (J₀ (d dt)) :=
      spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure
        C.O_open i.contMDiff C.normalize_smooth (fun y _ ↦ C.ambientInclusion (mem_range_self y))
        C.normalize_left z.2 m (d dt)
    rw [hPhys ds,hPhys dt]
    change pAmbient (d ds) + J (z.2,i m) (pAmbient (d dt)) = 0
    rw [hJ,← map_add,show d ds + J₀ (d dt) = 0 from hEq,map_zero]
  let p : Jets × E := (C.background z,ξ z)
  have hp : cobordismFixedBoundary_valueFeature p = (χ z,ξ z) := by
    change ((C.background z).1,ξ z) = (χ z,ξ z)
    rw [C.background_exact z hClosed]
    rfl
  have hTime : cobordismFixedBoundary_timedValue Λ p = (z.2,i (stripMap v.map z)) := by
    change ((C.background z).1.1,Λ (cobordismFixedBoundary_valueFeature p)) = _
    rw [hp,hΛ z hClosed,C.background_exact z hClosed]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hClosed)) rfl
  have hd (a : Point) : (C.background z).2 a = fderivWithin ℝ χ closedStrip z a := by
    rw [C.background_exact z hClosed]
    rfl
  have hDom : cobordismFixedBoundary_valueFeature p ∈ cobordismFixedBoundary_readoutDomain Λ := by
    rw [hp]
    exact T.readout_deriv_injective (stripParameter z.1,chordParameter z.2) (ξ z) (hValue z hClosed).1
  have hResidual :
      fderivWithin ℝ ξ closedStrip z ds + C.principal p (fderivWithin ℝ ξ closedStrip z dt) +
        C.zerothResidual p = 0 := by
    rw [C.principal_eq,C.zerothResidual_eq]
    change fderivWithin ℝ ξ closedStrip z ds + cobordismFixedBoundary_principal Λ J p
      (fderivWithin ℝ ξ closedStrip z dt) + cobordismFixedBoundary_zerothResidual Λ J p = 0
    rw [mixedStageCobordismRelativePhase_physicalResidual_fibre Λ J p _ hDom,hTime,hp,hd ds,hd dt,
      ← hOpen ds,← hOpen dt,hPhysZero,map_zero]
  change ((C.sectionMap b : StripLp (E := E) 4) : Point → E) z =
    Real.exp (δ * |z.1|) •
      (fderivWithin ℝ ξ closedStrip z ds + C.principal p (fderivWithin ℝ ξ closedStrip z dt) +
        C.zerothResidual p) at hFormula
  rw [hFormula,hResidual,smul_zero,Pi.zero_apply]

/-- All sufficiently close genuine zero-H strips lift to exact zeros
of the very same original completed section. No weighted inverse
continuity, converse weak regularity, or smooth quotient is inferred. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedSectionZero
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate) :
    ∃ ε > (0 : ℝ), ∀ v : Strip A input output,
      (∀ q : Square, ‖i (v.map q) - centre q‖ < ε) →
      ∃ b : StripW1p δ planes[h₀,h₁] 4, b ∈ C.S.region ∧ C.S.map b = v.map ∧ C.sectionMap b = 0 := by
  obtain ⟨ε,hε,hLift⟩ := exists_mixedStageCobordismRelativePhaseWeightedMapRecovery
    u F hRange₀ hRange₁ h₀ h₁ hδ C x hEnds
  refine ⟨ε,hε,?_⟩
  intro v hv
  obtain ⟨b,hb,hMap,hSmooth,hValue⟩ := hLift v hv
  exact ⟨b,hb,hMap,mixedStageCobordismRelativePhase_sectionZero_of_actualWeightedMap
    u F hZero hδ₀ C v b hb hSmooth hValue⟩

end JainFirst.Pairwise
