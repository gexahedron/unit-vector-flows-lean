module

public import JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
UNCOMPILED research candidate; no compiler or fresh audit acceptance.

The actual full state coefficients at the same native zero are conjugate
at every directional slope. The original charts may both be off centre.
The bounded inverse fibre fields are constructed from their retained
readouts and the actual native end jets. Their unweighted completions retain
both derivative slots. No directional Fredholm or inverse is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E A X Y H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval,M)}
  {incl : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A}

local instance directionalReadoutFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E
local instance directionalReadoutFibreComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
local instance directionalReadoutJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))
local instance directionalReadoutJetYProper : ProperSpace (Y × (Point →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × (Point →L[ℝ] Y))

/-- Actual bounded state symbols and exact all-slope unweighted conjugacy.
The two symbols and both original readout fields are fixed before the slope.
This retains the actual C,x,C',y and family parameter, rather than identifying
a selected regular witness with its chart centre. -/
theorem exists_continuationReadout_directionalCoefficients
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane input output}
    {C' : RetainedNativeChart (Z := Y × (Point →L[ℝ] Y)) family δ
      lower upper lowerBrane upperBrane input output}
    {x : StripW1p δ C.planes 4} {y : StripW1p δ C'.planes 4}
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry (X := X) incl C)
    (g' : ChartReadoutGeometry (X := Y) incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ) (hδ : 0 ≤ δ) :
    let gx := g.atNativeSolution hx v hMap hEnd
    let gy := g'.atNativeSolution hy v hMap' hEnd
    let hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
    let F := retainedReadoutFibreMap gx gy hSame
    ∃ N N' : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ j : E × E × E,
        N z j = spatialCoefficientFirstJet
          (fun p ↦ C.coefficients.principal (a,p))
          (fun p ↦ C.coefficients.zeroth (a,p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q)
            Floer.closedStrip z (0,1)) j) ∧
      (∀ᵐ z ∂ν, ∀ j : E × E × E,
        N' z j = spatialCoefficientFirstJet
          (fun p ↦ C'.coefficients.principal (a,p))
          (fun p ↦ C'.coefficients.zeroth (a,p)) (C'.coefficients.background z)
          (C'.tube.fullBoundedValue y z)
          (fderivWithin ℝ (fun q ↦ C'.tube.fullBoundedValue y q)
            Floer.closedStrip z (0,1)) j) ∧
      fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x = stripJetOperator δ C.planes 4 N ∧
      fderiv ℝ (fun q ↦ C'.sectionMap (q,a)) y = stripJetOperator δ C'.planes 4 N' ∧
      (∀ᵐ z ∂ν, ∀ w : E, N z (0,w,0) = w) ∧
      (∀ᵐ z ∂ν, ∀ w : E, N' z (0,w,0) = w) ∧
      ∀ α : ℝ,
        (∀ᵐ z ∂ν, ∀ j : E × E × E,
          stripDirectionalSymbol N' α z (stripFibreJetField F.toFun z j) =
            F.toFun z (stripDirectionalSymbol N α z j)) ∧
        (stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N' α)).comp
            (F.sourceMap 0 4) =
          (F.targetMap 4).comp
            (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)) ∧
        ((stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N' α)).IsFredholm ↔
          (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm) ∧
        (Surjective (stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N' α)) ↔
          Surjective (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α))) := by
  dsimp only
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  have hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
  let F := retainedReadoutFibreMap gx gy hSame
  let B := retainedReadoutFibreMap gy gx hSame.symm
  have hBF := retainedReadoutFibreMap_leftInverse_ae gx gy hSame
  have hFB := retainedReadoutFibreMap_leftInverse_ae gy gx hSame.symm
  obtain ⟨N,hN,hD,hLong⟩ := gx.exists_stateCoefficient hδ a
  obtain ⟨N',hN',hD',hLong'⟩ := gy.exists_stateCoefficient hδ a
  have hRaw : ∀ᵐ z ∂ν, ∀ j : E × E × E,
      N' z (stripFibreJetField F.toFun z j) = F.toFun z (N z j) := by
    filter_upwards [hN,hN',Floer.openStrip_ae] with z hn hn' hz j
    rw [hn',hn]
    exact continuationReadout_geometricFirstJet hω g g' hx hy v
      hMap hMap' hEnd hz j
  refine ⟨N,N',hN,hN',hD,hD',hLong,hLong',?_⟩
  intro α
  have hDirectional : ∀ᵐ z ∂ν, ∀ j : E × E × E,
      stripDirectionalSymbol N' α z (stripFibreJetField F.toFun z j) =
        F.toFun z (stripDirectionalSymbol N α z j) := by
    filter_upwards [hRaw,stripDirectionalSymbol_ae N α,stripDirectionalSymbol_ae N' α]
      with z hraw hn hn' j
    rw [hn',hraw,hn,map_sub,map_smul]
    rw [stripFibreJetField_apply]
  have hConjugacy := stripJetOperator_intertwines_fibreMap
    0 C.planes C'.planes 4 F
    (stripDirectionalSymbol N α) (stripDirectionalSymbol N' α) hDirectional
  let _ : CompleteSpace (StripW1p 0 C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let _ : CompleteSpace (StripW1p 0 C'.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let e := F.sourceEquiv B hBF hFB 0 le_rfl 4
  let t := F.targetEquiv B hBF hFB 4
  let D := stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)
  let D' := stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N' α)
  have hAt (b : StripW1p 0 C.planes 4) : D' (e b) = t (D b) :=
    DFunLike.congr_fun hConjugacy b
  have hBack : D =
      t.symm.toContinuousLinearMap.comp (D'.comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro b
    change D b = t.symm (D' (e b))
    rw [hAt,t.symm_apply_apply]
  have hForward : D' =
      t.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro b
    change D' b = t (D (e.symm b))
    simpa only [e.apply_symm_apply] using hAt (e.symm b)
  have hFred : D'.IsFredholm ↔ D.IsFredholm := by
    constructor
    · intro h
      rw [hBack]
      exact t.symm.isFredholm.comp (h.comp e.isFredholm)
    · intro h
      rw [hForward]
      exact t.isFredholm.comp (h.comp e.symm.isFredholm)
  exact ⟨hDirectional,hConjugacy,hFred,
    surjective_stripJetOperator_iff_of_fibreGauge 0 le_rfl C.planes C'.planes
      4 F B hBF hFB (stripDirectionalSymbol N α) (stripDirectionalSymbol N' α)
      hDirectional⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
