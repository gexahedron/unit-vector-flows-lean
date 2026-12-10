module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# Exact conjugacy of the original continuation state derivatives

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

This combines the derived four-term geometric first-jet identity with the
derived arbitrary-state formula for each original relative section. The
source and target equivalences are the actual bounded readout maps at the
same C,x,C',y and δ. Both charts represent the same whole native solution
at the same actual family parameter. No preglue/collar or neck-uniform
comparison is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis (HilbertParameters)
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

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
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

local instance readoutConjugacyFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance readoutConjugacyFibreComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

local instance readoutConjugacyJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local instance readoutConjugacyJetYProper : ProperSpace (Y × (Point →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × (Point →L[ℝ] Y))

variable
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input output}
  {C' : RetainedNativeChart (Z := Y × (Point →L[ℝ] Y)) family δ
    lower upper lowerBrane upperBrane input output}
  {x : StripW1p δ C.planes 4} {y : StripW1p δ C'.planes 4}

/-- Exact equality of the literal original relative state derivatives,
through the two constructed completed readout equivalences. All analytic
and first-jet inputs are derived; no conjugacy is an input premise. -/
theorem continuationReadout_originalDerivative_intertwines
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ) (hδ : 0 ≤ δ) :
    let gx := g.atNativeSolution hx v hMap hEnd
    let gy := g'.atNativeSolution hy v hMap' hEnd
    let hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
    (fderiv ℝ (fun q ↦ C'.sectionMap (q, a)) y).comp
        (retainedReadoutSourceEquiv gx gy hSame hδ).toContinuousLinearMap =
      (retainedReadoutTargetEquiv gx gy hSame).toContinuousLinearMap.comp
        (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x) := by
  dsimp only
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  have hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
  let F := retainedReadoutFibreMap gx gy hSame
  have hSymbol := continuationReadout_geometricFirstJet_ae
    hω g g' hx hy v hMap hMap' hEnd hδ
  change (fderiv ℝ (fun q ↦ C'.sectionMap (q, a)) y).comp (F.sourceMap δ 4) =
    (F.targetMap 4).comp (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x)
  ext1 b
  let c := F.sourceMap δ 4 b
  apply Lp.ext
  filter_upwards [retainedContinuation_state_fderiv_ae C' a y (C'.tube.core_subset_region hy) c,
    retainedContinuation_state_fderiv_ae C a x (C.tube.core_subset_region hx) b,
    stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound
      δ C.planes C'.planes F.mapsPlanes 4 b,
    F.targetMap_ae 4 (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x b),
    hSymbol] with z hnew hold hraw htarget hsym
  change c.val z = stripFibreJetField F.toFun z (b.val z) at hraw
  change fderiv ℝ (fun q ↦ C'.sectionMap (q, a)) y c z =
    F.targetMap 4 (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x b) z
  rw [hnew, hraw, htarget, hold]
  exact hsym _

/-- Regularity transfers between the two original coordinate descriptions
of this same continuation component, via the genuine completed conjugacy. -/
theorem continuationReadout_originalDerivative_surjective_iff
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ) (hδ : 0 ≤ δ) :
    Surjective (fderiv ℝ (fun q ↦ C'.sectionMap (q, a)) y) ↔
      Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x) := by
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  have hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
  let e := retainedReadoutSourceEquiv gx gy hSame hδ
  let t := retainedReadoutTargetEquiv gx gy hSame
  let D := fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x
  let D' := fderiv ℝ (fun q ↦ C'.sectionMap (q, a)) y
  have hc := continuationReadout_originalDerivative_intertwines
    hω g g' hx hy v hMap hMap' hEnd hδ
  have heq (b : StripW1p δ C.planes 4) : D' (e b) = t (D b) :=
    DFunLike.congr_fun hc b
  constructor
  · intro hD' f
    obtain ⟨c, hc⟩ := hD' (t f)
    obtain ⟨b, rfl⟩ := e.surjective c
    exact ⟨b, t.injective ((heq b).symm.trans hc)⟩
  · intro hD f
    obtain ⟨g, rfl⟩ := t.surjective f
    obtain ⟨b, hb⟩ := hD g
    exact ⟨e b, (heq b).trans (congrArg t hb)⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
