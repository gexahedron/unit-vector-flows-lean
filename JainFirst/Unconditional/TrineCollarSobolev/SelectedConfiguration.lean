module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill

/-! Exact marked native configuration of every originally chosen trine
collar parameter, with the originally retained two end gaps. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
  JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε : ℝ} {rate δ : ℝ} {hδ : 0 < δ}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily C hδ)
  (b : TrineHeightBrokenConfigurations (F.data a))
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)
  (gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ)
  (hAcceptance : PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap)

local notation "G" => NativeRetainedUnaryGeometry.Trine.geometry F a
local notation "hMark" => (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true)
local notation "hClosed" => NativeRetainedUnaryGeometry.Trine.label_closed
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t
local notation "hrNeck" => K.original_neck_le.trans (rNeck).property.le

include hAcceptance in
/-- No repeat selection of end gaps: both bounds come from the very same
stored regularity packet which supplied the original local-S source. -/
theorem originalTrineCollarWeight_below_pairGap :
    AdmissibleWeight δ (min (gap b.1) (gap b.2.1)) := by
  obtain ⟨_,_,_,_,_,_,_,hEnd,_⟩ := hAcceptance
  exact ⟨(hEnd b.1).1.1,lt_min (hEnd b.1).1.2 (hEnd b.2.1).1.2⟩

/-- The genuine marked configuration obtained from the retained collar
strip, its own nonstationarity proof, and the actual chosen unary domain. -/
def trineOriginalUnaryConfiguration :=
  unaryConfigurationOfStrip G false true b.1 b.2.1 hMark d
    (hClosed false) (hClosed true) ⟨K.nativeStrip b t,K.nonstationary b rNeck⟩

/-- Literal native map readback: the frame-bearing map is the original
configuration's solution on its entire punctured closed source. -/
theorem trineOriginalUnaryConfiguration_readback :
    let U := trineOriginalUnaryConfiguration K b t d
    U.val.1 = d ∧
      EqOn U.val.2.solution.toFun
        (stripMap (C.regionalZero b (rNeck).val hrNeck).physicalMap ∘ unaryStripCoordinate d) d.surface := by
  let v : {v : Strip (F.data a) b.1 b.2.1 // v.Nonstationary} :=
    ⟨K.nativeStrip b t,K.nonstationary b rNeck⟩
  let U := trineOriginalUnaryConfiguration K b t d
  have hd : U.val.1 = d :=
    (unaryConfigurationOfStrip_readback G false true b.1 b.2.1 hMark d
      (hClosed false) (hClosed true) v).1
  have hv : (unaryConfigurationStrip G false true b.1 b.2.1 hMark U).val.map = v.val.map :=
    unaryConfigurationStrip_ofStrip_map G false true b.1 b.2.1 hMark d
      (hClosed false) (hClosed true) v
  refine ⟨hd,fun z hz ↦ ?_⟩
  have hp := unaryStripCoordinate_mem d hz
  have h := (unaryConfigurationStrip_readback G false true b.1 b.2.1 hMark U).2.2.2 hp
  change stripMap (unaryConfigurationStrip G false true b.1 b.2.1 hMark U).val.map
    (unaryStripCoordinate d z) =
      U.val.2.solution.toFun (unaryFullStripChart U.val.1 (unaryStripCoordinate d z)) at h
  have hzEq : unaryFullStripChart U.val.1 (unaryStripCoordinate d z) = z :=
    (congrArg (fun D' ↦ unaryFullStripChart D' (unaryStripCoordinate d z)) hd).trans
      (unaryStripChart_coordinate d hz)
  rw [hv, hzEq] at h
  exact h.symm

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnaryConfiguration_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnaryConfiguration_readback
