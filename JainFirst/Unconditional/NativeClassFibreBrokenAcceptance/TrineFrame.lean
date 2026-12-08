module

public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.TrineCollarSobolev.ConfiguredTarget
import all JainFirst.Unconditional.BrokenEndAcceptance.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.TrineCollarSobolev.SelectedConfiguration
import all JainFirst.Unconditional.TrineCollarSobolev.UnaryTarget
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.GeometricCounts

/-! The exact selected local-S class-fibre lift has the original source
Sobolev realization, in its actual coefficient frame and frozen branes.
No substitute local lift, frame, or weight is used. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.NativeStripConvergence JainFirst.Unconditional.BrokenEndAcceptance
open JainFirst.Unconditional.TrineCollarSobolev JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {ε rate δ : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate}
  {hδ : 0 < δ}
  {Csl : ∀ b,TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ)
  (b : TrineHeightBrokenConfigurations (F.data aL))
  (d : PolygonDomain 1)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
  (hB : Floer.V2.positiveBrokenClass (NativeRetainedUnaryGeometry.Trine.geometry F aL)
    ![false,true] (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true b.1)
    b.2.1 (trineRetainedFace F aL b d) = B)

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Mark" => NativeRetainedUnaryGeometry.Trine.markedStripData F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true b.1
local notation "Par" => Ioo (0 : ℝ) (1 / K.neck)
local notation "Cl" => trineRetainedCollar K b d B hB
local notation "Ix" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The marked original upper and lower trine branes have exactly the
native unary side order. -/
private theorem trine_frozen_brane_order :
    trineOriginalUnaryBranes =
      trineArcBrane ∘ FloerGeometry.sideLabels (![false,true] : Fin 2 → Bool) := by
  funext i
  fin_cases i <;> rfl

/-- The actual branch frame at the original coherent correction,
rebased on the identical marked class-fibre configuration. -/
def trineRetainedFibreFrame (t : Par) :
    BundleFrame (I := Ix) ((Cl).native t).val.2.solution.toFun :=
  let r := reciprocalNeckHomeomorph K.neck_pos t
  let hr := K.original_neck_le.trans r.property.le
  trineOriginalRebasedFrame (trineOriginalUnaryMap C b r.val hr d)
    ((Cl).native t).val.2.solution.toFun (trineOriginalUnaryFrame C b r.val hr d)

/-- The corresponding original coefficient planes at the same neck. -/
def trineRetainedFibrePlanes (t : Par) :
    Fin 2 → ℂ → Submodule ℝ TrineArcFibre :=
  trineOriginalUnaryPlanes (A := A) b (reciprocalNeckHomeomorph K.neck_pos t).val d

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Actual class-fibre native lift, original source data, original
spectral gap, and original rebased frame satisfy the fixed realization. -/
theorem trineRetainedFibreSobolev (t : Par)
    (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
    (hGap : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap) :
    let U := (Cl).native t
    SobolevRealization ((DG).polygonData 1 X U.val.1) (originalUnarySobolevData d δ)
      δ (min (gap b.1) (gap b.2.1)) 4 (trineArcBrane ∘ FloerGeometry.sideLabels X)
      U.val.2.solution.toFun (trineRetainedFibreFrame K b d B hB t)
      (trineRetainedFibrePlanes K b d t) := by
  let r := reciprocalNeckHomeomorph K.neck_pos t
  let hr := K.original_neck_le.trans r.property.le
  let Q (v : (DG).Configurations X xs b.2.1) : Prop :=
    SobolevRealization ((DG).polygonData 1 X v.val.1) (originalUnarySobolevData d δ)
      δ (min (gap b.1) (gap b.2.1)) 4 (trineArcBrane ∘ FloerGeometry.sideLabels X)
      v.val.2.solution.toFun
      (trineOriginalRebasedFrame (trineOriginalUnaryMap C b r.val hr d)
        v.val.2.solution.toFun (trineOriginalUnaryFrame C b r.val hr d))
      (trineRetainedFibrePlanes K b d t)
  have hNative : (Cl).native t = trineOriginalUnaryConfiguration K b t d :=
    trineClassFibreCollar_native (D := DG) (l₀ := false) (l₁ := true)
      K b rfl rfl rfl (Mark false true) d
      (NativeRetainedUnaryGeometry.Trine.label_closed false)
      (NativeRetainedUnaryGeometry.Trine.label_closed true) B hB t
  have hSob : Q (trineOriginalUnaryConfiguration K b t d) := by
    unfold Q
    rw [← trine_frozen_brane_order]
    exact trineOriginalConfiguredSobolevRealization_originalData K b t d gap hGap
  exact Eq.mpr (congrArg Q hNative) hSob

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedFibreSobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedFibreSobolev
