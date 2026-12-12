module

public import JainFirst.Unconditional.FixedContinuationEnergy.LabelArea
public import JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections

/-! Calibrate one actual brane against exactly the determinant square
section from its Lagrangian presentation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

theorem product_closed (D : Type) [Fintype D] : mextDeriv (sphereProductForm D).val = 0 :=
  (SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed

def CalibratedOn (B : BraneData Iₛ Target) {L : Set Target}
    (hL : B.support = L) (hB : B.Valid (hωD).isNondegenerate) : Prop :=
  ∀ z : DiscClass (M := Target) L,
    labelArea B hL hB (product_closed D) z = Real.pi *
      (complexLineSectionWinding
        (determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of Target) L)
          (C := Det) (exists_sphereProductBraneDeterminantSquareSection B hB).choose
          (exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.1
          (fun x ↦ ne_zero_of_mem_determinantSquareRay
            ((exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.2
              ⟨x.val,hL.symm ▸ x.property⟩))) z : ℝ)

def Calibrated (B : BraneData Iₛ Target) : Prop :=
  ∀ hB : B.Valid (hωD).isNondegenerate, CalibratedOn B rfl hB

theorem on_label {B : BraneData Iₛ Target} {L : Set Target}
    (h : Calibrated B) (hL : B.support = L)
    (hB : B.Valid (hωD).isNondegenerate) : CalibratedOn B hL hB := by
  subst L
  exact h hB

theorem calibrated_of_label {B : BraneData Iₛ Target} {L : Set Target}
    {hL : B.support = L} {hB : B.Valid (hωD).isNondegenerate}
    (h : CalibratedOn B hL hB) : Calibrated B := by
  subst L
  exact fun _ ↦ h

end JainFirst.Unconditional.FixedContinuationEnergy
