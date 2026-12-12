module

public import JainFirst.Unconditional.FixedContinuationEnergy.Readout
public import JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection

/-! The changes of the two longitudinal variables fix the entire vertical
faces. The changes across the width have identical signed corrections,
which cancel in the difference. -/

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

open ContinuationCollaredClass

variable {M O : Type} [TopologicalSpace M]

def lengthMap : C(ChordInterval,ChordInterval) :=
  ⟨fun x ↦ lengthAt x, lengthAt_continuous.comp continuous_subtype_val⟩

theorem lengthMap_zero : lengthMap 0 = 0 := lengthAt_left (le_refl (0:ℝ))
theorem lengthMap_one : lengthMap 1 = 1 := lengthAt_right (le_refl (1:ℝ))

def widthMap : C(ChordInterval,ChordInterval) :=
  ⟨fun t ↦ chordParameter (Real.smoothTransition t),
    continuous_projIcc.comp (Real.smoothTransition.continuous.comp continuous_subtype_val)⟩

theorem widthMap_zero : widthMap 0 = 0 := by
  change chordParameter (Real.smoothTransition (0:ℝ)) = 0
  rw [Real.smoothTransition.zero]
  exact projIcc_of_mem zero_le_one (0 : ChordInterval).property

theorem widthMap_one : widthMap 1 = 1 := by
  change chordParameter (Real.smoothTransition (1:ℝ)) = 1
  rw [Real.smoothTransition.one]
  exact projIcc_of_mem zero_le_one (1 : ChordInterval).property

def widthHomotopy : C(Square,ChordInterval) :=
  ⟨fun z ↦ chordParameter ((1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*(widthMap z.2:ℝ)),
    continuous_projIcc.comp (by fun_prop)⟩

theorem widthHomotopy_start (t : ChordInterval) : widthHomotopy (0,t) = t := by
  simp only [widthHomotopy, ContinuousMap.coe_mk, show ((0:ChordInterval):ℝ) = 0 from rfl,
    sub_zero,one_mul,zero_mul,add_zero]
  exact projIcc_of_mem zero_le_one t.property

theorem widthHomotopy_finish (t : ChordInterval) : widthHomotopy (1,t) = widthMap t := by
  simp only [widthHomotopy, ContinuousMap.coe_mk, show ((1:ChordInterval):ℝ) = 1 from rfl,
    sub_self,zero_mul,one_mul,zero_add]
  exact projIcc_of_mem zero_le_one (widthMap t).property

theorem widthHomotopy_lower (t : ChordInterval) : widthHomotopy (t,0) = 0 := by
  simp only [widthHomotopy,ContinuousMap.coe_mk,widthMap_zero,show ((0:ChordInterval):ℝ) = 0 from rfl,
    mul_zero,add_zero]
  exact projIcc_of_mem zero_le_one (0 : ChordInterval).property

theorem widthHomotopy_upper (t : ChordInterval) : widthHomotopy (t,1) = 1 := by
  simp only [widthHomotopy,ContinuousMap.coe_mk,widthMap_one,show ((1:ChordInterval):ℝ) = 1 from rfl,
    mul_one,sub_add_cancel]
  exact projIcc_of_mem zero_le_one (1 : ChordInterval).property

def reparam (F : C(Square,M)) : C(Square,M) :=
  (F.comp (squareLengthReparam lengthMap)).comp (squareTransverseReparam widthMap)

theorem reparam_eq (F : C(Square,M)) (z : Square) :
    reparam F z = extended F (z.1,z.2) := rfl

theorem reparam_lower (F : C(Square,M)) (s : ChordInterval) :
    reparam F (s,0) = F (lengthMap s,0) := by
  change F (lengthMap s,widthMap 0) = _
  rw [widthMap_zero]

theorem reparam_upper (F : C(Square,M)) (s : ChordInterval) :
    reparam F (s,1) = F (lengthMap s,1) := by
  change F (lengthMap s,widthMap 1) = _
  rw [widthMap_one]

theorem class_sub (L : O → Set M) (a b : O) (F G : C(Square,M))
    (hf₀ : ∀ s, F (s,0) ∈ L a) (hf₁ : ∀ s, F (s,1) ∈ L b)
    (hg₀ : ∀ s, G (s,0) ∈ L a) (hg₁ : ∀ s, G (s,1) ∈ L b)
    (ho : ∀ t, F (0,t) = G (0,t)) (hi : ∀ t, F (1,t) = G (1,t)) :
    signedSquareClass L a b (reparam F)
        (fun s ↦ reparam_lower F s ▸ hf₀ (lengthMap s))
        (fun s ↦ reparam_upper F s ▸ hf₁ (lengthMap s)) -
      signedSquareClass L a b (reparam G)
        (fun s ↦ reparam_lower G s ▸ hg₀ (lengthMap s))
        (fun s ↦ reparam_upper G s ▸ hg₁ (lengthMap s)) =
      signedSquareClass L a b F hf₀ hf₁ - signedSquareClass L a b G hg₀ hg₁ := by
  have hh := signedSquareClass_transverse_reparam_sub L a b
    (F.comp (squareLengthReparam lengthMap)) (G.comp (squareLengthReparam lengthMap))
    (fun s ↦ hf₀ (lengthMap s)) (fun s ↦ hf₁ (lengthMap s))
    (fun s ↦ hg₀ (lengthMap s)) (fun s ↦ hg₁ (lengthMap s))
    (fun t ↦ by change F (lengthMap 0,t) = G (lengthMap 0,t); rw [lengthMap_zero,ho])
    (fun t ↦ by change F (lengthMap 1,t) = G (lengthMap 1,t); rw [lengthMap_one,hi])
    widthMap widthMap_zero widthMap_one widthHomotopy widthHomotopy_start widthHomotopy_finish
    widthHomotopy_lower widthHomotopy_upper
  exact hh.trans (congrArg₂ (· - ·)
    (signedSquareClass_length_reparam L a b F hf₀ hf₁ lengthMap lengthMap_zero lengthMap_one)
    (signedSquareClass_length_reparam L a b G hg₀ hg₁ lengthMap lengthMap_zero lengthMap_one))

end JainFirst.Unconditional.FixedContinuationEnergy
