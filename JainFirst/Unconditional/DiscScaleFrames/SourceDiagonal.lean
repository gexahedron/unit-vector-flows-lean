module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleSpatialJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalSource
public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
import all Mathlib.Basic.Real.Basic

/-!
# Norm-continuous conformal encodings at positive disc scales

The actual diagonal encoding and its inverse are norm-continuous operators
on the fixed ambient three-slot L4 space.  This is local in positive scale;
no bounded inverse as the scale tends to zero is claimed.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Pt)
local notation "αp" => Ioi (0 : ℝ)

private theorem exterior_of_window {node s : ℝ} (hs : |node|+1 ≤ |s|) :
    (1:ℝ)/4 ≤ |s-node| := by
  have h := abs_sub_le s node 0
  simp only [sub_zero] at h
  linarith

private theorem clamp_of_exterior {B : Type*} (node : ℝ) (f : ℝ → B)
    (h : ∀ s t, (1:ℝ)/4 ≤ |s-node| → (1:ℝ)/4 ≤ |t-node| → f s = f t) :
    ∀ s, f ((projIcc (-(|node|+1)) (|node|+1) (by linarith [abs_nonneg node]) s :
      Icc (-(|node|+1)) (|node|+1)) : ℝ) = f s := by
  let K := |node|+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKK : -K ≤ K := by linarith
  intro s
  change f ((projIcc (-K) K hKK s : Icc (-K) K) : ℝ) = f s
  by_cases h₁ : s < -K
  · rw [projIcc_of_le_left hKK h₁.le]
    have hs : K ≤ |s| := (show K ≤ -s by linarith).trans (neg_le_abs s)
    have hb : K ≤ |-K| := by rw [abs_neg,abs_of_nonneg hK]
    exact h (-K) s (exterior_of_window hb) (exterior_of_window hs)
  · by_cases h₂ : K < s
    · rw [projIcc_of_right_le hKK h₂.le]
      exact h K s (exterior_of_window (le_abs_self K))
        (exterior_of_window (h₂.le.trans (le_abs_self s)))
    · rw [projIcc_of_mem hKK ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩]

private theorem exists_continuous_boundedStripProfile
    {α B : Type*} [TopologicalSpace α] [PseudoMetricSpace B]
    (node : ℝ) (f : α → Pt → B)
    (hC : Continuous (fun q : α × (Icc (-(|node|+1)) (|node|+1) × Icc (0:ℝ) 1) ↦
      f q.1 (q.2.1.val,q.2.2.val)))
    (hTail : ∀ a s t y, (1:ℝ)/4 ≤ |s-node| → (1:ℝ)/4 ≤ |t-node| →
      f a (s,y) = f a (t,y)) :
    ∃ p : α → Pt →ᵇ B, Continuous p ∧
      ∀ a z, z ∈ Floer.closedStrip → p a z = f a z := by
  let K := Icc (-(|node|+1)) (|node|+1) × Icc (0:ℝ) 1
  have hLU : -(|node|+1) ≤ |node|+1 := by linarith [abs_nonneg node]
  let C : C(α × K,B) := ⟨_,hC⟩
  let Q : C(Pt,K) := ⟨fun z ↦
    (projIcc (-(|node|+1)) (|node|+1) hLU z.1,projIcc 0 1 zero_le_one z.2),
    (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let E := ContinuousMap.isometryEquivBoundedOfCompact K B
  let P : α → Pt →ᵇ B := fun a ↦ (E (C.curry a)).compContinuous Q
  refine ⟨P,(BoundedContinuousFunction.continuous_compContinuous Q).comp
    (E.isometry.continuous.comp C.curry.continuous),?_⟩
  intro a z hz
  change f a (((projIcc (-(|node|+1)) (|node|+1) hLU z.1 :
    Icc (-(|node|+1)) (|node|+1)) : ℝ),
    ((projIcc 0 1 zero_le_one z.2 : Icc (0:ℝ) 1) : ℝ)) = f a z
  rw [projIcc_of_mem zero_le_one hz]
  exact clamp_of_exterior node (fun s ↦ f a (s,z.2))
    (fun s t hs ht ↦ hTail a s t z.2 hs ht) z.1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Jet" => E × E × E
local notation "Op" => Jet →L[ℝ] Jet

/-- Bounded multiplier fields representing the two exact conformal jet
encoders, continuously in the positive scale. The full closed strip is
read literally; the harmless transverse clamp is outside its measure. -/
theorem exists_continuous_sourceDiagonalProfiles (side : Bool) (node : ℝ) :
    ∃ D B : αp → Pt →ᵇ Op,
      Continuous D ∧ Continuous B ∧
      (∀ a z, z ∈ Floer.closedStrip →
        D a z = faceJetDiagonal (faceSqrtFactor side node a.val z)) ∧
      (∀ a z, z ∈ Floer.closedStrip →
        B a z = faceJetDiagonal (faceSqrtFactor side node a.val z)⁻¹) := by
  let K := Icc (-(|node|+1)) (|node|+1) × Icc (0:ℝ) 1
  let i (q : αp × K) : ℝ × Pt := (q.1.val,(q.2.1.val,q.2.2.val))
  have hi : Continuous i := by
    dsimp only [i,K]
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hiM (q : αp × K) : i q ∈ positiveScaleClosedStrip :=
    ⟨q.1.property,q.2.2.property⟩
  let k (q : αp × K) := faceSqrtFactor side node q.1.val (q.2.1.val,q.2.2.val)
  have hk : Continuous k :=
    (continuousOn_jointPositiveScale_faceSourceFactor side node).comp_continuous hi hiM |>.sqrt
  have hk₀ (q : αp × K) : k q ≠ 0 :=
    (faceSqrtFactor_pos side node q.1.property _).ne'
  have hD : Continuous (fun q : αp × K ↦ (faceJetDiagonal (k q) : Op)) := by
    unfold faceJetDiagonal
    exact ((hk.inv₀ hk₀).smul continuous_const).add (hk.smul continuous_const)
  have hB : Continuous (fun q : αp × K ↦ (faceJetDiagonal (k q)⁻¹ : Op)) := by
    simp only [faceJetDiagonal,inv_inv]
    exact (hk.smul continuous_const).add ((hk.inv₀ hk₀).smul continuous_const)
  have hK (a : αp) (s y : ℝ) (hs : (1:ℝ)/4 ≤ |s-node|) :
      faceSqrtFactor side node a.val (s,y) = 1 := by
    simp only [faceSqrtFactor,
      faceSourceFactor_eq_one_of_far side node a.val (z := (s,y)) hs,Real.sqrt_one]
  obtain ⟨D,hDc,hDr⟩ := exists_continuous_boundedStripProfile node
    (fun (a : αp) z ↦ (faceJetDiagonal (faceSqrtFactor side node a.val z) : Op)) hD
    (fun a s t y hs ht ↦ by rw [hK a s y hs,hK a t y ht])
  obtain ⟨B,hBc,hBr⟩ := exists_continuous_boundedStripProfile node
    (fun (a : αp) z ↦ (faceJetDiagonal (faceSqrtFactor side node a.val z)⁻¹ : Op)) hB
    (fun a s t y hs ht ↦ by rw [hK a s y hs,hK a t y ht])
  exact ⟨D,B,hDc,hBc,hDr,hBr⟩

/-- The original ambient diagonal map, before restriction to the
completed trace subspace. -/
def sourceDiagonalAmbient (side : Bool) (node : ℝ) (a : αp) :
    StripLp (E := Jet) 4 →L[ℝ] StripLp (E := Jet) 4 :=
  (faceJetLpEquiv (E := E) (faceSqrtFactor_continuous side node a.property)
    (faceSqrtFactor_lower_pos a.property)
    (fun z ↦ (faceSqrtFactor_bounds side node a.property z).1)
    (fun z ↦ (faceSqrtFactor_bounds side node a.property z).2)).toContinuousLinearMap

/-- The original inverse ambient diagonal map. -/
def sourceDiagonalInverseAmbient (side : Bool) (node : ℝ) (a : αp) :
    StripLp (E := Jet) 4 →L[ℝ] StripLp (E := Jet) 4 :=
  (faceJetLpEquiv (E := E) (faceSqrtFactor_continuous side node a.property)
    (faceSqrtFactor_lower_pos a.property)
    (fun z ↦ (faceSqrtFactor_bounds side node a.property z).1)
    (fun z ↦ (faceSqrtFactor_bounds side node a.property z).2)).symm.toContinuousLinearMap

private theorem multiplier_ae (A : Pt →ᵇ Op) (v : StripLp (E := Jet) 4) :
    Lp.operatorMultiplication 4 (BoundedContinuousFunction.toLpTop ν ℝ A) v =ᵐ[ν]
      fun z ↦ A z (v z) := by
  filter_upwards [Lp.operatorMultiplication_ae (BoundedContinuousFunction.toLpTop ν ℝ A) v,
    BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) A] with z hA hB
  exact hA.trans (congrArg (fun F : Op ↦ F (v z)) hB)

/-- Norm continuity in the fixed ambient jet space follows from the actual
compactly supported coefficient variation. This includes the inverse. -/
theorem continuous_sourceDiagonalAmbient (side : Bool) (node : ℝ) :
    Continuous (sourceDiagonalAmbient (E := E) side node) ∧
      Continuous (sourceDiagonalInverseAmbient (E := E) side node) := by
  obtain ⟨D,B,hD,hB,hDr,hBr⟩ := exists_continuous_sourceDiagonalProfiles (E := E) side node
  have hopen : ∀ᵐ z ∂ν, z ∈ Floer.closedStrip := by
    filter_upwards [ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)] with z hz
    exact Ioo_subset_Icc_self hz
  have hForward (a : αp) : sourceDiagonalAmbient (E := E) side node a =
      Lp.operatorMultiplication 4 (BoundedContinuousFunction.toLpTop ν ℝ (D a)) := by
    ext1 v
    apply Lp.ext
    filter_upwards [faceJetLpEquiv_ae (faceSqrtFactor_continuous side node a.property)
      (faceSqrtFactor_lower_pos a.property)
      (fun z ↦ (faceSqrtFactor_bounds side node a.property z).1)
      (fun z ↦ (faceSqrtFactor_bounds side node a.property z).2) v,
      multiplier_ae (D a) v,hopen] with z hf hm hz
    exact hf.trans ((congrArg (fun F : Op ↦ F (v z)) (hDr a z hz)).symm.trans hm.symm)
  have hInverse (a : αp) : sourceDiagonalInverseAmbient (E := E) side node a =
      Lp.operatorMultiplication 4 (BoundedContinuousFunction.toLpTop ν ℝ (B a)) := by
    ext1 v
    apply Lp.ext
    filter_upwards [faceJetLpEquiv_symm_ae (faceSqrtFactor_continuous side node a.property)
      (faceSqrtFactor_lower_pos a.property)
      (fun z ↦ (faceSqrtFactor_bounds side node a.property z).1)
      (fun z ↦ (faceSqrtFactor_bounds side node a.property z).2) v,
      multiplier_ae (B a) v,hopen] with z hf hm hz
    exact hf.trans ((congrArg (fun F : Op ↦ F (v z)) (hBr a z hz)).symm.trans hm.symm)
  constructor
  · exact ((Lp.operatorMultiplication 4).continuous.comp
      ((BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp hD)).congr
      (fun a ↦ (hForward a).symm)
  · exact ((Lp.operatorMultiplication 4).continuous.comp
      ((BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp hB)).congr
      (fun a ↦ (hInverse a).symm)

end JainFirst.Unconditional.DiscScaleFrames

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.exists_continuous_sourceDiagonalProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.exists_continuous_sourceDiagonalProfiles

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.continuous_sourceDiagonalAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.continuous_sourceDiagonalAmbient
