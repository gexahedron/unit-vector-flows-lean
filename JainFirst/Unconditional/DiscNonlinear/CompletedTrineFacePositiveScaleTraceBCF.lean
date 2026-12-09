module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleTraceProjection
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceContinuousBoundedTailProfile
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal

/-! Positive-scale native local-S gauges in the actual selected W: the
projection jet is read with one fixed Hilbert reference. Both idempotent
directions at each boundary and the original pure-jet Sobolev completion
are carried by the native gauge family. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient JainFirst.Analysis Native.StripAnalysis
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "αp" => Ioi (0 : ℝ)
local notation "V" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Endo" => V →L[ℝ] V
attribute [local instance] complexEuclideanRealInnerProduct

private theorem strict_exterior_of_window {node s : ℝ} (hs : |node| + 1 ≤ |s|) :
    (1 : ℝ) / 4 < |s-node| := by
  have h := abs_sub_le s node 0
  simp only [sub_zero] at h
  linarith

private theorem fixedClamp_of_exterior {B : Type*} (node : ℝ) (f : ℝ → B)
    (h : ∀ s t, (1 : ℝ)/4 < |s-node| → (1 : ℝ)/4 < |t-node| → f s = f t) :
    ∀ s, f ((projIcc (-(|node|+1)) (|node|+1) (by linarith [abs_nonneg node]) s : Icc (-(|node|+1)) (|node|+1)) : ℝ) =
      f s := by
  let K := |node|+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKK : -K ≤ K := by linarith
  intro s
  change f ((projIcc (-K) K hKK s : Icc (-K) K) : ℝ) = f s
  by_cases h₁ : s < -K
  · rw [projIcc_of_le_left hKK h₁.le]
    have hfs : K ≤ |s| := (show K ≤ -s by linarith).trans (neg_le_abs s)
    have hfK : K ≤ |-K| := by rw [abs_neg, abs_of_nonneg hK]
    exact h (-K) s (strict_exterior_of_window hfK) (strict_exterior_of_window hfs)
  · by_cases h₂ : K < s
    · rw [projIcc_of_right_le hKK h₂.le]
      have hfs : K ≤ |s| := h₂.le.trans (le_abs_self s)
      have hfK : K ≤ |K| := le_abs_self K
      exact h K s (strict_exterior_of_window hfK) (strict_exterior_of_window hfs)
    · rw [projIcc_of_mem hKK ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩]

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) (node : ℝ) (ε₀ : αp) (e : V ≃L[ℝ] H)
  (hεL : 0 < εL) (hπ : εL < Real.pi)

include hεL hπ in
/-- Exact BCF profiles of both original trace projector slots.
Curry in a compact longitudinal band, and use the literal stationary
region on both sides to identify the returned full-line functions. -/
theorem exists_jointPositiveScaleTrineTraceBCF :
    ∃ p dp : αp → Bool → ℝ →ᵇ Endo,
      (∀ j, Continuous (fun a ↦ p a j)) ∧ (∀ j, Continuous (fun a ↦ dp a j)) ∧
      (∀ a j s, p a j s =
        jointPositiveScaleTrineTraceProjection R node ε₀.val ε₀.property e j (a.val,s)) ∧
      (∀ a j s, dp a j s =
        jointPositiveScaleTrineTraceProjectionDs R node ε₀.val ε₀.property e j (a.val,s)) := by
  let K := |node|+1
  have hK : -K ≤ K := by dsimp [K]; linarith [abs_nonneg node]
  let i (q : αp × Icc (-K) K) : ℝ × ℝ := (q.1.val,q.2.val)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hiM : ∀ q, i q ∈ positiveScaleEdge := fun q ↦ ⟨q.1.property, mem_univ _⟩
  let P (a : αp) (j : Bool) (s : ℝ) :=
    jointPositiveScaleTrineTraceProjection R node ε₀.val ε₀.property e j (a.val,s)
  let D (a : αp) (j : Bool) (s : ℝ) :=
    jointPositiveScaleTrineTraceProjectionDs R node ε₀.val ε₀.property e j (a.val,s)
  have hP (j : Bool) := exists_continuous_boundedProfile_of_clamp
    (fun a s ↦ P a j s) hK
    ((contDiffOn_jointPositiveScaleTrineTraceProjection R node _ _ e hεL hπ j).continuousOn.comp_continuous hi hiM)
    (fun a ↦ fixedClamp_of_exterior node (P a j)
      (fun s t hs ht ↦ jointPositiveScaleTrineTraceProjection_eq_exterior R node _ _ e
        a.val a.property j s t hs.le ht.le))
  have hD (j : Bool) := exists_continuous_boundedProfile_of_clamp
    (fun a s ↦ D a j s) hK
    ((contDiffOn_jointPositiveScaleTrineTraceProjectionDs R node _ _ e hεL hπ j).continuousOn.comp_continuous hi hiM)
    (fun a ↦ fixedClamp_of_exterior node (D a j)
      (fun s t hs ht ↦
        (jointPositiveScaleTrineTraceProjectionDs_eq_zero_exterior R node _ _ e hεL hπ
          a.val a.property j s hs).trans
        (jointPositiveScaleTrineTraceProjectionDs_eq_zero_exterior R node _ _ e hεL hπ
          a.val a.property j t ht).symm))
  choose p hp hpr using hP
  choose dp hd hdr using hD
  exact ⟨fun a j ↦ p j a, fun a j ↦ dp j a, hp, hd, fun a j s ↦ hpr j a s, fun a j s ↦ hdr j a s⟩

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_jointPositiveScaleTrineTraceBCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.exists_jointPositiveScaleTrineTraceBCF
