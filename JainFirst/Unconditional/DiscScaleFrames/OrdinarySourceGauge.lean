module

public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjection
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceContinuousBoundedTailProfile
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles
import all Mathlib.Basic.Real.Basic

/-!
# Actual positive-scale source gauges for the ordinary rows of the fixed W

The original native boundary projectors and their true longitudinal jets
are norm-continuous full-line profiles. Their canonical correction provides
the source gauge, identically one outside the original insertion support.
No stage, transport, plane, chart, or original W is selected again.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise DiscNonlinear
open OrdinaryStage SelectedWeight TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "αp" => Ioi (0 : ℝ)

private theorem ordinary_strict_exterior_of_window {node s : ℝ}
    (hs : |node| + 1 ≤ |s|) : (1 : ℝ)/4 < |s-node| := by
  have h := abs_sub_le s node 0
  simp only [sub_zero] at h
  linarith

private theorem ordinary_fixedClamp_of_exterior {B : Type*} (node : ℝ) (f : ℝ → B)
    (h : ∀ s t, (1 : ℝ)/4 < |s-node| → (1 : ℝ)/4 < |t-node| → f s = f t) :
    ∀ s, f ((projIcc (-(|node|+1)) (|node|+1) (by linarith [abs_nonneg node]) s :
      Icc (-(|node|+1)) (|node|+1)) : ℝ) = f s := by
  let K := |node|+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKK : -K ≤ K := by linarith
  intro s
  change f ((projIcc (-K) K hKK s : Icc (-K) K) : ℝ) = f s
  by_cases h₁ : s < -K
  · rw [projIcc_of_le_left hKK h₁.le]
    have hfs : K ≤ |s| := (show K ≤ -s by linarith).trans (neg_le_abs s)
    have hfK : K ≤ |-K| := by rw [abs_neg,abs_of_nonneg hK]
    exact h (-K) s (ordinary_strict_exterior_of_window hfK)
      (ordinary_strict_exterior_of_window hfs)
  · by_cases h₂ : K < s
    · rw [projIcc_of_right_le hKK h₂.le]
      have hfs : K ≤ |s| := h₂.le.trans (le_abs_self s)
      have hfK : K ≤ |K| := le_abs_self K
      exact h K s (ordinary_strict_exterior_of_window hfK)
        (ordinary_strict_exterior_of_window hfs)
    · rw [projIcc_of_mem hKK ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {stage : Finset E} {x : mixedStageChord G (P.data stage) stage} {upper : Bool}
  {b : OrdinaryFaceFibre G φ P stage x upper}

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL stage

/-- Full-line bounded profiles and their true first derivatives, continuous
in the original positive scale in the supremum norm. -/
theorem exists_ordinaryPositiveScaleTraceBCF
    (R : RetainedOrdinaryDiscActualTransport b) (node : ℝ) (ε₀ : αp)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian) :
    ∃ p dp : αp → Bool → ℝ →ᵇ Endo,
      (∀ j, Continuous (fun a ↦ p a j)) ∧ (∀ j, Continuous (fun a ↦ dp a j)) ∧
      (∀ a j s, p a j s = ordinaryPositiveScaleProjection R node ε₀.val ε₀.property j (a.val,s)) ∧
      (∀ a j s, dp a j s = ordinaryPositiveScaleProjectionDs R node ε₀.val ε₀.property j (a.val,s)) := by
  let K := |node|+1
  have hK : -K ≤ K := by dsimp [K]; linarith [abs_nonneg node]
  let i (q : αp × Icc (-K) K) : ℝ × ℝ := (q.1.val,q.2.val)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hiM : ∀ q, i q ∈ positiveScaleEdge := fun q ↦ ⟨q.1.property,mem_univ _⟩
  let projector (a : αp) (j : Bool) (s : ℝ) :=
    ordinaryPositiveScaleProjection R node ε₀.val ε₀.property j (a.val,s)
  let D (a : αp) (j : Bool) (s : ℝ) :=
    ordinaryPositiveScaleProjectionDs R node ε₀.val ε₀.property j (a.val,s)
  have hP (j : Bool) := exists_continuous_boundedProfile_of_clamp
    (fun a s ↦ projector a j s) hK
    ((contDiffOn_ordinaryPositiveScaleProjection R node _ _ hH j).continuousOn.comp_continuous hi hiM)
    (fun a ↦ ordinary_fixedClamp_of_exterior node (projector a j)
      (fun s t hs ht ↦ ordinaryPositiveScaleProjection_eq_exterior R node _ _ j
        a.val a.val s t hs.le ht.le))
  have hD (j : Bool) := exists_continuous_boundedProfile_of_clamp
    (fun a s ↦ D a j s) hK
    ((contDiffOn_ordinaryPositiveScaleProjectionDs R node _ _ hH j).continuousOn.comp_continuous hi hiM)
    (fun a ↦ ordinary_fixedClamp_of_exterior node (D a j)
      (fun s t hs ht ↦
        (ordinaryPositiveScaleProjectionDs_eq_zero_exterior R node _ _ hH
          a.val a.property j s hs).trans
        (ordinaryPositiveScaleProjectionDs_eq_zero_exterior R node _ _ hH
          a.val a.property j t ht).symm))
  choose p hp hpr using hP
  choose dp hd hdr using hD
  exact ⟨fun a j ↦ p j a,fun a j ↦ dp j a,hp,hd,fun a j s ↦ hpr j a s,fun a j s ↦ hdr j a s⟩

end JainFirst.Unconditional.DiscScaleFrames

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise OrdinaryStage SelectedWeight
open _root_.JainFirst.Unconditional.DiscScaleFrames
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "αp" => Ioi (0 : ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)

/-- Both literal native boundary planes of the same original measured
ordinary row. This definition includes the empty stage. -/
def positiveScaleOrdinarySourcePlanes (a : αp) : Bool → ℝ → Submodule ℝ Fibre :=
  (W.ordinaryMeasured stage c node a.val a.property).native.chart.planes

/-- The source gauge is produced from actual smooth projector jets of the
same retained ordinary transport. It is the identity off the original
insertion support and keeps the original measured row at every scale. -/
theorem exists_actual_positiveScaleOrdinarySourceGauge
    (hw : StageWeight G φ P δ) (ε₀ : αp) :
    ∃ G : ContinuousWeightedSourceGaugeFamily (W.positiveScaleOrdinarySourcePlanes stage c node) ε₀,
      ∀ (a : G.neighborhood) (z : ℝ × ℝ), 1/4 ≤ |z.1-node| →
        (G.gauge a).forward.toFun z = 1 := by
  let R := (W.ordinary stage).frames c
  have hH := retainedNativeDiscAxes_hamiltonian hw c.1
  obtain ⟨p,dp,hP,hD,hPr,hDr⟩ := exists_ordinaryPositiveScaleTraceBCF R node ε₀ hH
  let π (a : αp) (j : Bool) (s : ℝ) :=
    ordinaryPositiveScaleProjection R node ε₀.val ε₀.property j (a.val,s)
  have hSlice (a : αp) (j : Bool) : ContDiff ℝ ∞ (π a j) := by
    let i (s : ℝ) : ℝ × ℝ := (a.val,s)
    have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo i univ positiveScaleEdge := fun s _ ↦ ⟨a.property,mem_univ s⟩
    exact contDiffOn_univ.mp ((contDiffOn_ordinaryPositiveScaleProjection R node
      ε₀.val ε₀.property hH j).comp hi.contDiffOn hMap)
  have hFun (a : αp) (j : Bool) : (p a j : ℝ → _) = π a j := funext (hPr a j)
  have hgSmooth (a : αp) (j : Bool) : ContDiff ℝ ∞ (p a j) := by
    rw [hFun a j]
    exact hSlice a j
  have hgD (a : αp) (j : Bool) (s : ℝ) : dp a j s = deriv (p a j) s := by
    rw [hDr,hFun a j]
    exact ordinaryPositiveScaleProjectionDs_eq_deriv R node ε₀.val ε₀.property hH
      a.val a.property j s
  have hgI (a : αp) (j : Bool) (s : ℝ) : p a j s * p a j s = p a j s := by
    rw [hPr]
    exact ordinaryPositiveScaleProjection_idempotent R node ε₀.val ε₀.property j (a.val,s)
  let P' := W.positiveScaleOrdinarySourcePlanes stage c node
  have hgP (a : αp) (j : Bool) (s : ℝ) (v : Fibre) :
      p a j s v = v ↔ v ∈ P' a j s := by
    have hQ := ((W.ordinary stage).rows c node a.val a.property).property.2.1
    rw [hPr]
    change π a j s v = v ↔
      v ∈ ((W.ordinary stage).rows c node a.val a.property).val.chart.planes j s
    rw [hQ]
    exact ordinaryPositiveScaleProjection_fixed_iff R node ε₀.val ε₀.property hH
      a.val a.property j s v
  let G' := projectionContinuousWeightedSourceGaugeFamily P' p dp hP hD hgSmooth hgD hgI hgP ε₀
  refine ⟨G',?_⟩
  intro a z hz
  have hOut (j : Bool) : p a.val j z.1 = p ε₀ j z.1 := by
    rw [hPr a.val j z.1,hPr ε₀ j z.1]
    exact ordinaryPositiveScaleProjection_eq_exterior R node ε₀.val ε₀.property j
      a.val.val ε₀.val z.1 z.1 hz hz
  change (projectionGaugeFamily P' p dp hgSmooth hgD hgI hgP ε₀ a).forward.toFun z = 1
  rw [projectionGaugeFamily_forward]
  simp only [edgeGauge,projectionCorrectionProfile_apply,projectionCorrection,
    hOut false,hOut true,sub_self,zero_mul,smul_zero,add_zero]

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
