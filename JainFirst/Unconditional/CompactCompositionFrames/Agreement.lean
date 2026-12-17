module

public import JainFirst.Unconditional.CompactCompositionFrames.Clock

/-! Exact identification of the original compact coefficients at every target point for all sufficiently large necks. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeSelectedContinuationSection

variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "ωD" => sphereProductForm (Dart E)

variable (R : RoundTrip E)

theorem clip_agrees {A B : StripData ωD}
    (Q : CompactContinuationFamily (E := E) A B) (a : HilbertParameters) (s t : ℝ) :
    AgreesAt (Q.family.data a) (Q.family.data a) (continuationBoundedLength 1 s,t) (s,t) := by
  have hp := Q.family.exact_negative a
  have he (x : Mₛ) := (Q.family.data a).coefficients_at_boundedLength zero_le_one
    (P := A) (Q := B)
    ⟨fun s hs ↦ hp.hamiltonian s (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num)),
      fun s hs ↦ hp.complexStructure s (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num))⟩
    (Q.family.exact_positive a) (s,t) x
  exact ⟨fun x ↦ (he x).1,fun x ↦ (he x).2⟩

theorem fixed_length_base {T : ℝ} (hT : 4 ≤ T) (s t : ℝ) :
    AgreesAt (((selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data) 4) (((selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data) T) (coefficientLength T s,t) (s,t) := by
  have h₁ : 1 ≤ T := by linarith
  by_cases hl : s ≤ -2
  · have hh := selectedCompactRoundTrip_forward R.forward R.reverse R.bf R.br
      (by norm_num : (1 : ℝ) ≤ 4) (s := coefficientLength T s)
      (by rw [coefficientLength_left hT hl]; linarith [(clip_bounds (s+T)).2]) t
    rw [show coefficientLength T s + 4 = continuationBoundedLength 1 (s+T) by
      rw [coefficientLength_left hT hl]; ring] at hh
    exact (hh.trans (clip_agrees R.forward R.bf (s+T) t)).trans
      (selectedCompactRoundTrip_forward R.forward R.reverse R.bf R.br h₁
        (show s ≤ T by linarith) t).symm
  by_cases hr : 2 ≤ s
  · have hh := selectedCompactRoundTrip_reverse R.forward R.reverse R.bf R.br
      (by norm_num : (1 : ℝ) ≤ 4) (s := coefficientLength T s)
      (by rw [coefficientLength_right hT hr]; linarith [(clip_bounds (s-T)).1]) t
    rw [show coefficientLength T s - 4 = continuationBoundedLength 1 (s-T) by
      rw [coefficientLength_right hT hr]; ring] at hh
    exact (hh.trans (clip_agrees R.reverse R.br (s-T) t)).trans
      (selectedCompactRoundTrip_reverse R.forward R.reverse R.bf R.br h₁
        (show 1-T ≤ s by linarith) t).symm
  have hf := selectedCompactRoundTrip_middle R.forward R.reverse R.bf R.br
    (by norm_num : (1 : ℝ) ≤ 4)
  have he := selectedCompactRoundTrip_middle R.forward R.reverse R.bf R.br h₁
  have hw : coefficientLength T s ∈ Icc (1-4 : ℝ) 4 := by
    rw [coefficientLength_middle hT (show s ∈ Icc (-2 : ℝ) 2 from ⟨by linarith, by linarith⟩)]
    constructor <;> linarith [(clip_bounds s).1,(clip_bounds s).2]
  have hs : s ∈ Icc (1-T) T := ⟨by linarith,by linarith⟩
  exact ⟨fun x ↦ (hf.hamiltonian _ hw t x).trans (he.hamiltonian _ hs t x).symm,
    fun x ↦ (hf.complexStructure _ hw t x).trans (he.complexStructure _ hs t x).symm⟩

end JainFirst.Unconditional.CompactCompositionFrames
