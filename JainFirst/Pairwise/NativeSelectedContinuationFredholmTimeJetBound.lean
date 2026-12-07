module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet

import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.StripDomain

/-! A true time profile has a bounded first jet on the whole closed width.
This is not a declaration that the transverse derivative vanishes: only its
dependence on the longitudinal coordinate is removed. -/

@[expose] public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

/-- Only the complete transverse limiting path determines the first jet. -/
theorem firstJet_timeProfile_keeps_transverse
    (f : ℝ → V) (hf : DifferentiableOn ℝ (fun z : Point ↦ f z.2) S)
    (s t : ℝ) (ht : t ∈ Width) :
    fderivWithin ℝ (fun z : Point ↦ f z.2) S (s,t) =
      fderivWithin ℝ (fun z : Point ↦ f z.2) S (0,t) := by
  let z : Point := (s,t)
  let v : Point := (s,0)
  let g (w : Point) := f w.2
  let move (w : Point) := w - v
  have hm : MapsTo move S S := fun w hw ↦ by
    change w.2 - (0 : ℝ) ∈ Width
    have hw' : w.2 ∈ Width := hw
    simpa only [sub_zero] using hw'
  have hD : HasFDerivAt move (ContinuousLinearMap.id ℝ Point) z := hasFDerivAt_id z |>.sub_const v
  have he : move z = ((0 : ℝ),t) := by
    change (s-s,t-0) = _
    rw [sub_self, sub_zero]
  have hG := (hf _ (hm ht)).hasFDerivWithinAt.comp z hD.hasFDerivWithinAt hm
  have h := hG.fderivWithin (uniqueDiffOn_closedStrip z ht)
  change fderivWithin ℝ (g ∘ move) S z =
    (fderivWithin ℝ g S (move z)).comp (ContinuousLinearMap.id ℝ Point) at h
  have hEq : g ∘ move = g := by
    funext w
    change f (w.2-0) = f w.2
    rw [sub_zero]
  rw [hEq, he, ContinuousLinearMap.comp_id] at h
  exact h

theorem exists_firstJetBound_timeProfile
    (f : ℝ → V) (hf : ContDiffOn ℝ ∞ (fun z : Point ↦ f z.2) S) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (fun w : Point ↦ f w.2) S z‖ ≤ B := by
  let g (z : Point) := f z.2
  let D := fderivWithin ℝ g S
  have hd : ContinuousOn D S := hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)
  have he : ContinuousOn (fun t : ℝ ↦ D (0,t)) Width :=
    hd.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht ↦ ht)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  rintro ⟨s,t⟩ ht
  rw [firstJet_timeProfile_keeps_transverse f (hf.differentiableOn (by simp)) s t ht]
  exact (hB t ht).trans (le_max_right _ _)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
