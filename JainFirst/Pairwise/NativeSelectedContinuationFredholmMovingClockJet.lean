module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-! A selected moving end has an exact frozen *time-dependent* taper
in its original physical readout. The fractional lower-track motion
is constant along the longitudinal end, not along its strip width. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "side" out => ite (out = true) chordStart chordFinish

def frozenTaperedGaugeClock (forward out : Bool) (t : ℝ) : ℝ :=
  (1-t) * movingBoundaryClock forward (side out)

theorem frozenTaperedGaugeClock_atFace (forward out : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    frozenTaperedGaugeClock forward out t =
      taperedGaugeClock forward (side out,chordParameter t) := by
  rw [frozenTaperedGaugeClock, taperedGaugeClock,
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]

theorem fullChordJet_taperedGaugeClock
    (forward out : Bool) (ρ : ℝ → ℝ) (hρ : ∀ s, 0 ≤ ρ s) :
    FullChordJet (fun z : Point ↦ taperedGaugeClock forward
      (stripParameter z.1, chordParameter z.2))
      (fun z : Point ↦ frozenTaperedGaugeClock forward out z.2) (tail out) ρ := by
  let a (z : Point) := frozenTaperedGaugeClock forward out z.2
  let f (z : Point) := taperedGaugeClock forward (stripParameter z.1, chordParameter z.2)
  apply (FullChordJet.refl a (tail out) ρ hρ).congr
  · let U : Set Point := {z | if out = true then z.1 < 0 else 1 < z.1}
    have hU : IsOpen U := by
      cases out
      · exact isOpen_lt continuous_const continuous_fst
      · exact isOpen_lt continuous_fst continuous_const
    have hTail : ∀ᶠ s in tail out, if out = true then s < 0 else 1 < s := by
      cases out
      · exact eventually_gt_atTop 1
      · exact eventually_lt_atBot 0
    have hE (z : Point) (hz : z ∈ Floer.closedStrip) (h : z ∈ U) : a z = f z := by
      change frozenTaperedGaugeClock forward out z.2 =
        taperedGaugeClock forward (stripParameter z.1, chordParameter z.2)
      rw [frozenTaperedGaugeClock_atFace forward out hz]
      unfold taperedGaugeClock
      cases out
      · have hh : (1 : ℝ) < z.1 := h
        exact congrArg (fun c : ℝ ↦ (1 - (chordParameter z.2 : ℝ)) * c)
          ((movingBoundaryClock_chordFinish forward).trans (movingBoundaryClock_one_le forward hh.le).symm)
      · have hh : z.1 < (0 : ℝ) := h
        exact congrArg (fun c : ℝ ↦ (1 - (chordParameter z.2 : ℝ)) * c)
          ((movingBoundaryClock_chordStart forward).trans (movingBoundaryClock_nonpos forward hh.le).symm)
    filter_upwards [hTail] with s hs t ht
    refine ⟨hE (s,t) ht hs, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show (s,t) ∈ U from hs)),
      self_mem_nhdsWithin] with z h₀ h₁
    exact hE z h₁ h₀
  · exact Eventually.of_forall (fun _ _ _ ↦ ⟨rfl, EventuallyEq.rfl⟩)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
