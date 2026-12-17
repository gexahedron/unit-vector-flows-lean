module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock

/-! The exact bounded-length clock in the original coefficient construction
is already its literal frozen value deep in each end collar. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
open JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

theorem fullChordJet_continuationBoundedLength (out : Bool) {R : ℝ} (hR : 0 ≤ R)
    (ρ : ℝ → ℝ) (hρ : ∀ s, 0 ≤ ρ s) :
    FullChordJet (fun z : Point ↦ continuationBoundedLength R z.1)
      (fun _ : Point ↦ if out = true then -(R+1) else R+1) (tail out) ρ := by
  let c : ℝ := if out = true then -(R + 1) else R + 1
  let a := fun _ : Point ↦ c
  let f := fun z : Point ↦ continuationBoundedLength R z.1
  apply (FullChordJet.refl a (tail out) ρ hρ).congr
  · have hTail : ∀ᶠ s in tail out, if out = true then s < -(R+1) else R+1 < s := by
      cases out
      · exact eventually_gt_atTop (R+1)
      · exact eventually_lt_atBot (-(R+1))
    have hPoint (z : Point) (hz : if out = true then z.1 < -(R+1) else R+1 < z.1) :
        a z = f z := by
      cases out
      · exact (continuationBoundedLength_right_const hR hz.le).symm
      · exact (continuationBoundedLength_left_const hR hz.le).symm
    let U : Set Point := {z | if out = true then z.1 < -(R+1) else R+1 < z.1}
    have hU : IsOpen U := by
      cases out
      · exact isOpen_lt continuous_const continuous_fst
      · exact isOpen_lt continuous_fst continuous_const
    filter_upwards [hTail] with s hs t _
    refine ⟨hPoint (s,t) hs, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show (s,t) ∈ U from hs))]
      with z hz
    exact hPoint z hz
  · exact Eventually.of_forall (fun _ _ _ ↦ ⟨rfl, EventuallyEq.rfl⟩)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
