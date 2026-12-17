module
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout

/-! Literal clock germs on an actual cylindrical tail. Equality is on
the original closed-strip neighbourhood, not just at sampled points. -/

@[expose] public noncomputable section

open Filter Set Topology TauCeti
open scoped Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

/-- After the original bounded time clock reaches its signed plateau,
both it and the actual taper have exactly the full-width frozen germ.
The physical time `t` remains in the original closed strip. -/
theorem actualMovingTail_clocks_eventuallyEq_frozenGerm
    (forward d : Bool) {R : ℝ} (hR : 1 ≤ R)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength R s) :
    let live (z : Point) :=
      ((c (stripParameter z.1),(chordParameter z.2 : ℝ)),
        taperedGaugeClock forward (stripParameter z.1,chordParameter z.2))
    let frozen (z : Point) :=
      ((if d then R+1 else -(R+1),z.2),
        (1-z.2)*movingBoundaryClock forward (face d))
    ∀ᶠ s in tail d, ∀ t ∈ Width, live (s,t) = frozen (s,t) ∧
      live =ᶠ[𝓝[closedStrip] (s,t)] frozen := by
  dsimp only
  let live (z : Point) := ((c (stripParameter z.1),(chordParameter z.2 : ℝ)),
    taperedGaugeClock forward (stripParameter z.1,chordParameter z.2))
  let frozen (z : Point) := ((if d then R+1 else -(R+1),z.2),
    (1-z.2)*movingBoundaryClock forward (face d))
  let U : Set Point := {z | if d then R+1 < z.1 else z.1 < -(R+1)}
  have hU : IsOpen U := by
    cases d
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_const continuous_fst
  have hTail : ∀ᶠ s in tail d, if d then R+1 < s else s < -(R+1) := by
    cases d
    · exact eventually_lt_atBot (-(R+1))
    · exact eventually_gt_atTop (R+1)
  have hPlateau (z : Point) (hz : z ∈ closedStrip) (hzU : z ∈ U) : live z = frozen z := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    apply Prod.ext
    · apply Prod.ext
      · change c (stripParameter z.1) = _
        rw [hc]
        cases d
        · exact continuationBoundedLength_left_const hR₀ (show z.1 < -(R+1) from hzU).le
        · exact continuationBoundedLength_right_const hR₀ (show R+1 < z.1 from hzU).le
      · exact ht
    · change ((1-(chordParameter z.2 : ℝ)) * movingBoundaryClock forward (stripParameter z.1)) = _
      rw [ht]
      apply congrArg (fun k : ℝ ↦ (1-z.2)*k)
      cases d
      · have hp : z.1 ≤ 0 := by have h := (show z.1 < -(R+1) from hzU); linarith
        exact (movingBoundaryClock_nonpos forward hp).trans (movingBoundaryClock_chordStart forward).symm
      · have hp : 1 ≤ z.1 := by have h := (show R+1 < z.1 from hzU); linarith
        exact (movingBoundaryClock_one_le forward hp).trans (movingBoundaryClock_chordFinish forward).symm
  filter_upwards [hTail] with s hs t ht
  refine ⟨hPlateau (s,t) ht hs,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show (s,t) ∈ U from hs)),self_mem_nhdsWithin]
    with z hzU hz
  exact hPlateau z hz hzU

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMovingTail_clocks_eventuallyEq_frozenGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMovingTail_clocks_eventuallyEq_frozenGerm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
