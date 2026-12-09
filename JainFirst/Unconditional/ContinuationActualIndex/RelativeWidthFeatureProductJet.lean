module
public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Normed.Operator.Prod

/-! Product of exact relative closed-strip first jets with the same rate. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1100000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact relative value and within derivative at the same original width. -/
def RelativeWidthJetBound (l : Filter ℝ) (ρ : ℝ → ℝ) (v w : Point → X) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width, ‖v (s,t)-w (s,t)‖ +
    ‖fderivWithin ℝ v closedStrip (s,t)-fderivWithin ℝ w closedStrip (s,t)‖ ≤ B*ρ s

theorem RelativeWidthJetBound.prodMk {l : Filter ℝ} {ρ : ℝ → ℝ}
    {v v' : Point → X} {w w' : Point → Y}
    (hv : DifferentiableOn ℝ v closedStrip) (hv' : DifferentiableOn ℝ v' closedStrip)
    (hw : DifferentiableOn ℝ w closedStrip) (hw' : DifferentiableOn ℝ w' closedStrip)
    (hV : RelativeWidthJetBound l ρ v v') (hW : RelativeWidthJetBound l ρ w w') :
    RelativeWidthJetBound l ρ (fun z ↦ (v z,w z)) (fun z ↦ (v' z,w' z)) := by
  obtain ⟨B,hB,hBV⟩ := hV
  obtain ⟨C,hC,hCW⟩ := hW
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hBV,hCW] with s hBs hCs t ht
  let z : Point := (s,t)
  have hz : z ∈ closedStrip := ht
  let P := fderivWithin ℝ v closedStrip z
  let P' := fderivWithin ℝ v' closedStrip z
  let Q := fderivWithin ℝ w closedStrip z
  let Q' := fderivWithin ℝ w' closedStrip z
  have hd : fderivWithin ℝ (fun z ↦ (v z,w z)) closedStrip z = P.prod Q :=
    ((hv z hz).hasFDerivWithinAt.prodMk (hw z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have hd' : fderivWithin ℝ (fun z ↦ (v' z,w' z)) closedStrip z = P'.prod Q' :=
    ((hv' z hz).hasFDerivWithinAt.prodMk (hw' z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have hsub : P.prod Q - P'.prod Q' = (P-P').prod (Q-Q') := by
    apply ContinuousLinearMap.ext
    intro p
    rfl
  change ‖(v z,w z)-(v' z,w' z)‖ +
    ‖fderivWithin ℝ (fun z ↦ (v z,w z)) closedStrip z -
      fderivWithin ℝ (fun z ↦ (v' z,w' z)) closedStrip z‖ ≤ _
  rw [hd,hd',hsub,ContinuousLinearMap.opNorm_prod]
  change max ‖v z-v' z‖ ‖w z-w' z‖ + max ‖P-P'‖ ‖Q-Q'‖ ≤ _
  calc
    _ ≤ (‖v z-v' z‖ + ‖w z-w' z‖) + (‖P-P'‖ + ‖Q-Q'‖) := by
      apply add_le_add <;> exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    _ = (‖v z-v' z‖ + ‖P-P'‖) + (‖w z-w' z‖ + ‖Q-Q'‖) := by ring
    _ ≤ B*ρ s+C*ρ s := add_le_add (hBs t ht) (hCs t ht)
    _ = _ := (add_mul _ _ _).symm

/-- Exact closed-strip germs have zero relative width-jet difference. -/
theorem RelativeWidthJetBound.of_germ {l : Filter ℝ} {ρ : ℝ → ℝ} {v w : Point → X}
    (h : ∀ᶠ s in l, ∀ t ∈ Width, v =ᶠ[𝓝[closedStrip] (s,t)] w) :
    RelativeWidthJetBound l ρ v w := by
  refine ⟨0,le_rfl,h.mono ?_⟩
  intro s hs t ht
  have hz : (s,t) ∈ closedStrip := ht
  rw [(hs t ht).self_of_nhdsWithin hz,(hs t ht).fderivWithin_eq_of_mem hz,
    sub_self,sub_self,norm_zero,norm_zero,zero_add,zero_mul]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthJetBound.prodMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RelativeWidthJetBound.prodMk

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthJetBound.of_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RelativeWidthJetBound.of_germ

end JainFirst.Unconditional.ContinuationActualIndex
