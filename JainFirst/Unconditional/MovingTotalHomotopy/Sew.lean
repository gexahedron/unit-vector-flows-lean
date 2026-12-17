module
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuousSquareClassSewing
public import JainFirst.Unconditional.MovingTotalHomotopy.Clocks
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Two tracked squares contribute their sum to the integral physical class, with the original labels. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.BlockG2

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]
variable {u v : C(ChordInterval × ChordInterval,M)}
  {c : ℝ → C(ChordInterval × ChordInterval,M)} {l r : ℝ → ℝ}


open JainFirst.Unconditional.ContinuationLevelClass

theorem Tracks.classes [LocallyCompactSpace M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L H : Set M} (ρ : SquareNeighborhoodRetracts M F L H) (hL : IsClosed L) (hH : IsClosed H)
    (h : Tracks u v c l r) (hd : Tendsto (fun R ↦ r R - l R) atTop atTop)
    (hu : ∀ s, u (s,0) ∈ L) (hu' : ∀ s, u (s,1) ∈ H)
    (hv : ∀ s, v (s,0) ∈ L) (hv' : ∀ s, v (s,1) ∈ H)
    (hm : ∀ t, u (chordFinish,t) = v (chordStart,t))
    (ho : ∀ᶠ R in atTop, ∀ t, c R (chordStart,t) = u (chordStart,t))
    (hi : ∀ᶠ R in atTop, ∀ t, c R (chordFinish,t) = v (chordFinish,t)) :
    ∀ᶠ R in atTop, ∀ (hc : ∀ s, c R (s,0) ∈ L) (hc' : ∀ s, c R (s,1) ∈ H),
      signedSquareClass (stripLabels L H) false true (c R) hc hc' =
        signedSquareClass (stripLabels L H) false true u hu hu' +
          signedSquareClass (stripLabels L H) false true v hv hv' := by
  let K := range u ∪ range v
  have hK : IsCompact K := (isCompact_range u.continuous).union (isCompact_range v.continuous)
  obtain ⟨ε,hε,hc⟩ :=
    exists_pos_signedClass_eq_sum_near_reference_sewn_clocks ρ hK hL hH
  filter_upwards [h.clocks hd ho hi hε,ho,hi] with R hR h₀ h₁ hc₀ hc₁
  let f : Fin 3 → C(CI,M) := ![signedSquareEnd u 0,signedSquareEnd u 1,signedSquareEnd v 1]
  let p : Fin 2 → C(Square,M) := ![u,v]
  let seam : Fin 3 → CI := ![chordStart,stripParameter (middle l r R),chordFinish]
  let q : ∀ i : Fin 2, Path (seam i.castSucc) (seam i.succ) := by
    intro i
    refine Fin.cases (leftClock (middle l r R) (l R)) ?_ i
    exact Fin.cases (rightClock (middle l r R) (r R)) (fun k ↦ Fin.elim0 k)
  have hlo : ∀ i s, p i (s,0) ∈ L := by
    intro i; fin_cases i; exact hu; exact hv
  have hhi : ∀ i s, p i (s,1) ∈ H := by
    intro i; fin_cases i; exact hu'; exact hv'
  have he := hc (c R) hc₀ hc₁ (N := 1) f h₀ h₁ p (by
    intro i
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right) hlo hhi (by
      intro i; fin_cases i; exact fun _ ↦ rfl; exact fun t ↦ (hm t).symm)
    (by intro i; fin_cases i <;> exact fun _ ↦ rfl)
    seam rfl rfl q (by
      intro i; fin_cases i; exact hR.1; exact hR.2)
  rw [Fin.sum_univ_two] at he
  exact he

end JainFirst.Unconditional.MovingTotalHomotopy
