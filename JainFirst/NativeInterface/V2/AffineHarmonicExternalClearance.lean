module

public import JainFirst.NativeInterface.V2.AffineHarmonicCollarMargins
public import JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineTreeCenteredMargins
import JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! External punctures outside a child block have room beyond twice its
actual harmonic outer collar. -/

open Complex Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace MarkedAffineSplice

private def harmonicDoubleInput {n : ℕ} (d : Domain n) (h : 2 ≤ n) (i : Fin n) :
    AffineEndRadii d (by omega) where
  input a := if a = i then 2 * (harmonicAffineEndRadii d h).input a else (harmonicAffineEndRadii d h).input a
  input_pos a := by
    split
    · exact mul_pos two_pos ((harmonicAffineEndRadii d h).input_pos a)
    · exact (harmonicAffineEndRadii d h).input_pos a
  input_separated a b hab := by
    have hA := harmonicAffineEndRadii_input_le_gap d h hab
    have hB := harmonicAffineEndRadii_input_le_gap d h hab.symm
    rw [norm_sub_rev] at hB
    have hD := (mul_pos (by norm_num : (0 : ℝ) < 8) ((harmonicAffineEndRadii d h).input_pos a)).trans_le hA
    by_cases ha : a = i
    · have hb : b ≠ i := fun he ↦ hab (ha.trans he.symm)
      rw [ite_eq_left ha,ite_eq_right hb]
      linarith only [hA,hB,hD]
    · by_cases hb : b = i
      · rw [ite_eq_right ha,ite_eq_left hb]
        linarith only [hA,hB,hD]
      · rw [ite_eq_right ha,ite_eq_right hb]
        linarith only [hA,hB,hD]
  output := (harmonicAffineEndRadii d h).output
  output_wide a := by
    let hp : 1 ≤ n := by omega
    have hWPos := DomainTree.inputWidth_pos_of_stable d h hp
    have hLow : finiteCoordinate d (first hp) ≤ finiteCoordinate d a :=
      (coordinate_strictMono d).monotone (Nat.zero_le _)
    have hHigh : finiteCoordinate d a ≤ finiteCoordinate d (last hp) := by
      apply (coordinate_strictMono d).monotone
      have ha := a.isLt
      change a.val ≤ n - 1
      omega
    have hAbs : ‖(finiteCoordinate d a : ℂ) - (affineOutputAnchor d hp : ℂ)‖ ≤ inputWidth d hp := by
      change ‖(finiteCoordinate d a : ℂ) - (finiteCoordinate d (first hp) : ℂ)‖ ≤
        finiteCoordinate d (last hp) - finiteCoordinate d (first hp)
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hLow)]
      exact sub_le_sub_right hHigh _
    have hR := harmonicInputRadius_le_eighth_width d h a
    rw [harmonicAffineEndRadii_output]
    split <;> linarith only [hAbs,hR,hWPos]

end MarkedAffineSplice

namespace DomainTree

variable {O : Type} (T : DomainTree O)

private theorem outer_not_mem_of_unrelated_owner {X : Type}
    (outer inner : Fin T.edges → Set X) (hT : T.Valid)
    (hIO : ∀ e, inner e ⊆ outer e)
    (hNested : ∀ e f, T.parent f = e.succ → outer f ⊆ inner e)
    (hSiblings : ∀ e f, T.parent e = T.parent f → e ≠ f → Disjoint (outer e) (outer f))
    {e : Fin T.edges} {v : Fin (T.edges+1)} {x : X}
    (hIn : x ∈ T.incomingCollar inner v)
    (hOut : ∀ f, T.parent f = v → x ∉ outer f)
    (hApart : ¬ Nonempty (T.DownPath e.succ v)) : x ∉ outer e := by
  intro he
  have he' : x ∈ T.incomingCollar outer e.succ := by rwa [incomingCollar_succ]
  have hv : x ∈ T.incomingCollar outer v := by
    cases v using Fin.cases with
    | zero => rw [incomingCollar_zero]; exact mem_univ _
    | succ f =>
      rw [incomingCollar_succ] at hIn ⊢
      exact hIO f hIn
  obtain ⟨_,P⟩ := (DownPath.fromRoot T hT e.succ).fork (DownPath.fromRoot T hT v)
  cases P with
  | left P => exact hApart ⟨P⟩
  | right f hf P =>
    have H := T.incomingCollar_of_path outer inner hIO hNested P he'
    rw [incomingCollar_succ] at H
    exact hOut f hf H
  | split f g hf hg hfg P Q =>
    have Hf := T.incomingCollar_of_path outer inner hIO hNested P he'
    have Hg := T.incomingCollar_of_path outer inner hIO hNested Q hv
    rw [incomingCollar_succ] at Hf Hg
    exact Set.disjoint_left.mp (hSiblings f g (hf.trans hg.symm) hfg) Hf Hg

variable (hT : T.Valid)

local notation "H" => (fun v ↦ harmonicAffineEndRadii (T.domain v) (And.left hT v))

private def harmonicDoubleOuter (e : Fin T.edges) : T.AffineTreeEndRadii hT :=
  fun v ↦ if hv : v = T.parent e then
    harmonicDoubleInput (T.domain v) (hT.1 v) (Fin.cast (congrArg T.arity hv.symm) (T.slot e))
  else H v

private theorem harmonicDoubleOuter_output (e : Fin T.edges) (v : Fin (T.edges+1)) :
    (T.harmonicDoubleOuter hT e v).output = (H v).output := by
  unfold harmonicDoubleOuter
  split <;> rfl

private theorem harmonicDoubleOuter_input_le (e : Fin T.edges) (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    (H v).input i ≤ (T.harmonicDoubleOuter hT e v).input i := by
  unfold harmonicDoubleOuter
  split
  · dsimp only [harmonicDoubleInput]
    split
    · linarith only [(H v).input_pos i]
    · exact le_rfl
  · exact le_rfl

private theorem harmonicDoubleOuter_at (e : Fin T.edges) :
    T.affineEdgeOuterRadius hT (T.harmonicDoubleOuter hT e) e =
      2 * T.affineEdgeOuterRadius hT H e := by
  unfold affineEdgeOuterRadius harmonicDoubleOuter
  rw [dite_eq_left rfl]
  unfold harmonicDoubleInput
  simp

variable {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun f ↦ le_of_lt (hp f))
local notation "A" => T.affineContract hT p hn

set_option maxHeartbeats 1800000 in
/-- An external input owned outside the sewn child subtree has distance
at least twice the actual outer collar radius in its parent frame. -/
theorem affineHarmonic_externalMark_ge_two_outer
    (hBound : ∀ f, T.edgeDilation hT p.1 f * (H f.succ).output < T.affineEdgeOuterRadius hT H f)
    (e : Fin T.edges) (x : T.KeptInput {f | p.1 f = 0})
    (hApart : ¬ Nonempty (T.DownPath e.succ x.val.1)) :
    2 * T.affineEdgeOuterRadius hT H e ≤
      T.affineCenteredNodeDistance hT p hn e
        (((A).gauge x.val.1).toFun ((T.domain x.val.1).puncture x.val.2.succ)) := by
  let R := T.harmonicDoubleOuter hT e
  let z := (T.domain x.val.1).puncture x.val.2.succ
  let y := ((A).gauge x.val.1).toFun z
  have hB (f : Fin T.edges) :
      T.edgeDilation hT p.1 f * (R f.succ).output < T.affineEdgeOuterRadius hT R f := by
    rw [T.harmonicDoubleOuter_output hT e f.succ]
    exact (hBound f).trans_le (T.harmonicDoubleOuter_input_le hT e (T.parent f) (T.slot f))
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain x.val.1).puncture_mem_discBoundary x.val.2.succ)
  have hz0 : z ≠ (T.domain x.val.1).puncture 0 := fun he ↦ Fin.succ_ne_zero _
    (polygonDomain_puncture_injective _ he)
  have hCap : ‖outputHalfPlaneCoordinate (T.domain x.val.1) z - (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)‖ ≤
      (R x.val.1).input x.val.2 := by
    rw [show outputHalfPlaneCoordinate (T.domain x.val.1) z = (finiteCoordinate (T.domain x.val.1) x.val.2 : ℂ)
      from finitePuncture_coordinate _ _,sub_self,norm_zero]
    exact ((R x.val.1).input_pos x.val.2).le
  have hY : y ∈ T.ownBeforePunctures hT R p hp x.val.1 :=
    T.ownBeforePunctures_at_input hT R p hp x hz hz0 hCap
  have hOut := T.outer_not_mem_of_unrelated_owner
    (T.outerBeforePunctures hT R p hp) (T.innerBeforePunctures hT R p hp) hT
    (T.inner_subset_outer_before hT R p hp hB) (T.nested_before hT R p hp)
    (T.siblings_disjoint_before hT R p hp) hY.2.1 hY.2.2 hApart
  apply le_of_not_gt
  intro hlt
  apply hOut
  refine ⟨hY.1,?_⟩
  rwa [T.harmonicDoubleOuter_at hT e]

end DomainTree

end JainFirst.NativeInterface.V2
