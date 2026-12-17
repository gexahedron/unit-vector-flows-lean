module

public import JainFirst.Floer.AffineHarmonicBodyParameters
public import JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! Quantitative margins for the actual harmonic compression. A sewn
child block is much shorter than its outer collar, and its inner collar
is wider than the finite span of the complete child subtree. -/

open Complex Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace MarkedAffineSplice

/-- Each input collar is at most one eighth of the finite marking width. -/
theorem harmonicInputRadius_le_eighth_width {n : ℕ} (d : Domain n) (hn : 2 ≤ n) (i : Fin n) :
    (harmonicAffineEndRadii d hn).input i ≤ inputWidth d (by omega) / 8 := by
  let hpos : 1 ≤ n := by omega
  let l : Fin n := first hpos
  let r : Fin n := ⟨1,by omega⟩
  have hLR : l ≠ r := by
    intro h
    have he := congrArg Fin.val h
    change (0 : ℕ) = 1 at he
    omega
  have hOther : ∃ j : Fin n, i ≠ j := by
    by_cases hi : i = l
    · exact ⟨r,fun he ↦ hLR (hi.symm.trans he)⟩
    · exact ⟨l,hi⟩
  obtain ⟨j,hij⟩ := hOther
  have hb (a : Fin n) :
      finiteCoordinate d (first hpos) ≤ finiteCoordinate d a ∧
        finiteCoordinate d a ≤ finiteCoordinate d (last hpos) := by
    constructor
    · exact (coordinate_strictMono d).monotone (Nat.zero_le _)
    · apply (coordinate_strictMono d).monotone
      have ha := a.isLt
      change a.val ≤ n - 1
      omega
  have hAbs : |finiteCoordinate d i - finiteCoordinate d j| ≤ inputWidth d hpos := by
    change |finiteCoordinate d i - finiteCoordinate d j| ≤
      finiteCoordinate d (last hpos) - finiteCoordinate d (first hpos)
    exact abs_le.2 ⟨by linarith only [(hb i).1,(hb j).2],by linarith only [(hb i).2,(hb j).1]⟩
  have hG := harmonicAffineEndRadii_input_le_gap d hn hij
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hG
  linarith only [hG,hAbs]

end MarkedAffineSplice

namespace DomainTree

open MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "U" => (T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "q" => T.affineHarmonicBodyCompressedParameters hT p

include hp

/-- The entire child's finite span is shorter than a quarter of its
outer collar in the original affine parent frame. -/
theorem affineHarmonicCompressed_childSpan_lt_quarter_outer (e : Fin T.edges) :
    (U).edgeDilation hU q.1 e * (U).assembledWidth hU q.1 e.succ <
      (U).affineEdgeOuterRadius hU (R p.2) e / 4 := by
  let ρ := (U).affineEdgeOuterRadius hU (R p.2) e
  let g := T.affineBodyInputGap hT p.2 e
  let W₀ := T.affineBodyBaseInputWidth hT p.2 e.succ
  let W := (U).assembledWidth hU q.1 e.succ
  let a := T.affineBodyCompressionWith hT R p.2 e
  have hρ : 0 < ρ := (R p.2 (T.parent e)).input_pos (T.slot e)
  have hg : 0 < g := T.affineBodyInputGap_pos hT p.2 e
  have hW₀ : 0 < W₀ := T.affineBodyBaseInputWidth_pos hT p.2 e.succ
  have hq : SewingPositive q := T.affineBodyCompressedParametersWith_positive hT R p hp
  have hW : 0 ≤ W := assembledWidth_nonneg U hU q.1 (fun f ↦ (hq f).le) e.succ
  have hM : (R p.2 e.succ).output = 2 * W₀ := by
    unfold affineHarmonicBodyEndRadii W₀ affineBodyBaseInputWidth
    exact harmonicAffineEndRadii_output _ _
  have ha : a ∈ Ioo 0 1 := T.affineBodyCompressionWith_mem_Ioo hT R p.2 e
  have hA : a = ρ / (ρ + 2 * g) := by
    calc
      a = ρ * W₀ / (ρ * W₀ + g * (R p.2 e.succ).output) := T.affineBodyCompressionWith_eq hT R p.2 e
      _ = ρ / (ρ + 2 * g) := by
        rw [hM,show ρ * W₀ + g * (2 * W₀) = (ρ + 2 * g) * W₀ by ring]
        exact mul_div_mul_right ρ (ρ + 2 * g) hW₀.ne'
  have hs₀ : 0 ≤ 2 * oneNodeScale (q.1 e) :=
    mul_nonneg two_pos.le (oneNodeScale_pos (hq e)).le
  have hs : 2 * oneNodeScale (q.1 e) < a / 2 := by
    change 2 * oneNodeScale (compressAffineSewingCoordinate a (p.1 e)) < a / 2
    rw [oneNodeScale_compressAffineSewingCoordinate ha]
    have h := mul_lt_mul_of_pos_left (oneNodeScale_lt (p.1 e)) ha.1
    linarith only [h]
  have hA' : a * g < ρ / 2 := by
    rw [hA,div_mul_eq_mul_div]
    apply (div_lt_iff₀ (add_pos hρ (mul_pos two_pos hg))).mpr
    nlinarith only [mul_pos hρ hρ]
  change (2 * oneNodeScale (q.1 e) * g / (g + W)) * W < ρ / 4
  calc
    _ ≤ (2 * oneNodeScale (q.1 e)) * g := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hg hW)).mpr
      nlinarith only [mul_nonneg (mul_nonneg hs₀ hg.le) hg.le]
    _ < (a / 2) * g := mul_lt_mul_of_pos_right hs hg
    _ < ρ / 4 := by linarith only [hA']

/-- The complete finite width is below (33/32) of the base width,
including a possible extension at the last input. -/
theorem affineHarmonicCompressed_assembledWidth_lt (v : Fin (T.edges+1)) :
    (U).assembledWidth hU q.1 v < (33 / 32 : ℝ) * T.affineBodyBaseInputWidth hT p.2 v := by
  classical
  have hWidth : inputWidth ((U).domain v) (arity_pos hU v) = T.affineBodyBaseInputWidth hT p.2 v := rfl
  have hBase := T.affineBodyBaseInputWidth_pos hT p.2 v
  rw [assembledWidth,hWidth]
  by_cases h : ∃ e, (U).parent e = v ∧ (U).lastInput e
  · obtain ⟨e,he,hLast⟩ := h
    subst v
    have hUnique (f : Fin T.edges) (hf : (U).parent f = (U).parent e ∧ (U).lastInput f) : f = e := by
      apply (hU).2.2.1 f e hf.1
      have hf' := hf.2
      change ((U).slot f).val + 1 = (U).arity ((U).parent f) at hf'
      change ((U).slot e).val + 1 = (U).arity ((U).parent e) at hLast
      have hAr := congrArg (fun a ↦ (U).arity a) hf.1
      exact Nat.add_right_cancel (hf'.trans (hAr.trans hLast.symm))
    rw [Finset.sum_eq_single e]
    · rw [dite_eq_left (show (U).parent e = (U).parent e ∧ (U).lastInput e from ⟨rfl,hLast⟩)]
      have hG : inputGap ((U).domain ((U).parent e)) ((U).slot e) = 1 := by
        unfold inputGap nextGap
        change ((U).slot e).val + 1 = (U).arity ((U).parent e) at hLast
        rw [dite_eq_right (not_lt_of_ge hLast.ge)]
      have hE : (2 * oneNodeScale (q.1 e)) * (U).assembledWidth hU q.1 e.succ /
          (1 + (U).assembledWidth hU q.1 e.succ) =
          (U).edgeDilation hU q.1 e * (U).assembledWidth hU q.1 e.succ := by
        unfold edgeDilation
        rw [hG]
        ring
      rw [hE]
      have hSpan := T.affineHarmonicCompressed_childSpan_lt_quarter_outer hT p hp e
      have hR : (U).affineEdgeOuterRadius hU (R p.2) e ≤
          T.affineBodyBaseInputWidth hT p.2 ((U).parent e) / 8 :=
        harmonicInputRadius_le_eighth_width (T.bodyDomains hT p.2 ((U).parent e)) ((hU).1 ((U).parent e)) ((U).slot e)
      linarith only [hSpan,hR]
    · intro f _ hfe
      exact dite_eq_right (fun hf ↦ hfe (hUnique f hf))
    · simp
  · have hSum : (∑ e : Fin (U).edges, if _ : (U).parent e = v ∧ (U).lastInput e then
          let w := (U).assembledWidth hU q.1 e.succ
          (2 * oneNodeScale (q.1 e)) * w / (1 + w) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      exact dite_eq_right (fun he ↦ h ⟨e,he⟩)
    simp only [hSum,add_zero]
    linarith only [hBase]

/-- An actual inner collar reaches past three halves of its child's
finite block span in the same affine frame. -/
theorem affineHarmonicCompressed_inner_gt_three_halves_span (e : Fin T.edges) :
    (3 / 2 : ℝ) * ((U).edgeDilation hU q.1 e * (U).assembledWidth hU q.1 e.succ) <
      (U).edgeDilation hU q.1 e * (R p.2 e.succ).output := by
  have hq : SewingPositive q := T.affineBodyCompressedParametersWith_positive hT R p hp
  have hδ := edgeDilation_pos U hU q.1 (fun f ↦ (hq f).le) e (hq e)
  have hW := T.affineHarmonicCompressed_assembledWidth_lt hT p hp e.succ
  have hW₀ := T.affineBodyBaseInputWidth_pos hT p.2 e.succ
  have hM : (R p.2 e.succ).output = 2 * T.affineBodyBaseInputWidth hT p.2 e.succ := by
    unfold affineHarmonicBodyEndRadii affineBodyBaseInputWidth
    exact harmonicAffineEndRadii_output _ _
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ hδ
  rw [hM]
  linarith only [hW,hW₀]

end DomainTree

end JainFirst.NativeInterface.V2
