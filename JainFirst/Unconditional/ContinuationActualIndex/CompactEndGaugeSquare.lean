module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors
public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplice
public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplicedPrincipal

/-! Extend the spliced full-chord gauge to the closed parameter square, with its exact values on both vertical sides. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open TauCeti
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => (ite (d = true) chordFinish chordStart)

variable (g : Bool → ℝ → V ≃L[ℝ] V)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ V)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width)
    (hi : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width)

include hzero hg hi in
theorem exists_square (form : V → V → ℝ)
    (hform : ∀ d t, t ∈ Width → ∀ v w, form (g d t v) (g d t w) = form v w) :
    ∃ A : Square → V ≃L[ℝ] V,
      Continuous (fun q ↦ (A q).toContinuousLinearMap) ∧
      Continuous (fun q ↦ (A q).symm.toContinuousLinearMap) ∧
      (∀ q v w, form (A q v) (A q w) = form v w) ∧
      (∀ z ∈ closedStrip, A (stripParameter z.1,chordParameter z.2) = gauge g z) ∧
      ∀ d (t : ChordInterval), A (face d,t) = g d t := by
  obtain ⟨c,hc,hL,hR⟩ := exists_continuationIndex_compactSpliceClock
  let k (s : ChordInterval) := chordParameter (c s)
  let a (q : Square) := (1 - (k q.1 : ℝ)) * (q.2 : ℝ)
  let b (q : Square) := (k q.1 : ℝ) * (q.2 : ℝ)
  have hk : Continuous (fun q : Square ↦ (k q.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (c.continuous.comp continuous_fst))
  have ht : Continuous (fun q : Square ↦ (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have ha : Continuous a := (continuous_const.sub hk).mul ht
  have hb : Continuous b := hk.mul ht
  have hmul {x y : ℝ} (hx : x ∈ Width) (hy : y ∈ Width) : x * y ∈ Width :=
    ⟨mul_nonneg hx.1 hy.1,(mul_le_mul_of_nonneg_left hy.2 hx.1).trans (by simpa using hx.2)⟩
  have ha' (q : Square) : a q ∈ Width :=
    hmul ⟨sub_nonneg.mpr (k q.1).property.2,sub_le_self _ (k q.1).property.1⟩ q.2.property
  have hb' (q : Square) : b q ∈ Width := hmul (k q.1).property q.2.property
  let A (q : Square) := (g true (b q)).trans (g false (a q))
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · exact ((hg false).continuousOn.comp_continuous ha ha').clm_comp
      ((hg true).continuousOn.comp_continuous hb hb')
  · exact ((hi true).continuousOn.comp_continuous hb hb').clm_comp
      ((hi false).continuousOn.comp_continuous ha ha')
  · intro q v w
    exact (hform false _ (ha' q) (g true _ v) (g true _ w)).trans (hform true _ (hb' q) v w)
  · intro z hz
    have hc' : (k (stripParameter z.1) : ℝ) = Real.smoothTransition z.1 := by
      unfold k
      rw [hc]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one
        (show Real.smoothTransition z.1 ∈ Width from
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))
    have ht' : (chordParameter z.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    simp only [A,a,b,hc',ht',gauge,leftTime,rightTime,clock]
  · have kl : (k chordStart : ℝ) = 0 := by
      unfold k
      rw [hL]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one))
    have kr : (k chordFinish : ℝ) = 1 := by
      unfold k
      rw [hR]
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one))
    intro d t
    change (k 0 : ℝ) = 0 at kl
    change (k 1 : ℝ) = 1 at kr
    cases d <;> ext x <;> simp [A,a,b,kl,kr,hzero]

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
