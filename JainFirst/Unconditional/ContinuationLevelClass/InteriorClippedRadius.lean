module

public import JainFirst.Floer.StripEndTopology
public import Mathlib.Analysis.Complex.Basic

/-!
# Exact finite physical radii on the actual compactified strip

Only the longitudinal coordinate is clamped, beyond both genuine
outer cuts. In the interior rectangle the inverse is literally
`stripParameter`. A physical annulus separated from both clamping
positions therefore defines a genuine compact-source supported
surgery, retaining both full original end chords.
-/

@[expose] public noncomputable section

open Complex Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- Bounded real readout in the genuine original compactification. -/
def interiorSurgeryClippedLength (A B : ℝ) (s : ChordInterval) : ℝ :=
  (max (A : EReal) (min (B : EReal) (stripParameterHomeomorph.symm s))).toReal

theorem continuous_interiorSurgeryClippedLength (A B : ℝ) :
    Continuous (interiorSurgeryClippedLength A B) := by
  have hg : Continuous fun x : EReal ↦ max (A:EReal) (min (B:EReal) x) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmem (x : EReal) :
      max (A:EReal) (min (B:EReal) x) ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
    exact ⟨ne_bot_of_gt (lt_max_of_lt_left (EReal.bot_lt_coe _)),
      ne_top_of_lt (max_lt (EReal.coe_lt_top _) (min_lt_of_left_lt (EReal.coe_lt_top _)))⟩
  exact EReal.continuousOn_toReal.comp_continuous (hg.comp stripParameterHomeomorph.symm.continuous)
    fun t ↦ hmem _

theorem interiorSurgeryClippedLength_stripParameter (A B s : ℝ) :
    interiorSurgeryClippedLength A B (stripParameter s) = max A (min B s) := by
  have h : stripParameterHomeomorph.symm (stripParameter s) = (s : EReal) :=
    stripParameterHomeomorph.symm_apply_eq.mpr (stripParameterHomeomorph_coe s).symm
  unfold interiorSurgeryClippedLength
  rw [h,← EReal.coe_strictMono.monotone.map_min,← EReal.coe_strictMono.monotone.map_max,EReal.toReal_coe]

theorem interiorSurgeryClippedLength_start (A B : ℝ) :
    interiorSurgeryClippedLength A B chordStart = A := by
  have h : stripParameterHomeomorph.symm chordStart = ⊥ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_bot.symm
  unfold interiorSurgeryClippedLength
  rw [h,min_eq_right bot_le,max_eq_left bot_le,EReal.toReal_coe]

theorem interiorSurgeryClippedLength_finish (A B : ℝ) (hab : A ≤ B) :
    interiorSurgeryClippedLength A B chordFinish = B := by
  have h : stripParameterHomeomorph.symm chordFinish = ⊤ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_top.symm
  unfold interiorSurgeryClippedLength
  rw [h,min_eq_left le_top,max_eq_right (EReal.coe_le_coe_iff.2 hab),EReal.toReal_coe]

/-- Away from the two clamps, the readout's inverse is the *actual*
native longitudinal parameter, not an affine reparametrization. -/
theorem interiorSurgeryClippedLength_actual (A B : ℝ) (hab : A ≤ B) (s : ChordInterval)
    (hs : interiorSurgeryClippedLength A B s ∈ Ioo A B) :
    stripParameter (interiorSurgeryClippedLength A B s) = s := by
  obtain ⟨s,rfl⟩ := stripParameterHomeomorph.surjective s
  induction s
  · rw [stripParameterHomeomorph_bot,interiorSurgeryClippedLength_start] at hs
    exact (lt_irrefl A hs.1).elim
  · rename_i t
    rw [stripParameterHomeomorph_coe,interiorSurgeryClippedLength_stripParameter] at hs ⊢
    have ha : A < t := by
      by_contra! h
      have hA : max A (min B t) = A := max_eq_left ((min_le_right _ _).trans h)
      rw [hA] at hs
      exact (lt_irrefl A hs.1)
    have hb : t < B := by
      by_contra! h
      rw [min_eq_left h,max_eq_right hab] at hs
      exact (lt_irrefl B hs.2)
    rw [min_eq_right hb.le,max_eq_right ha.le]
  · rw [stripParameterHomeomorph_top,interiorSurgeryClippedLength_finish _ _ hab] at hs
    exact (lt_irrefl B hs.2).elim

/-- The genuinely continuous compactified radius, equal to native
physical distance wherever the cuts have not clamped. -/
def interiorSurgeryRadius (A B x y : ℝ) : C(ChordInterval × ChordInterval,ℝ) :=
  ⟨fun q ↦ ‖(↑(interiorSurgeryClippedLength A B q.1 - x):ℂ) +
      (↑((q.2:ℝ) - y):ℂ)*Complex.I‖,by
    have hx : Continuous (fun q : ChordInterval × ChordInterval ↦
        interiorSurgeryClippedLength A B q.1 - x) :=
      ((continuous_interiorSurgeryClippedLength A B).comp continuous_fst).sub continuous_const
    have hy : Continuous (fun q : ChordInterval × ChordInterval ↦ (q.2:ℝ) - y) :=
      (continuous_subtype_val.comp continuous_snd).sub continuous_const
    have hI : Continuous (fun _ : ChordInterval × ChordInterval ↦ Complex.I) :=
      continuous_const
    exact ((Complex.continuous_ofReal.comp hx).add
      ((Complex.continuous_ofReal.comp hy).mul hI)).norm⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryClippedLength_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryClippedLength_actual

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius
