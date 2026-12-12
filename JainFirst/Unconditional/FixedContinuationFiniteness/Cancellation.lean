module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Transition
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! The same endpoint function applies to every piece of a matched chain. Its interior terms cancel, leaving only the class difference and the central transition integral. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Unconditional.FixedContinuationChain

theorem limit_by_cancellation {X V : Type} [AddCommGroup V] {N : ℕ}
    (j : Fin (N+1)) (A : V →ₗ[ℤ] ℝ) (cost : X → ℝ)
    {o i : X} {a b : Fin (N+1) → X}
    (ho : a 0 = o) (hi : b (Fin.last N) = i) (hm : ∀ t : Fin N, b t.castSucc = a t.succ)
    (F : ℕ → V) (G : Fin (N+1) → V) (k : Fin (N+1) → ℤ)
    (e : ℕ → ℝ) (w : Fin (N+1) → ℝ) {f : ℕ → ℝ} {g : ℝ}
    (h : Tendsto f atTop (𝓝 g))
    (hu : ∀ m, e m = A (F m) + cost i - cost o + f m)
    (hv : ∀ t, w t = A (G t) + cost (b t) - cost (a t) + (if t = j then g else 0))
    (hd : ∀ m, A (F m - ∑ t, G t) = -Real.pi * ((∑ t, k t) : ℤ)) :
    Tendsto e atTop (𝓝 ((∑ t, w t) - Real.pi * ((∑ t, k t) : ℤ))) := by
  let c := ∑ t, w t
  have hw : c = (∑ t, (A (G t) + cost (b t) - cost (a t))) + g := by
    unfold c
    simp_rw [hv]
    rw [Finset.sum_add_distrib]
    simp
  have ht := (h.sub_const g).const_add (c - Real.pi * ((∑ t, k t) : ℤ))
  rw [sub_self,add_zero] at ht
  apply ht.congr'
  filter_upwards with m
  have ha := hd m
  rw [map_sub,map_sum] at ha
  have hb := matched_cap_difference cost (A (F m)) (fun t ↦ A (G t)) ho hi hm
  rw [hu m,hw]
  linarith

open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)

def left {X : Type} (key : Bool → C(ChordInterval, M) → X) (i : Fin (N+1)) : X :=
  key (decide (S.zeroIndex < i)) (C.outPath i)

def right {X : Type} (key : Bool → C(ChordInterval, M) → X) (i : Fin (N+1)) : X :=
  key (decide (S.zeroIndex ≤ i)) (C.inPath i)

theorem left_out {X : Type} (key : Bool → C(ChordInterval, M) → X) (hm : C.Matched) :
    left C key 0 = key false output := by
  simp [left,hm.1]

theorem right_in {X : Type} (key : Bool → C(ChordInterval, M) → X) (hm : C.Matched) :
    right C key (Fin.last N) = key true input := by
  simp [right,hm.2.1,Fin.le_last]

theorem adjacent {X : Type} (key : Bool → C(ChordInterval, M) → X) (hm : C.Matched)
    (t : Fin N) : right C key t.castSucc = left C key t.succ := by
  have hh : S.zeroIndex ≤ t.castSucc ↔ S.zeroIndex < t.succ := Nat.lt_succ_iff.symm
  have he : decide (S.zeroIndex ≤ t.castSucc) = decide (S.zeroIndex < t.succ) := by
    simp only [hh]
  rw [right,left,hm.2.2 t,he]

theorem left_center {X : Type} (key : Bool → C(ChordInterval, M) → X) :
    left C key S.zeroIndex = key false C.central.outChord.val := by
  simp [left,MatchedLevelChain.outPath]

theorem right_center {X : Type} (key : Bool → C(ChordInterval, M) → X) :
    right C key S.zeroIndex = key true C.central.inChord.val := by
  simp [right,MatchedLevelChain.inPath]

theorem left_end {X : Type} (key : Bool → C(ChordInterval, M) → X)
    (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) :
    left C key i = key (C.level ⟨i,hi⟩).sign (C.level ⟨i,hi⟩).outChord.val := by
  rw [left,MatchedLevelChain.outPath,dite_eq_right hi]
  exact congrArg (fun d ↦ key d (C.level ⟨i,hi⟩).outChord.val) (C.level_sign ⟨i,hi⟩).symm

theorem right_end {X : Type} (key : Bool → C(ChordInterval, M) → X)
    (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) :
    right C key i = key (C.level ⟨i,hi⟩).sign (C.level ⟨i,hi⟩).inChord.val := by
  have hh : S.zeroIndex ≤ i ↔ S.zeroIndex < i := ⟨fun h ↦ h.lt_of_ne hi.symm, le_of_lt⟩
  have he : decide (S.zeroIndex ≤ i) = decide (S.zeroIndex < i) := by simp only [hh]
  rw [right,MatchedLevelChain.inPath,dite_eq_right hi,he]
  exact congrArg (fun d ↦ key d (C.level ⟨i,hi⟩).inChord.val) (C.level_sign ⟨i,hi⟩).symm

end JainFirst.Unconditional.FixedContinuationFiniteness
