module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Local signed representatives of the same positive fields have a unique
common value along the trace whenever actual positive points approach it. -/

open Filter Function Set Topology
open scoped Topology

public section

namespace JainFirst.NativeInterface.V2

variable {A X V F : Type*} [TopologicalSpace A] [TopologicalSpace V] [T2Space V]

/-- Choose one common trace from local signed representatives. Positive
readback and the prescribed value at each nodal center are both exact. -/
theorem exists_sharedSignedTrace (read : F → X → V) (hRead : Injective read)
    (default : F) (positive nodal : A → F) {S C P N : Set A}
    (Smooth : (A → F) → Set A → Prop)
    (hContinuous : ∀ {g U}, Smooth g U → ∀ x, ContinuousOn (fun a ↦ read (g a) x) U)
    (hApproach : ∀ a ∈ S ∩ C, ∃ seq : ℕ → A, Tendsto seq atTop (𝓝 a) ∧
      ∀ᶠ k in atTop, seq k ∈ S ∩ P)
    (hLocal : ∀ a ∈ S ∩ C, ∃ (W : Set A) (g : A → F), IsOpen W ∧ a ∈ W ∧
      Smooth g (W ∩ S) ∧ EqOn g positive (W ∩ (S ∩ P)) ∧ (a ∈ N → g a = nodal a)) :
    ∃ f : A → F, EqOn f positive ((S ∩ C) ∩ P) ∧ EqOn f nodal ((S ∩ C) ∩ N) ∧
      ∀ a ∈ S ∩ C, ∃ (W : Set A) (g : A → F), IsOpen W ∧ a ∈ W ∧
        Smooth g (W ∩ S) ∧ EqOn g f (W ∩ (S ∩ C)) := by
  classical
  choose W g hW hPoint hSmooth hP hN using fun a : ↥(S ∩ C) ↦ hLocal a.val a.property
  let f (a : A) : F := if h : a ∈ S ∩ C then g ⟨a,h⟩ a else default
  have hf (a : ↥(S ∩ C)) : f a.val = g a a.val := dite_eq_left a.property
  have hAgree (a b : ↥(S ∩ C)) (hb : b.val ∈ W a) : g a b.val = g b b.val := by
    obtain ⟨seq,hLimit,hSeq⟩ := hApproach b.val b.property
    have hIn (w : ↥(S ∩ C)) (hw : b.val ∈ W w) : ∀ᶠ k in atTop, seq k ∈ W w :=
      hLimit.eventually ((hW w).mem_nhds hw)
    have hWithin (w : ↥(S ∩ C)) (hw : b.val ∈ W w) :
        Tendsto seq atTop (𝓝[W w ∩ S] b.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨hLimit, ((hIn w hw).and hSeq).mono (fun _ h ↦ ⟨h.1,h.2.1⟩)⟩
    apply hRead
    funext x
    have hA := ((hContinuous (hSmooth a) x) b.val ⟨hb,b.property.1⟩).tendsto.comp (hWithin a hb)
    have hB := ((hContinuous (hSmooth b) x) b.val ⟨hPoint b,b.property.1⟩).tendsto.comp
      (hWithin b (hPoint b))
    refine tendsto_nhds_unique_of_eventuallyEq hA hB ?_
    filter_upwards [hIn a hb,hIn b (hPoint b),hSeq] with k ha hb' hk
    change read (g a (seq k)) x = read (g b (seq k)) x
    rw [hP a ⟨ha,hk⟩, hP b ⟨hb',hk⟩]
  refine ⟨f,?_,?_,?_⟩
  · intro a ha
    let z : ↥(S ∩ C) := ⟨a,ha.1⟩
    exact (hf z).trans (hP z ⟨hPoint z,ha.1.1,ha.2⟩)
  · intro a ha
    let z : ↥(S ∩ C) := ⟨a,ha.1⟩
    exact (hf z).trans (hN z ha.2)
  · intro a ha
    let z : ↥(S ∩ C) := ⟨a,ha⟩
    refine ⟨W z,g z,hW z,hPoint z,hSmooth z,?_⟩
    intro b hb
    exact (hAgree z ⟨b,hb.2⟩ hb.1).trans (hf ⟨b,hb.2⟩).symm

end JainFirst.NativeInterface.V2
