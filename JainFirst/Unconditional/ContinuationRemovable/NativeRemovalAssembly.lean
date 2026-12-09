module

public import JainFirst.Unconditional.ContinuationRemovable.FinitePunctureAssembly
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore

/-! Exact whole-source continuation recovery from the local removed germs:
the original real equation and every point of the moving trace are kept. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

theorem localContinuationEquation_congr_nhds {D : ContinuationData form}
    {v w : R2 → M} {q : R2} (h : w =ᶠ[𝓝 q] v)
    (he : LocalContinuationEquation D v q) : LocalContinuationEquation D w q := by
  unfold LocalContinuationEquation at he ⊢
  rw [h.eq_of_nhds, h.mfderiv_eq (I := Ib) (I' := I)]
  exact he

omit [IsManifold I ∞ M] in
theorem continuation_openStrip_mem_closed_nhds {q : R2} (hq : q ∈ openStrip) :
    closedStrip ∈ 𝓝 q := by
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  exact mem_of_superset (ho.mem_nhds hq) (fun _ hx ↦ ⟨hx.1.le,hx.2.le⟩)

/-- Assembly is exact at interior and boundary punctures. No requirement about
removing a puncture by changing the outer chords or retaining a new subgroup. -/
theorem exists_remove_finite_native_punctures
    {D : ContinuationData form} {u : R2 → M} {Z : Set R2} (hZ : Z.Finite)
    {lower upper : ℝ → Set M} {K : Set M}
    (hu : ContMDiffOn Ib I ∞ u (closedStrip \ Z))
    (hEq : ∀ q ∈ openStrip \ Z, LocalContinuationEquation D u q)
    (hlo : ∀ s, (s,0) ∉ Z → u (s,0) ∈ lower s)
    (hup : ∀ s, (s,1) ∉ Z → u (s,1) ∈ upper s)
    (hConf : MapsTo u (closedStrip \ Z) K)
    (hLocal : ∀ p : Z, ∃ (U : Set R2) (w : R2 → M), IsOpen U ∧ p.1 ∈ U ∧
      ContMDiffOn Ib I ∞ w (closedStrip ∩ U) ∧
      EqOn w u ((closedStrip ∩ U) \ {p.1}) ∧
      (p.1 ∈ openStrip → LocalContinuationEquation D w p.1) ∧
      (p.1.2 = 0 → w p.1 ∈ lower p.1.1) ∧
      (p.1.2 = 1 → w p.1 ∈ upper p.1.1) ∧ w p.1 ∈ K) :
    ∃ w : R2 → M, EqOn w u (closedStrip \ Z) ∧
      ContMDiffOn Ib I ∞ w closedStrip ∧
      (∀ q ∈ openStrip, LocalContinuationEquation D w q) ∧
      (∀ s, w (s,0) ∈ lower s) ∧ (∀ s, w (s,1) ∈ upper s) ∧
      MapsTo w closedStrip K := by
  let Q : R2 → (R2 → M) → Prop := fun p w ↦
    (p ∈ openStrip → LocalContinuationEquation D w p) ∧
    (p.2 = 0 → w p ∈ lower p.1) ∧ (p.2 = 1 → w p ∈ upper p.1) ∧ w p ∈ K
  obtain ⟨w,fill,hoff,hw,hlocal⟩ := exists_fill_finite_punctures hZ hu Q hLocal
  have hOwn (p : Z) : Q p.1 (fill p) ∧ w =ᶠ[𝓝[closedStrip] p.1] fill p := by
    obtain ⟨_,_,_,_,_,hQ,hevt⟩ := hlocal p
    exact And.intro hQ hevt
  have hVal (p : Z) (hp : p.1 ∈ closedStrip) : w p.1 = fill p p.1 :=
    (hOwn p).2.eq_of_nhdsWithin hp
  have hLower (s : ℝ) : (s,0) ∈ closedStrip := by simp [closedStrip]
  have hUpper (s : ℝ) : (s,1) ∈ closedStrip := by simp [closedStrip]
  refine ⟨w,hoff,hw,?_,?_,?_,?_⟩
  · intro q hq
    have hc := continuation_openStrip_mem_closed_nhds hq
    by_cases h : q ∈ Z
    · let p : Z := ⟨q,h⟩
      have hh := (hOwn p).2
      rw [nhdsWithin_eq_nhds.2 hc] at hh
      exact localContinuationEquation_congr_nhds hh ((hOwn p).1.1 hq)
    · apply localContinuationEquation_congr_nhds ?_ (hEq q ⟨hq,h⟩)
      filter_upwards [hc,hZ.isClosed.isOpen_compl.mem_nhds h] with z hz hz'
      exact hoff ⟨hz,hz'⟩
  · intro s
    by_cases h : (s,0) ∈ Z
    · let p : Z := ⟨(s,0),h⟩
      rw [hVal p (hLower s)]
      exact (hOwn p).1.2.1 rfl
    · rw [hoff ⟨hLower s,h⟩]
      exact hlo s h
  · intro s
    by_cases h : (s,1) ∈ Z
    · let p : Z := ⟨(s,1),h⟩
      rw [hVal p (hUpper s)]
      exact (hOwn p).1.2.2.1 rfl
    · rw [hoff ⟨hUpper s,h⟩]
      exact hup s h
  · intro q hq
    by_cases h : q ∈ Z
    · let p : Z := ⟨q,h⟩
      show w p.1 ∈ K
      rw [hVal p hq]
      exact (hOwn p).1.2.2.2
    · rw [hoff ⟨hq,h⟩]
      exact hConf ⟨hq,h⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuationEquation_congr_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuationEquation_congr_nhds

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.continuation_openStrip_mem_closed_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.continuation_openStrip_mem_closed_nhds

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_remove_finite_native_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_remove_finite_native_punctures
