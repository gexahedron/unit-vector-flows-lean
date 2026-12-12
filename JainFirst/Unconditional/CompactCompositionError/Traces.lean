module

public import JainFirst.Unconditional.CompactCompositionError.Splice
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-! Both full outer Hamiltonian paths and both Lagrangian conditions are retained at every sufficiently large neck. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))

open JainFirst.Native.BlockG2

theorem splice_paths {T : ℝ} (h : Good C a b T) (t : ChordInterval) :
    splice C a b T (chordStart,t) = a (chordStart,t) ∧
    splice C a b T (chordFinish,t) = b (chordFinish,t) := by
  rw [splice,dite_eq_left h.continuous]
  change raw C a b T (chordStart,t) = _ ∧ raw C a b T (chordFinish,t) = _
  unfold raw
  rw [compactifyStrip_start,compactifyStrip_finish,compactStripShift_apply,
    compactStripShift_apply,lengthShift_start,lengthShift_finish]
  exact ⟨rfl,rfl⟩

theorem splice_traces {T : ℝ} (h : Good C a b T)
    (ha : ∀ s, a (s,chordStart) ∈ L₀)
    (ha' : ∀ s, a (s,chordFinish) ∈ L₁)
    (hb : ∀ s, b (s,chordStart) ∈ L₀)
    (hb' : ∀ s, b (s,chordFinish) ∈ L₁) (c : ChordInterval) :
    splice C a b T (c,chordStart) ∈ L₀ ∧ splice C a b T (c,chordFinish) ∈ L₁ := by
  rcases chordInterval_cases c with rfl | rfl | ⟨s,rfl⟩
  · rw [(splice_paths C a b h _).1,(splice_paths C a b h _).1]
    exact ⟨ha _,ha' _⟩
  · rw [(splice_paths C a b h _).2,(splice_paths C a b h _).2]
    exact ⟨hb _,hb' _⟩
  rw [← stripMap_lower, ← stripMap_upper,h.read (s,0) (by change (0:ℝ) ∈ Width; simp),
      h.read (s,1) (by change (1:ℝ) ∈ Width; simp)]
  by_cases hl : s ≤ -1
  · rw [formula_left C a b (z := (s,0)) hl,formula_left C a b (z := (s,1)) hl]
    simp only [Prod.mk_add_mk,add_zero,stripMap_lower,stripMap_upper]
    exact ⟨ha _,ha' _⟩
  by_cases hr : 1 ≤ s
  · rw [formula_right C a b (z := (s,0)) hr,formula_right C a b (z := (s,1)) hr]
    simp only [Prod.mk_sub_mk,sub_zero,stripMap_lower,stripMap_upper]
    exact ⟨hb _,hb' _⟩
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩
  have hn (t : ℝ) (ht : t ∈ Width) : ∀ s' ∈ Icc (-1 : ℝ) 1,
      C.straight a ((s', t) + (T, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight b ((s', t) - (T, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight a)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight b) T (s', t) ∈
          C.chart.toOpenPartialHomeomorph.target :=
    fun s' hs' ↦ h.chart (s',t) ⟨⟨by linarith [hs'.1],by linarith [hs'.2]⟩,ht⟩
  constructor
  · unfold formula
    simp only [C.flow_zero]
    refine chartPreglue_neck_mem _ _ _ _ _ L₀ C.lowerPlane C.lower_image (hn 0 (by simp))
      (fun r _ ↦ ?_) (fun r _ ↦ ?_) s hs
    · rw [show ((r,(0:ℝ))+(T,0) : Point) = (r+T,0) from Prod.ext rfl (add_zero 0),
        C.straight_lower,stripMap_lower]
      exact ha _
    · rw [show ((r,(0:ℝ))-(T,0) : Point) = (r-T,0) from Prod.ext rfl (sub_zero 0),
        C.straight_lower,stripMap_lower]
      exact hb _
  · unfold formula
    refine chartPreglue_neck_mem _ _ _ _ _ (C.flow 1 ⁻¹' L₁) C.upperPlane C.upper_image
      (hn 1 (by simp)) (fun r _ ↦ ?_) (fun r _ ↦ ?_) s hs
    · rw [show ((r,(1:ℝ))+(T,0) : Point) = (r+T,1) from Prod.ext rfl (add_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (ha' _)
    · rw [show ((r,(1:ℝ))-(T,0) : Point) = (r-T,1) from Prod.ext rfl (sub_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (hb' _)

end JainFirst.Unconditional.CompactCompositionError
