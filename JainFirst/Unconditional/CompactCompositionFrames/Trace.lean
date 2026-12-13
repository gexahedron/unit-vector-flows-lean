module

public import JainFirst.Unconditional.CompactCompositionFrames.Straighten
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain

/-! The two boundary traces stay in compact subsets of their original branes. The translated pieces keep their whole compactified traces. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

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

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2
variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))
theorem trace_compacts
    (ha : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap a) closedStrip)
    (hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap b) closedStrip)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t)
    (hal : ∀ s, a (s,chordStart) ∈ L₀) (hau : ∀ s, a (s,chordFinish) ∈ L₁)
    (hbl : ∀ s, b (s,chordStart) ∈ L₀) (hbu : ∀ s, b (s,chordFinish) ∈ L₁) :
    ∃ K₀ K₁ : Set M, IsCompact K₀ ∧ K₀ ⊆ L₀ ∧ IsCompact K₁ ∧ K₁ ⊆ L₁ ∧
      ∀ᶠ T in atTop, ∀ c, splice C a b T (c,chordStart) ∈ K₀ ∧
        splice C a b T (c,chordFinish) ∈ K₁ := by
  obtain ⟨ε,hε,hball⟩ := exists_closedBall_subset_target C
  refine ⟨boundaryCompact₀ C a b ε, boundaryCompact₁ C a b ε,
    isCompact_boundaryCompact₀ C _ _ hball, boundaryCompact₀_subset C hal hbl hball,
    isCompact_boundaryCompact₁ C _ _ hball, boundaryCompact₁_subset C hau hbu hball, ?_⟩
  let ψ := C.chart.toOpenPartialHomeomorph
  have hn : ψ.source ∩ ψ ⁻¹' closedBall (0 : V) (2 * ε) ∈ 𝓝 (γ chordStart) := by
    refine inter_mem (ψ.open_source.mem_nhds C.center_mem)
      ((ψ.continuousAt C.center_mem).preimage_mem_nhds ?_)
    rw [show ψ (γ chordStart) = 0 from C.center_zero]
    exact closedBall_mem_nhds _ (by positivity)
  obtain ⟨η,hη,hη'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have hc := straightened_cut C a b ha hb he hf
  have ea (t) : C.straightC a (chordFinish,t) = γ chordStart := by
    change C.back (t : ℝ) (a (chordFinish,t)) = _
    rw [he,C.back_chord]
  have eb (t) : C.straightC b (chordStart,t) = γ chordStart := by
    change C.back (t : ℝ) (b (chordStart,t)) = _
    rw [hf,C.back_chord]
  filter_upwards [eventually_good C a b ha hb he hf, held_neck_close hc ea eb η hη]
    with T ht hclose
  intro c
  rcases chordInterval_cases c with rfl | rfl | ⟨s,rfl⟩
  · rw [(splice_paths C a b ht _).1,(splice_paths C a b ht _).1]
    exact ⟨Or.inl (Or.inl ⟨_,rfl⟩),Or.inl (Or.inl ⟨_,rfl⟩)⟩
  · rw [(splice_paths C a b ht _).2,(splice_paths C a b ht _).2]
    exact ⟨Or.inl (Or.inr ⟨_,rfl⟩),Or.inl (Or.inr ⟨_,rfl⟩)⟩
  by_cases hl : s ≤ -1
  · rw [← stripMap_lower,← stripMap_upper,ht.read (s,0) (by change (0:ℝ) ∈ Width; simp),
      ht.read (s,1) (by change (1:ℝ) ∈ Width; simp),formula_left C a b (z := (s,0)) hl,
      formula_left C a b (z := (s,1)) hl]
    simp only [Prod.mk_add_mk,add_zero,stripMap_lower,stripMap_upper]
    exact ⟨Or.inl (Or.inl ⟨_,rfl⟩),Or.inl (Or.inl ⟨_,rfl⟩)⟩
  by_cases hr : 1 ≤ s
  · rw [← stripMap_lower,← stripMap_upper,ht.read (s,0) (by change (0:ℝ) ∈ Width; simp),
      ht.read (s,1) (by change (1:ℝ) ∈ Width; simp),formula_right C a b (z := (s,0)) hr,
      formula_right C a b (z := (s,1)) hr]
    simp only [Prod.mk_sub_mk,sub_zero,stripMap_lower,stripMap_upper]
    exact ⟨Or.inl (Or.inr ⟨_,rfl⟩),Or.inl (Or.inr ⟨_,rfl⟩)⟩
  have hs : |s| ≤ 1 := abs_le.mpr ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩
  have h0 := hclose (s,0) (by change (0:ℝ) ∈ Width; simp) hs
  have h1 := hclose (s,1) (by change (1:ℝ) ∈ Width; simp) hs
  rw [stripMap_lower] at h0
  rw [stripMap_upper] at h1
  change dist (C.back 0 (splice C a b T (stripParameter s,chordStart))) _ ≤ η at h0
  rw [C.back_zero] at h0
  change dist (C.back 1 (splice C a b T (stripParameter s,chordFinish))) _ ≤ η at h1
  obtain ⟨hm₀,hb₀⟩ := hη' (mem_closedBall.mpr h0)
  obtain ⟨hm₁,hb₁⟩ := hη' (mem_closedBall.mpr h1)
  obtain ⟨hx,hy⟩ := splice_traces C a b ht hal hau hbl hbu (stripParameter s)
  refine ⟨Or.inr ⟨_,⟨(C.lower_image hm₀).mpr hx,hb₀⟩,ψ.left_inv hm₀⟩,
    Or.inr ⟨_,⟨_,⟨(C.upper_image hm₁).mpr (C.back_mem_upper hy),hb₁⟩,ψ.left_inv hm₁⟩,
      C.flow_back _ _⟩⟩

end JainFirst.Unconditional.CompactCompositionFrames
