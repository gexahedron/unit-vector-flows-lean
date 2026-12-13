module

public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
public import JainFirst.Unconditional.MovingHomotopyLevels.Ordered
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization

/-!
# Independent own-profile anchor to the actual complete endpoint path

PRIVATE SOURCE ONLY. Compiler and the literal standard-three axiom guard are UNRUN.
Public source pin: 6f647a75.

This retains the SameProfileAnchor section from
OriginalMovingAdjacentExteriorConnector, source SHA256
2f754e93f6e8b44ff4606cdfa9add85d7a33cc5af71f726e2e719974e80affd2.
Its four original public imports are retained in the same order.
The private uniform-near-set import and its namespace opening are omitted.

The original mathematical statement and guard are retained. This local
repair qualifies the intended Floer closed strip and eta-expands the
negative slice convergence by pointwise reflexivity after the exact
#409 primary diagnostics. The replacement source and guard are UNRUN.
The actual prelimit maps, original sigma and centres, finite punctures,
same Profile, supplied native map and full closed-strip off-puncture
readback remain inputs. No map, endpoint or subsequence is selected.

This is not a negative near-set theorem, matching theorem, completed-profile
producer, no-loss statement or application of a caller.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingOwnProfileTailAnchor

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

section SameProfileAnchor

variable {EM H M : Type}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M}
  {input output : ℕ → C(ChordInterval,M)}

/-- A completed row representing the SAME returned dependent Profile
supplies anchors at arbitrarily large fixed signed offsets. No derivative,
energy, new extraction or prelimit fixed-datum coercion is used. -/
theorem same_dependent_profile_has_own_full_path_tail_anchor
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    {K : Set M} {δ B : ℝ} {σ : ℕ → ℕ} {c : ℕ → ℝ}
    {D' : ContinuationData form} {L : ℝ → Set M}
    {Z : Finset (ℝ × ℝ)} {v : (ℝ × ℝ) → M}
    (hProfile : Profile u K δ B σ c D' L Z v)
    {lower' upper' : ChordInterval → Set M} {inPath outPath : C(ChordInterval,M)}
    (V : ContinuationStrip D' lower' upper' inPath outPath)
    (hRead : ∀ z ∈ JainFirst.Floer.closedStrip \ (Z : Set (ℝ × ℝ)), stripMap V.map z = v z)
    (positive : Bool) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r : ℝ, R ≤ r ∧ ∀ᶠ n in atTop,
      dist (slice (u (σ n)) (c n+(if positive then r else -r)))
        (if positive then inPath else outPath) < ε := by
  obtain ⟨RZ,hRZ⟩ := exists_abs_fst_lt Z
  have ht : Tendsto (fun r : ℝ ↦ slice V (if positive then r else -r)) atTop
      (𝓝 (if positive then inPath else outPath)) := by
    cases positive
    · have hneg : Tendsto (fun r : ℝ ↦ slice V (-r)) atTop (𝓝 outPath) :=
        ((tendsto_slice_atBot V).comp tendsto_neg_atTop_atBot).congr (fun r ↦ rfl)
      simpa only [Bool.false_eq_true,ite_false] using hneg
    · simpa only [ite_true] using tendsto_slice_atTop V
  obtain ⟨Rend,hRend⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 ht (ε/2) (half_pos hε))
  let r : ℝ := max R (max RZ Rend)
  have hrR : R ≤ r := le_max_left _ _
  have hrZ : RZ ≤ r := (le_max_left RZ Rend).trans (le_max_right R (max RZ Rend))
  have hrEnd : Rend ≤ r := (le_max_right RZ Rend).trans (le_max_right R (max RZ Rend))
  have hrPos : 0 ≤ r := hR.le.trans hrR
  let s : ℝ := if positive then r else -r
  have hsAbs : |s| = r := by
    cases positive <;> simp [s,abs_of_nonneg hrPos]
  have hseg : {s} ×ˢ Icc (0 : ℝ) 1 ⊆ JainFirst.Floer.closedStrip \ (Z : Set (ℝ × ℝ)) :=
    segment_subset_of_abs hRZ (by rw [hsAbs]; exact hrZ)
  have hval := hProfile.2.2.1
  have hunif : TendstoUniformlyOn (maps u σ c) v atTop
      ({s} ×ˢ Icc (0 : ℝ) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1 (hval.mono hseg)
  have hslice : Tendsto (fun n ↦ slice (u (σ n)) (c n+s)) atTop (𝓝 (slice V s)) :=
    tendsto_of_tendstoUniformlyOn_segment hunif
      (fun n t ↦ by
        rw [slice_apply_eq_stripMap]
        change stripMap (u (σ n)).map (c n+s,(t : ℝ)) =
          stripMap (compactStripShift (c n) (u (σ n)).map) (s,(t : ℝ))
        rw [stripMap_compactStripShift,add_comm])
      (fun t ↦ by
        rw [slice_apply_eq_stripMap]
        exact hRead _ (hseg ⟨rfl,t.2⟩))
  refine ⟨r,hrR,?_⟩
  have he := hRend r hrEnd
  filter_upwards [Metric.tendsto_nhds.1 hslice (ε/2) (half_pos hε)] with n hn
  change dist (slice (u (σ n)) (c n+s))
    (if positive then inPath else outPath) < ε
  calc
    _ ≤ dist (slice (u (σ n)) (c n+s)) (slice V s) +
        dist (slice V s) (if positive then inPath else outPath) :=
      dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add hn he
    _ = ε := by ring

end SameProfileAnchor

end JainFirst.Private.OriginalMovingOwnProfileTailAnchor

/-- info: 'JainFirst.Private.OriginalMovingOwnProfileTailAnchor.same_dependent_profile_has_own_full_path_tail_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingOwnProfileTailAnchor.same_dependent_profile_has_own_full_path_tail_anchor
