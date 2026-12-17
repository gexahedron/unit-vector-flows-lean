module

public import JainFirst.Floer.StripBreakCutControl
public import JainFirst.Floer.StripEndTopology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real cutting windows give the compact strip comparison

The two translated bodies need only be compared on their actual growing
finite windows. The two exterior necks and the one interior neck have
vanishing width around the respective true Hamiltonian chord paths.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish lengthShift_stripParameter)
open V4 (stripParameter_val_mem_Ioo stripParameter_finiteStripParameter finiteStripParameter)

local notation "CI" => ChordInterval
local notation "sliceAt" u:max s:max => ContinuousMap.curry (Strip.map u) (stripParameter s)

private theorem stripParameter_strictMono : StrictMono stripParameter := by
  have h : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot, stripParameterHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripParameterHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

private theorem param_lt_one (s : ℝ) : stripParameter s < (1 : CI) :=
  (stripParameter_val_mem_Ioo s).2

private theorem param_pos (s : ℝ) : (0 : CI) < stripParameter s :=
  (stripParameter_val_mem_Ioo s).1

private theorem param_cases (s : CI) : s = 0 ∨ s = 1 ∨ ∃ a : ℝ, s = stripParameter a := by
  by_cases h₀ : s = 0
  · exact Or.inl h₀
  by_cases h₁ : s = 1
  · exact Or.inr (Or.inl h₁)
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact Or.inr (Or.inr ⟨_, (stripParameter_finiteStripParameter s hs).symm⟩)

variable {E H M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord D L₀ L₁} {p : Filter X}

/-- Actual translated body convergence, ordered windows of radii tending to
infinity, and uniform confinement of each of the three complementary regions
give the genuine compactified cut comparison. No compactified comparison
near the old or new ends is assumed separately. -/
theorem Strip.eventually_twoLevelCutControl_of_physical_windows
    (w : X → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (a b R : X → ℝ) (hR : Tendsto R p atTop)
    (horder : ∀ᶠ n in p, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((sliceAt (w n) (s + a n)) t) ((sliceAt u s) t) < ε)
    (hBodyR : ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((sliceAt (w n) (s + b n)) t) ((sliceAt v s) t) < ε)
    (hExtL : ∀ ε > 0, ∀ᶠ n in p, ∀ s ≤ a n - R n, ∀ t : CI,
      dist ((sliceAt (w n) s) t) (output.val t) < ε)
    (hExtR : ∀ ε > 0, ∀ᶠ n in p, ∀ s ≥ b n + R n, ∀ t : CI,
      dist ((sliceAt (w n) s) t) (input.val t) < ε)
    (hNeck : ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ Icc (a n + R n) (b n - R n), ∀ t : CI,
      dist ((sliceAt (w n) s) t) (middle.val t) < ε) :
    ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε) := by
  intro ε hε
  have hε₂ := half_pos hε
  have leftTail (z : ℝ) (hz : 0 < z) {x y : HamiltonianChord D L₀ L₁} (q : Strip D x y) :
      ∀ᶠ n in p, ∀ s ≤ -R n, ∀ t : CI, dist ((sliceAt q s) t) (y.val t) < z := by
    have hQ : q.map.curry chordStart = y.val := ContinuousMap.ext q.atOutput
    have hT : Tendsto (fun s : ℝ ↦ sliceAt q s) atBot (𝓝 y.val) := by
      rw [← hQ]
      exact q.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
    obtain ⟨c, hc⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hT z hz)
    filter_upwards [hR.eventually (eventually_ge_atTop (-c))] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist
      (f := (sliceAt q s)) (g := y.val) t).trans_lt (hc s (hs.trans (by linarith)))
  have rightTail (z : ℝ) (hz : 0 < z) {x y : HamiltonianChord D L₀ L₁} (q : Strip D x y) :
      ∀ᶠ n in p, ∀ s ≥ R n, ∀ t : CI, dist ((sliceAt q s) t) (x.val t) < z := by
    have hQ : q.map.curry chordFinish = x.val := ContinuousMap.ext q.atInput
    have hT : Tendsto (fun s : ℝ ↦ sliceAt q s) atTop (𝓝 x.val) := by
      rw [← hQ]
      exact q.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
    obtain ⟨c, hc⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hT z hz)
    filter_upwards [hR.eventually (eventually_ge_atTop c)] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist
      (f := (sliceAt q s)) (g := x.val) t).trans_lt (hc s (hn.trans hs))
  filter_upwards [horder, hBodyL ε hε, hBodyR ε hε, hExtL _ hε₂, hExtR _ hε₂,
    hNeck _ hε₂, leftTail _ hε₂ u, rightTail _ hε₂ u,
    leftTail _ hε₂ v, rightTail _ hε₂ v] with n ho hbl hbr hel her hn hul hur hvl hvr
  have hlo : JainFirst.Native.BlockG2.lengthShift (a n) (stripParameter (R n)) =
      stripParameter (a n + R n) := by rw [lengthShift_stripParameter, add_comm]
  have hro : JainFirst.Native.BlockG2.lengthShift (b n) (stripParameter (-R n)) =
      stripParameter (b n - R n) := by rw [lengthShift_stripParameter, sub_eq_add_neg, add_comm]
  refine ⟨{
    leftShift := a n, rightShift := b n, leftCut := stripParameter (R n),
    rightCut := stripParameter (-R n), seam := stripParameter (a n + R n),
    leftCut_lt_one := param_lt_one _, rightCut_pos := param_pos _,
    left_le_seam := hlo.le, seam_le_right := by
      rw [hro]
      exact stripParameter_strictMono.monotone ho,
    leftComparison := ?_, rightComparison := ?_, neckComparison := ?_,
    leftTail := ?_, rightTail := ?_ }⟩
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · change dist ((w n).map (lengthShift (a n) chordStart, t))
        (u.map (chordStart, t)) < ε
      rw [lengthShift_start, (w n).atOutput, u.atOutput, dist_self]
      exact hε
    · exact ((param_lt_one _).not_ge hs).elim
    rw [lengthShift_stripParameter]
    have hx := stripParameter_strictMono.le_iff_le.mp hs
    by_cases h : -R n ≤ x
    · exact hbl x ⟨h, hx⟩ t
    have h₁ := hel (x + a n) (by linarith) t
    have h₂ := hul x (le_of_not_ge h) t
    refine (dist_triangle _ (output.val t) _).trans_lt ?_
    rw [dist_comm (output.val t)]
    change dist ((sliceAt (w n) (x + a n)) t) (output.val t) +
      dist ((sliceAt u x) t) (output.val t) < ε
    linarith only [h₁, h₂]
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · exact ((param_pos _).not_ge hs).elim
    · change dist ((w n).map (lengthShift (b n) chordFinish, t))
        (v.map (chordFinish, t)) < ε
      rw [lengthShift_finish, (w n).atInput, v.atInput, dist_self]
      exact hε
    rw [lengthShift_stripParameter]
    have hx := stripParameter_strictMono.le_iff_le.mp hs
    by_cases h : x ≤ R n
    · exact hbr x ⟨hx, h⟩ t
    have h₁ := her (x + b n) (by linarith) t
    have h₂ := hvr x (le_of_not_ge h) t
    refine (dist_triangle _ (input.val t) _).trans_lt ?_
    rw [dist_comm (input.val t)]
    change dist ((sliceAt (w n) (x + b n)) t) (input.val t) +
      dist ((sliceAt v x) t) (input.val t) < ε
    linarith only [h₁, h₂]
  · intro s hs t
    rw [hlo, hro] at hs
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · exact ((param_pos _).not_ge hs.1).elim
    · exact ((param_lt_one _).not_ge hs.2).elim
    exact hn x ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
      stripParameter_strictMono.le_iff_le.mp hs.2⟩ t
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · exact ((param_pos _).not_ge hs).elim
    · change dist (u.map (chordFinish, t)) (middle.val t) < ε / 2
      rw [u.atInput, dist_self]
      exact hε₂
    exact hur x (stripParameter_strictMono.le_iff_le.mp hs) t
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · change dist (v.map (chordStart, t)) (middle.val t) < ε / 2
      rw [v.atOutput, dist_self]
      exact hε₂
    · exact ((param_lt_one _).not_ge hs).elim
    exact hvl x (stripParameter_strictMono.le_iff_le.mp hs) t

end JainFirst.Floer
