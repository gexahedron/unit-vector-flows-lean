module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardCompact
public import JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.StripLevelsMatching

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Exact signed native class of an actual two-level forward family,
using quantitative geometry of the original same-weight splice and
the existing noncompact finite-clock comparison. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance forwardSewnClassFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

local instance forwardSewnClassFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The actual outer displaced readouts and the genuine corrected
Darboux band give the class sum, not a homotopy/class hypothesis. The
middle neck is split between the two genuine translated profile tails
and the central chart band. All three are in the same fixed compact
target image K. No no-neck local-mass theorem is needed in this
forward comparison: that theorem concerns the reverse extraction. -/
theorem cylindrical_forward_eventually_polygonClass_eq_sum
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {K : Set M} (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (u : Strip A middle output) (v : Strip A input middle) (w : ℕ → Strip A input output)
    (huK : range u.map ⊆ K) (hvK : range v.map ⊆ K) (hwK : ∀ n, range (w n).map ⊆ K)
    (ℓ : ℕ → ℝ) (hℓ₀ : ∀ n, 2 ≤ ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∀ z ∈ closedStrip, z.1 ≤ -1 →
        dist (stripMap (w n).map z) (stripMap u.map (z+(ℓ n,0))) < ε) ∧
      (∀ z ∈ closedStrip, 1 ≤ z.1 →
        dist (stripMap (w n).map z) (stripMap v.map (z-(ℓ n,0))) < ε))
    (hCentral : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ closedStrip, |z.1| ≤ 1 →
      dist (stripMap (w n).map z) (middle.val (chordParameter z.2)) < ε) :
    ∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  let R (n : ℕ) := ℓ n/2
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; linarith [hℓ₀ n]
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun A ↦ ?_
    filter_upwards [hℓ.eventually (eventually_ge_atTop (2*A))] with i hi
    dsimp [R]
    linarith
  let chords : Fin 3 → HamiltonianChord A L₀ L₁ := ![output,middle,input]
  let g : ∀ i : Fin 2, Strip A (chords i.succ) (chords i.castSucc) :=
    Fin.cases (by exact u) (Fin.cases (by exact v) (fun i ↦ i.elim0))
  let c : Fin 2 → ℕ → ℝ := ![(fun n ↦ -ℓ n),ℓ]
  have ht (t : ChordInterval) : chordParameter (t : ℝ) = t :=
    projIcc_of_mem zero_le_one t.property
  have ha (s : ℝ) (t : ChordInterval) :
      ∀ m : C(Square,M), stripMap m (s,(t : ℝ)) = m (stripParameter s,t) := by
    intro m
    change m (stripParameter s,chordParameter (t : ℝ)) = _
    rw [ht t]
  have hLower (ε : ℝ) (hε : 0 < ε) {i o : HamiltonianChord A L₀ L₁} (g : Strip A i o) :
      ∀ᶠ n in atTop, ∀ s ≤ -R n, ∀ t : ChordInterval, dist (g.map (stripParameter s,t)) (o.val t) < ε := by
    obtain ⟨b,hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 g.tendsto_slice_atOutput ε hε)
    filter_upwards [hRtop.eventually (eventually_ge_atTop (-b))] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := g.slice s) (g := o.val) t).trans_lt
      (hb s (by linarith))
  have hUpper (ε : ℝ) (hε : 0 < ε) {i o : HamiltonianChord A L₀ L₁} (g : Strip A i o) :
      ∀ᶠ n in atTop, ∀ s ≥ R n, ∀ t : ChordInterval, dist (g.map (stripParameter s,t)) (i.val t) < ε := by
    obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 g.tendsto_slice_atInput ε hε)
    filter_upwards [hRtop.eventually (eventually_ge_atTop b)] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := g.slice s) (g := i.val) t).trans_lt (hb s (hn.trans hs))
  have hGap (i : Fin 1) (n : ℕ) : c i.castSucc n + R n ≤ c i.succ n - R n := by
    fin_cases i
    change -ℓ n + R n ≤ ℓ n - R n
    dsimp [R]
    linarith [hℓ₀ n]
  have hgK (i : Fin 2) : range (g i).map ⊆ K := by
    fin_cases i <;> first | exact huK | exact hvK
  have hBody (i : Fin 2) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
        dist ((w n).map (stripParameter (s+c i n),t)) ((g i).map (stripParameter s,t)) < ε := by
    filter_upwards [hOuter ε hε] with n hn s hs t
    fin_cases i
    · change dist ((w n).map (stripParameter (s+-ℓ n),t)) (u.map (stripParameter s,t)) < ε
      have h := hn.1 (s+-ℓ n,(t : ℝ)) t.property (by
        change s+-ℓ n ≤ -1
        dsimp [R] at hs
        linarith [hs.2,hℓ₀ n])
      change dist (stripMap (w n).map (s+-ℓ n,(t : ℝ)))
        (stripMap u.map (s+-ℓ n+ℓ n,(t : ℝ)+0)) < ε at h
      simpa only [add_zero,neg_add_cancel_right,ha] using h
    · change dist ((w n).map (stripParameter (s+ℓ n),t)) (v.map (stripParameter s,t)) < ε
      have h := hn.2 (s+ℓ n,(t : ℝ)) t.property (by
        change 1 ≤ s+ℓ n
        dsimp [R] at hs
        linarith [hs.1,hℓ₀ n])
      change dist (stripMap (w n).map (s+ℓ n,(t : ℝ)))
        (stripMap v.map (s+ℓ n-ℓ n,(t : ℝ)-0)) < ε at h
      simpa only [sub_zero,add_sub_cancel_right,ha] using h
  have hLeft (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ s ≤ stripParameter (c 0 n - R n), ∀ t : ChordInterval, dist ((w n).map (s,t)) (output.val t) < ε := by
    filter_upwards [hOuter (ε/2) (half_pos hε),hLower (ε/2) (half_pos hε) u] with n hn htail s hs t
    rcases param_cases s with rfl | rfl | ⟨s,rfl⟩
    · change dist ((w n).map (chordStart,t)) (output.val t) < ε
      rw [(w n).atOutput,dist_self]; exact hε
    · exact ((V4.stripParameter_val_mem_Ioo (c 0 n-R n)).2.not_ge hs).elim
    have hh : s ≤ -ℓ n-R n := stripParameter_strictMono.le_iff_le.mp hs
    have h := hn.1 (s,(t : ℝ)) t.property (by
      change s ≤ -1
      linarith [hℓ₀ n,hR n])
    change dist (stripMap (w n).map (s,(t : ℝ))) (stripMap u.map (s+ℓ n,(t : ℝ)+0)) < ε/2 at h
    rw [add_zero,ha,ha] at h
    have hj := htail (s+ℓ n) (by linarith) t
    linarith only [dist_triangle ((w n).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ n),t)) (output.val t),h,hj]
  have hRight (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ s ≥ stripParameter (c (Fin.last 1) n+R n), ∀ t : ChordInterval, dist ((w n).map (s,t)) (input.val t) < ε := by
    filter_upwards [hOuter (ε/2) (half_pos hε),hUpper (ε/2) (half_pos hε) v] with n hn htail s hs t
    rcases param_cases s with rfl | rfl | ⟨s,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c (Fin.last 1) n+R n)).1.not_ge hs).elim
    · change dist ((w n).map (chordFinish,t)) (input.val t) < ε
      rw [(w n).atInput,dist_self]; exact hε
    have hh : ℓ n+R n ≤ s := stripParameter_strictMono.le_iff_le.mp hs
    have h := hn.2 (s,(t : ℝ)) t.property (by
      change 1 ≤ s
      linarith [hℓ₀ n,hR n])
    change dist (stripMap (w n).map (s,(t : ℝ))) (stripMap v.map (s-ℓ n,(t : ℝ)-0)) < ε/2 at h
    rw [sub_zero,ha,ha] at h
    have hj := htail (s-ℓ n) (by linarith) t
    linarith only [dist_triangle ((w n).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ n),t)) (input.val t),h,hj]
  have hInner (i : Fin 1) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (c i.castSucc n+R n)) (stripParameter (c i.succ n-R n)),
        ∀ t : ChordInterval, dist ((w n).map (s,t)) ((chords i.castSucc.succ).val t) < ε := by
    fin_cases i
    filter_upwards [hOuter (ε/2) (half_pos hε),hUpper (ε/2) (half_pos hε) u,
      hLower (ε/2) (half_pos hε) v,hCentral ε hε] with n hn huT hvT hc s hs t
    rcases param_cases s with rfl | rfl | ⟨s,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c (0 : Fin 1).castSucc n+R n)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (c (0 : Fin 1).succ n-R n)).2.not_ge hs.2).elim
    have hl : -ℓ n+R n ≤ s := stripParameter_strictMono.le_iff_le.mp hs.1
    have hr : s ≤ ℓ n-R n := stripParameter_strictMono.le_iff_le.mp hs.2
    change dist ((w n).map (stripParameter s,t)) (middle.val t) < ε
    by_cases hL : s ≤ -1
    · have h := hn.1 (s,(t : ℝ)) t.property hL
      change dist (stripMap (w n).map (s,(t : ℝ))) (stripMap u.map (s+ℓ n,(t : ℝ)+0)) < ε/2 at h
      rw [add_zero,ha,ha] at h
      have hj := huT (s+ℓ n) (by linarith) t
      linarith only [dist_triangle ((w n).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ n),t)) (middle.val t),h,hj]
    by_cases hR : 1 ≤ s
    · have h := hn.2 (s,(t : ℝ)) t.property hR
      change dist (stripMap (w n).map (s,(t : ℝ))) (stripMap v.map (s-ℓ n,(t : ℝ)-0)) < ε/2 at h
      rw [sub_zero,ha,ha] at h
      have hj := hvT (s-ℓ n) (by linarith) t
      linarith only [dist_triangle ((w n).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ n),t)) (middle.val t),h,hj]
    · have h := hc (s,(t : ℝ)) t.property (abs_le.mpr ⟨le_of_not_ge hL,le_of_not_ge hR⟩)
      simpa only [ha,ht t] using h
  have h := Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks_on_compact
    retracts hK hClosed₀ hClosed₁ w hwK chords rfl rfl g hgK c R hR hRtop hGap hBody hLeft hRight hInner
  exact h.mono fun n hn ↦ by
    rw [Fin.sum_univ_two] at hn
    exact hn

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_eventually_polygonClass_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_eventually_polygonClass_eq_sum
