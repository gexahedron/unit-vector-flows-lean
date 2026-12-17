module

public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripCore

/-!
# Simultaneous growing cuts and bubble-free fixed-pair class readback

The tolerance tends to zero, the radius tends to infinity, and the
same one strict refinement is used for every original central or
escaping level and every adjacent neck. This is the class consumer for
the concentration-free matched continuation branch. It never extends
body convergence across a bubble puncture.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option Elab.async false

local notation "CI" => ChordInterval
local notation "Q" => (CI × CI)

section Diagonal

variable {X : Type*} [PseudoMetricSpace X] {N : ℕ}

/-- Comparisons at one common fixed cut on the original strip. Body
closeness is measured with the actual matched level at each centre,
neck closeness with the actual full chord between levels. -/
structure OriginalLongitudinalCutReading
    (p : ℕ → ℝ → X) (v : Fin (N + 1) → ℝ → X)
    (c : Fin (N + 1) → ℕ → ℝ) (out inp : X) (middle : Fin N → X)
    (n : ℕ) (R ε : ℝ) : Prop where
  gap : ∀ j : Fin N, c j.castSucc n + R ≤ c j.succ n - R
  body : ∀ i s, s ∈ Icc (-R) R → dist (p n (s + c i n)) (v i s) < ε
  left : ∀ s ≤ c 0 n - R, dist (p n s) out < ε
  right : ∀ s ≥ c (Fin.last N) n + R, dist (p n s) inp < ε
  between : ∀ (i : Fin N) s, s ∈ Icc (c i.castSucc n + R) (c i.succ n - R) →
    dist (p n s) (middle i) < ε

namespace OriginalLongitudinalCutReading

/-- Increasing only the tolerance changes no map, chord, cut or centre. -/
theorem mono_tol {p : ℕ → ℝ → X} {v : Fin (N + 1) → ℝ → X}
    {c : Fin (N + 1) → ℕ → ℝ} {out inp : X} {middle : Fin N → X}
    {n : ℕ} {R ε η : ℝ}
    (h : OriginalLongitudinalCutReading p v c out inp middle n R ε)
    (hε : ε ≤ η) : OriginalLongitudinalCutReading p v c out inp middle n R η :=
  ⟨h.gap, fun i s hs ↦ (h.body i s hs).trans_le hε, fun s hs ↦ (h.left s hs).trans_le hε,
    fun s hs ↦ (h.right s hs).trans_le hε, fun i s hs ↦ (h.between i s hs).trans_le hε⟩

end OriginalLongitudinalCutReading

/-- Select growing cuts on one original subsequence without choosing
another level or changing the physical clock of any component. -/
theorem exists_strict_growing_original_cuts
    {p : ℕ → ℝ → X} {v : Fin (N + 1) → ℝ → X}
    {c : Fin (N + 1) → ℕ → ℝ} {out inp : X} {middle : Fin N → X}
    (hfixed : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
      ∀ᶠ n in atTop, OriginalLongitudinalCutReading p v c out inp middle n R ε) :
    ∃ (τ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono τ ∧ (∀ n, 0 < R n) ∧
      Tendsto R atTop atTop ∧
      (∀ n (j : Fin N), c j.castSucc (τ n) + R n ≤ c j.succ (τ n) - R n) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, OriginalLongitudinalCutReading p v c out inp middle (τ n) (R n) ε := by
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη₀ : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hr hcomp using fun n ↦ hfixed (η n) (hη n)
  let R (n : ℕ) := max (r n) (n : ℝ)
  have hR (n : ℕ) : r n ≤ R n := le_max_left _ _
  have hRpos (n : ℕ) : 0 < R n := (hr n).trans_le (hR n)
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_max_right _ _) tendsto_natCast_atTop_atTop
  choose m hm using fun n ↦ eventually_atTop.1 (hcomp n (R n) (hR n))
  let τ : ℕ → ℕ := Nat.rec (m 0) (fun n last ↦ max (m (n + 1)) (last + 1))
  have hτ : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦
    (Nat.lt_succ_self (τ n)).trans_le (le_max_right (m (n + 1)) (τ n + 1))
  have hτm (n : ℕ) : m n ≤ τ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have h (n : ℕ) := hm n (τ n) (hτm n)
  refine ⟨τ, R, hτ, hRpos, hRtop, fun n ↦ (h n).gap, ?_⟩
  intro ε hε
  filter_upwards [hη₀.eventually (gt_mem_nhds hε)] with n hn
  exact (h n).mono_tol hn.le

end Diagonal

section FixedCompact

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm IM M} {D : ContinuationData form} {L₀ L₁ K : Set M}
  {input output : C(CI, M)}

/-- The physical path in the space of complete transverse maps, before
any choice of cut or homeomorphism of the source. -/
def originalCompactifiedSlice (f : C(Q, M)) (s : ℝ) : C(CI, M) := f.curry (stripParameter s)

/-- Original locally uniform real-strip convergence gives uniform
convergence of the entire transverse paths on each fixed thick window.
This uses the closed transverse interval, including both real labels. -/
theorem original_fixed_body_slice_closeness
    (w : ℕ → C(Q, M)) (v : C(Q, M)) (c : ℕ → ℝ)
    (h : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × ℝ) ↦ stripMap (w n) (z.1 + c n, z.2))
      (stripMap v) atTop closedStrip)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R,
      dist (originalCompactifiedSlice (w n) (s + c n)) (originalCompactifiedSlice v s) < ε := by
  let A := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).mp
    (h.mono (show A ⊆ closedStrip from fun _ hz ↦ hz.2))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (half_pos hε)] with n hn s hs
  have hd : dist (originalCompactifiedSlice (w n) (s + c n))
      (originalCompactifiedSlice v s) ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro t
    have hT : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have h' := hn (s, (t : ℝ)) (show (s, (t : ℝ)) ∈ A from ⟨hs, t.property⟩)
    change dist (v (stripParameter s, chordParameter (t : ℝ)))
      (w n (stripParameter (s + c n), chordParameter (t : ℝ))) < ε / 2 at h'
    change dist (w n (stripParameter (s + c n), t)) (v (stripParameter s, t)) ≤ ε / 2
    rw [hT, dist_comm] at h'
    exact h'.le
  exact hd.trans_lt (half_lt_self hε)

/-- For existing fixed-pair solutions, a common cut reading in the actual
slice metric yields the whole signed class sum. The only subsequence
selected here is the single diagonal of cut tests; its levels and chords
are those submitted by the original matching. -/
theorem fixedPair_polygonClass_on_strict_refinement_of_original_cut_readings
    (ret : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (w : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hwK : ∀ n, range (w n).map ⊆ K) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (hOut : chords 0 = output)
    (hIn : chords (Fin.last (N + 1)) = input)
    (D' : Fin (N + 1) → ContinuationData form)
    (u : ∀ i, ContinuationStrip (D' i) (fun _ ↦ L₀) (fun _ ↦ L₁) (chords i.succ) (chords i.castSucc))
    (huK : ∀ i, range (u i).map ⊆ K)
    (c : Fin (N + 1) → ℕ → ℝ)
    (hfixed : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      OriginalLongitudinalCutReading
        (fun n ↦ originalCompactifiedSlice (w n).map)
        (fun i ↦ originalCompactifiedSlice (u i).map)
        c output input (fun j ↦ chords j.castSucc.succ) n R ε) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, (w (τ n)).polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨τ, R, hτ, hR, hRtop, hGap, hSmall⟩ := exists_strict_growing_original_cuts hfixed
  have hBody (i : Fin (N + 1)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
        dist ((w (τ n)).map (stripParameter (s + c i (τ n)), t)) ((u i).map (stripParameter s, t)) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt (hn.body i s hs)
  have hLeft (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 (τ n) - R n), ∀ t : CI,
        dist ((w (τ n)).map (s, t)) (output t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · have ht : (w (τ n)).map (0, t) = output t := (w (τ n)).atOutput t
      rw [ht, dist_self]
      exact hε
    · exact ((V4.stripParameter_val_mem_Ioo (c 0 (τ n) - R n)).2.not_ge hs).elim
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.left a (stripParameter_strictMono.le_iff_le.mp hs))
  have hRight (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) (τ n) + R n), ∀ t : CI,
        dist ((w (τ n)).map (s, t)) (input t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c (Fin.last N) (τ n) + R n)).1.not_ge hs).elim
    · have ht : (w (τ n)).map (1, t) = input t := (w (τ n)).atInput t
      rw [ht, dist_self]
      exact hε
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.right a (stripParameter_strictMono.le_iff_le.mp hs))
  have hInner (i : Fin N) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop,
        ∀ s ∈ Icc (stripParameter (c i.castSucc (τ n) + R n)) (stripParameter (c i.succ (τ n) - R n)),
          ∀ t : CI, dist ((w (τ n)).map (s, t)) (chords i.castSucc.succ t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c i.castSucc (τ n) + R n)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (c i.succ (τ n) - R n)).2.not_ge hs.2).elim
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.between i a ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
        stripParameter_strictMono.le_iff_le.mp hs.2⟩)
  exact ⟨τ, hτ, continuation_eventually_polygonClass_eq_sum_of_finite_physical_necks
    ret hK hClosed₀ hClosed₁ (fun n ↦ w (τ n)) (fun n ↦ hwK (τ n)) chords hOut hIn D' u huK
    (fun i n ↦ c i (τ n)) R hR hRtop (fun i n ↦ hGap n i) hBody hLeft hRight hInner⟩

end FixedCompact

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_strict_growing_original_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_strict_growing_original_cuts

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixedPair_polygonClass_on_strict_refinement_of_original_cut_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixedPair_polygonClass_on_strict_refinement_of_original_cut_readings

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_fixed_body_slice_closeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_fixed_body_slice_closeness
