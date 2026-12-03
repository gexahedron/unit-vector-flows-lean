module

public import JainFirst.Floer.FiniteStripSewnClass
public import JainFirst.Floer.StripEndTopology
public import JainFirst.StripLevelsMatching
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.StripLevelsMatching

/-!
# Physical finite cuts yield the sewn class of the original strips

The clocks pass through the original thick-body windows and the exact
complementary necks. Internal seams sit at the positive cut of the preceding
level, while the two outer seams are the genuine ends of the compact source.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "CI" => ChordInterval
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)

/-- The internal seams are the positive body cuts, not independently
chosen comparison parameters. The external seams are exactly zero and one. -/
def finiteProfileSeams {N : ℕ} (right : Fin (N + 1) → CI) : Fin (N + 2) → CI :=
  Fin.lastCases 1 (Fin.cases 0 (fun i : Fin N ↦ right i.castSucc))

@[simp] theorem finiteProfileSeams_zero {N : ℕ} (r : Fin (N + 1) → CI) :
    finiteProfileSeams r 0 = 0 := by
  change finiteProfileSeams r (0 : Fin (N + 1)).castSucc = 0
  simp only [finiteProfileSeams, Fin.lastCases_castSucc, Fin.cases_zero]

@[simp] theorem finiteProfileSeams_last {N : ℕ} (r : Fin (N + 1) → CI) :
    finiteProfileSeams r (Fin.last (N + 1)) = 1 := by
  simp [finiteProfileSeams]

@[simp] theorem finiteProfileSeams_between {N : ℕ} (right : Fin (N + 1) → CI) (i : Fin N) :
    finiteProfileSeams right i.castSucc.succ = right i.castSucc := by
  have h : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [h]
  simp only [finiteProfileSeams, Fin.lastCases_castSucc, Fin.cases_succ]

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

private theorem eventually_compact_left_tail (u : Strip P input output)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ stripParameter (-R n), ∀ t : CI, dist (u.map (s, t)) (output.val t) < ε := by
  obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atOutput ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop (-b))] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · change dist (u.map (chordStart, t)) (output.val t) < ε
    rwa [u.atOutput, dist_self]
  · exact ((V4.stripParameter_val_mem_Ioo (-R n)).2.not_ge hs).elim
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  have hxb : x ≤ b := hx.trans (by linarith only [hn])
  exact (ContinuousMap.dist_apply_le_dist (f := u.slice x) (g := output.val) t).trans_lt (hb x hxb)

private theorem eventually_compact_right_tail (u : Strip P input output)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≥ stripParameter (R n), ∀ t : CI, dist (u.map (s, t)) (input.val t) < ε := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop b)] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · exact ((V4.stripParameter_val_mem_Ioo (R n)).1.not_ge hs).elim
  · change dist (u.map (chordFinish, t)) (input.val t) < ε
    rwa [u.atInput, dist_self]
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  exact (ContinuousMap.dist_apply_le_dist (f := u.slice x) (g := input.val) t).trans_lt (hb x (hn.trans hx))

variable [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Growing physical windows and physical confinement in all complementary
necks give the exact signed integral class sum on the full supplied sequence. -/
theorem Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁) (hC₀ : IsCompact L₀) (hC₁ : IsCompact L₁)
    (w : ℕ → Strip P input output) {N : ℕ}
    (chords : Fin (N + 2) → HamiltonianChord P L₀ L₁)
    (hOut : chords 0 = output) (hIn : chords (Fin.last (N + 1)) = input)
    (u : ∀ i : Fin (N + 1), Strip P (chords i.succ) (chords i.castSucc))
    (c : Fin (N + 1) → ℕ → ℝ) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (hGap : ∀ (i : Fin N) n, c i.castSucc n + R n ≤ c i.succ n - R n)
    (hBody : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + c i n), t)) ((u i).map (stripParameter s, t)) < ε)
    (hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ stripParameter (c 0 n - R n), ∀ t : CI, dist ((w n).map (s, t)) (output.val t) < ε)
    (hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ stripParameter (c (Fin.last N) n + R n), ∀ t : CI, dist ((w n).map (s, t)) (input.val t) < ε)
    (hInner : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (c i.castSucc n + R n)) (stripParameter (c i.succ n - R n)), ∀ t : CI,
        dist ((w n).map (s, t)) ((chords i.castSucc.succ).val t) < ε) :
    ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨ε, hε, hClass⟩ := Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks
    (P := P) (input := input) (output := output) retracts hC₀ hC₁
  let shift (n : ℕ) (i : Fin (N + 1)) : C(CI, CI) :=
    ⟨lengthShift (c i n), continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let l (n : ℕ) := stripParameter (-R n)
  let r (n : ℕ) := stripParameter (R n)
  let right (n : ℕ) (i : Fin (N + 1)) := shift n i (r n)
  let seam (n : ℕ) := finiteProfileSeams (right n)
  have hLread (n : ℕ) (i : Fin (N + 1)) : shift n i (l n) = stripParameter (c i n - R n) := by
    change lengthShift (c i n) (stripParameter (-R n)) = _
    rw [lengthShift_stripParameter, add_comm, sub_eq_add_neg]
  have hRread (n : ℕ) (i : Fin (N + 1)) : right n i = stripParameter (c i n + R n) := by
    change lengthShift (c i n) (stripParameter (R n)) = _
    rw [lengthShift_stripParameter, add_comm]
  have hA (n : ℕ) (i : Fin (N + 1)) : seam n i.castSucc ≤ shift n i (l n) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change finiteProfileSeams (right n) 0 ≤ _
      rw [finiteProfileSeams_zero]
      exact (shift n 0 (l n)).property.1
    · have h : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      change finiteProfileSeams (right n) j.succ.castSucc ≤ _
      rw [h, finiteProfileSeams_between, hRread, hLread]
      exact stripParameter_strictMono.monotone (hGap j n)
  have hB (n : ℕ) (i : Fin (N + 1)) : shift n i (r n) ≤ seam n i.succ := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change right n (Fin.last N) ≤ finiteProfileSeams (right n) (Fin.last (N + 1))
      rw [finiteProfileSeams_last]
      exact (right n (Fin.last N)).property.2
    · change right n j.castSucc ≤ finiteProfileSeams (right n) j.castSucc.succ
      rw [finiteProfileSeams_between]
  have hPhysLeft (i : Fin (N + 1)) : ∀ᶠ n in atTop, ∀ s ∈ Icc (seam n i.castSucc) (shift n i (l n)),
      ∀ t : CI, dist ((w n).map (s, t)) ((chords i.castSucc).val t) < ε / 2 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · filter_upwards [hLeft (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.2
      change s ≤ shift n 0 (l n) at hm
      rw [hLread] at hm
      rw [show (0 : Fin (N + 1)).castSucc = 0 from rfl, hOut]
      exact hn s hm t
    · filter_upwards [hInner j (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.1
      have he : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      change finiteProfileSeams (right n) j.succ.castSucc ≤ s at hm
      rw [he, finiteProfileSeams_between, hRread] at hm
      have hM := hs.2
      change s ≤ shift n j.succ (l n) at hM
      rw [hLread] at hM
      rw [he]
      exact hn s ⟨hm, hM⟩ t
  have hPhysRight (i : Fin (N + 1)) : ∀ᶠ n in atTop, ∀ s ∈ Icc (shift n i (r n)) (seam n i.succ),
      ∀ t : CI, dist ((w n).map (s, t)) ((chords i.succ).val t) < ε / 2 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · filter_upwards [hRight (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.1
      change right n (Fin.last N) ≤ s at hm
      rw [hRread] at hm
      rw [show (Fin.last N).succ = Fin.last (N + 1) from rfl, hIn]
      exact hn s hm t
    · filter_upwards [hInner j (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.1
      change right n j.castSucc ≤ s at hm
      rw [hRread] at hm
      have hM := hs.2
      change s ≤ finiteProfileSeams (right n) j.castSucc.succ at hM
      rw [finiteProfileSeams_between, hRread] at hM
      exact hn s ⟨hm, hM.trans (stripParameter_strictMono.monotone (hGap j n))⟩ t
  have hBody' (i : Fin (N + 1)) : ∀ᶠ n in atTop, ∀ s ∈ Icc (l n) (r n), ∀ t : CI,
      dist ((w n).map (shift n i s, t)) ((u i).map (s, t)) < ε := by
    filter_upwards [hBody i ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (-R n)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (R n)).2.not_ge hs.2).elim
    change dist ((w n).map (lengthShift (c i n) (stripParameter x), t))
      ((u i).map (stripParameter x, t)) < ε
    rw [lengthShift_stripParameter]
    exact hn x ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
      stripParameter_strictMono.le_iff_le.mp hs.2⟩ t
  filter_upwards [eventually_all.2 hBody', eventually_all.2 hPhysLeft, eventually_all.2 hPhysRight,
    eventually_all.2 (fun i ↦ eventually_compact_left_tail (u i) hRtop (half_pos hε)),
    eventually_all.2 (fun i ↦ eventually_compact_right_tail (u i) hRtop (half_pos hε))]
    with n hBodyN hLeftN hRightN hTailL hTailR
  have hQ (i : Fin (N + 1)) := exists_comparison_pieceClock (w n).map (u i).map (shift n i)
    (V4.stripParameter_val_mem_Ioo (-R n)).1
    (stripParameter_strictMono (by linarith only [hR n] : -R n < R n))
    (V4.stripParameter_val_mem_Ioo (R n)).2 (hA n i) (hB n i)
    (chords i.castSucc).val (chords i.succ).val (hBodyN i) (hLeftN i) (hRightN i) (hTailL i) (hTailR i)
  choose q hq using hQ
  exact hClass (w n) chords hOut hIn u (seam n)
    (finiteProfileSeams_zero _) (finiteProfileSeams_last _) q hq

end JainFirst.Floer
