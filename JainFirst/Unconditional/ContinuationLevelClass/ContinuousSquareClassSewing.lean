module

public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripEndTopology
import all JainFirst.StripLevelsMatching

/-!
# Exact class sewing for continuous complementary squares

After disc and sphere excision, the remaining compactified maps are continuous
labelled squares. They need not solve a continuation equation. The established
finite physical clocks therefore apply directly to those maps.

Only the reference level images are confined in a compact set. The accepted
compact-reference homotopy supplies a uniform tolerance for the sewn reference
map and any nearby complementary square, so the complement has no independent
global image-containment premise. Every complete outer and intermediate chord
path and both coefficient labels are retained.

The final theorem uses the existing common strict diagonal of fixed-cut
readings. It proves equality of integral signed classes before any area or
Maslov evaluation. It does not construct the required junction estimates or
the finite forest excisions.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option Elab.async false

local notation "CI" => ChordInterval
local notation "Q" => (CI × CI)

variable {M F : Type} [MetricSpace M] [LocallyCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L₀ L₁ K : Set M} {input output : C(CI, M)}

/-- The compact reference levels alone determine the tolerance. The compared
continuous square retains its exact labels and full end paths. -/
theorem exists_pos_signedClass_eq_sum_near_reference_sewn_clocks
    (R : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁) :
    ∃ ε > (0 : ℝ), ∀ (w : C(Q, M))
      (hw₀ : ∀ s, w (s, 0) ∈ L₀) (hw₁ : ∀ s, w (s, 1) ∈ L₁)
      {N : ℕ} (chords : Fin (N + 2) → C(CI, M))
      (_hout : ∀ t : CI, w (0, t) = chords 0 t)
      (_hin : ∀ t : CI, w (1, t) = chords (Fin.last (N + 1)) t)
      (u : Fin (N + 1) → C(Q, M)) (_huK : ∀ i, range (u i) ⊆ K)
      (hu₀ : ∀ i s, u i (s, 0) ∈ L₀) (hu₁ : ∀ i s, u i (s, 1) ∈ L₁)
      (_huout : ∀ i (t : CI), u i (0, t) = chords i.castSucc t)
      (_huin : ∀ i (t : CI), u i (1, t) = chords i.succ t)
      (seam : Fin (N + 2) → CI) (_hs₀ : seam 0 = 0) (_hs₁ : seam (Fin.last (N + 1)) = 1)
      (q : ∀ i : Fin (N + 1), Path (seam i.castSucc) (seam i.succ)),
      (∀ i s t, dist (w (q i s, t)) (u i (s, t)) < ε) →
        signedSquareClass (stripLabels L₀ L₁) false true w hw₀ hw₁ =
          ∑ i, signedSquareClass (stripLabels L₀ L₁) false true (u i) (hu₀ i) (hu₁ i) := by
  obtain ⟨ε, hε, hclose⟩ := R.exists_pos_fixed_end_homotopy_near_compact hK hClosed₀ hClosed₁
  refine ⟨ε, hε, ?_⟩
  intro w hw₀ hw₁ N c hwout hwin u huK hu₀ hu₁ huout huin seam hs₀ hs₁ q hPieces
  let r : C(CI, CI) := (sewFinitePaths N seam q).toContinuousMap
  let p (i : Fin (N + 1)) : Path (c i.castSucc) (c i.succ) :=
    ⟨(u i).curry, ContinuousMap.ext (huout i), ContinuousMap.ext (huin i)⟩
  let V := (sewFinitePaths N c p).toContinuousMap.uncurry
  let W := w.comp (squareLengthReparam r)
  have hr₀ : r 0 = 0 := (sewFinitePaths N seam q).source.trans hs₀
  have hr₁ : r 1 = 1 := (sewFinitePaths N seam q).target.trans hs₁
  have hW₀ (s : CI) : W (s, 0) ∈ L₀ := hw₀ (r s)
  have hW₁ (s : CI) : W (s, 1) ∈ L₁ := hw₁ (r s)
  have hp₀ (i : Fin (N + 1)) (s : CI) : p i s 0 ∈ L₀ := hu₀ i s
  have hp₁ (i : Fin (N + 1)) (s : CI) : p i s 1 ∈ L₁ := hu₁ i s
  have hV₀ (s : CI) : V (s, 0) ∈ L₀ := sewFinitePaths_side c p 0 hp₀ s
  have hV₁ (s : CI) : V (s, 1) ∈ L₁ := sewFinitePaths_side c p 1 hp₁ s
  have hD (z : Q) : dist (W z) (V z) < ε := by
    obtain ⟨i, s, hq, hp⟩ := sewFinitePaths_point_pair seam c q p z.1
    change dist (w (sewFinitePaths N seam q z.1, z.2)) (sewFinitePaths N c p z.1 z.2) < ε
    rw [hq, hp]
    exact hPieces i s z.2
  have hVK : range V ⊆ K := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, s, hp⟩ := sewFinitePaths_point c p z.1
    change sewFinitePaths N c p z.1 z.2 ∈ K
    rw [hp]
    exact huK i ⟨(s, z.2), rfl⟩
  obtain ⟨H, hLower, hUpper, hFixed⟩ := hclose V W hVK hV₀ hV₁ hW₀ hW₁ (fun z ↦ by simpa only [dist_comm] using hD z)
  have hWout (t : CI) : W (0, t) = c 0 t := by
    change w (r 0, t) = _
    rw [hr₀]
    exact hwout t
  have hWin (t : CI) : W (1, t) = c (Fin.last (N + 1)) t := by
    change w (r 1, t) = _
    rw [hr₁]
    exact hwin t
  have hVout (t : CI) : V (0, t) = c 0 t := by
    change (sewFinitePaths N c p) 0 t = _
    rw [Path.source]
  have hVin (t : CI) : V (1, t) = c (Fin.last (N + 1)) t := by
    change (sewFinitePaths N c p) 1 t = _
    rw [Path.target]
  have hHom := signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
    V W hV₀ hV₁ hW₀ hW₁ H (c 0) (c (Fin.last (N + 1))) hLower hUpper
    (fun τ t ↦ (hFixed 0 (fun t ↦ (hVout t).trans (hWout t).symm) τ t).trans (hVout t))
    (fun τ t ↦ (hFixed 1 (fun t ↦ (hVin t).trans (hWin t).symm) τ t).trans (hVin t))
  have hReparam := signedSquareClass_length_reparam (stripLabels L₀ L₁) false true w
    hw₀ hw₁ r hr₀ hr₁
  refine hReparam.symm.trans (hHom.symm.trans ((signedSquareClass_sewFinitePaths
    (stripLabels L₀ L₁) false true c p hp₀ hp₁).trans ?_))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : (p i).toContinuousMap.uncurry = u i := ContinuousMap.ext fun _ ↦ rfl
  exact signedSquareClass_congr (stripLabels L₀ L₁) false true hm (hp₀ i) (hp₁ i) (hu₀ i) (hu₁ i)

/-- Growing physical body and neck comparisons sew continuous labelled squares;
no equation or global confinement is imposed on the complement. -/
theorem continuous_square_eventually_signedClass_eq_sum_of_finite_physical_necks
    (ret : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (w : ℕ → C(Q, M))
    (hw₀ : ∀ n s, w n (s, 0) ∈ L₀) (hw₁ : ∀ n s, w n (s, 1) ∈ L₁)
    (hwout : ∀ n t, w n (0, t) = output t)
    (hwin : ∀ n t, w n (1, t) = input t) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (hOut : chords 0 = output)
    (hIn : chords (Fin.last (N + 1)) = input)
    (u : Fin (N + 1) → C(Q, M)) (huK : ∀ i, range (u i) ⊆ K)
    (hu₀ : ∀ i s, u i (s, 0) ∈ L₀) (hu₁ : ∀ i s, u i (s, 1) ∈ L₁)
    (huout : ∀ i t, u i (0, t) = chords i.castSucc t)
    (huin : ∀ i t, u i (1, t) = chords i.succ t)
    (c : Fin (N + 1) → ℕ → ℝ) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (hGap : ∀ (i : Fin N) n, c i.castSucc n + R n ≤ c i.succ n - R n)
    (hBody : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist (w n (stripParameter (s + c i n), t)) (u i (stripParameter s, t)) < ε)
    (hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 n - R n),
      ∀ t : CI, dist (w n (s, t)) (output t) < ε)
    (hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) n + R n),
      ∀ t : CI, dist (w n (s, t)) (input t) < ε)
    (hInner : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (c i.castSucc n + R n)) (stripParameter (c i.succ n - R n)),
        ∀ t : CI, dist (w n (s, t)) (chords i.castSucc.succ t) < ε) :
    ∀ᶠ n in atTop, signedSquareClass (stripLabels L₀ L₁) false true (w n) (hw₀ n) (hw₁ n) =
      ∑ i, signedSquareClass (stripLabels L₀ L₁) false true (u i) (hu₀ i) (hu₁ i) := by
  obtain ⟨ε, hε, hClass⟩ :=
    exists_pos_signedClass_eq_sum_near_reference_sewn_clocks ret hK hClosed₀ hClosed₁
  have hLeft' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 n - R n),
      ∀ t : CI, dist (w n (s, t)) (chords 0 t) < ε := by
    simpa only [hOut] using hLeft
  have hRight' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) n + R n),
      ∀ t : CI, dist (w n (s, t)) (chords (Fin.last (N + 1)) t) < ε := by
    simpa only [hIn] using hRight
  have hq := eventually_exists_finite_physical_sewn_clocks w chords
    u huout huin
    c R hR hRtop hGap hBody hLeft' hRight' hInner ε hε
  filter_upwards [hq] with n hn
  obtain ⟨q, hq⟩ := hn
  exact hClass (w n) (hw₀ n) (hw₁ n) chords
    (fun t ↦ hwout n t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hOut.symm))
    (fun t ↦ hwin n t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hIn.symm))
    u huK hu₀ hu₁
    huout huin _
    (finiteProfileSeams_zero _) (finiteProfileSeams_last _) q hq

/-- One common original strict refinement turns fixed-cut readings of continuous
complements into the exact sum of the same reference level classes. Their finite
union of compact images supplies the reference compact set automatically. -/
theorem continuous_square_signedClass_on_strict_refinement_of_original_cut_readings
    (ret : SquareNeighborhoodRetracts M F L₀ L₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (w : ℕ → C(Q, M))
    (hw₀ : ∀ n s, w n (s, 0) ∈ L₀) (hw₁ : ∀ n s, w n (s, 1) ∈ L₁)
    (hwout : ∀ n t, w n (0, t) = output t)
    (hwin : ∀ n t, w n (1, t) = input t) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (hOut : chords 0 = output)
    (hIn : chords (Fin.last (N + 1)) = input)
    (u : Fin (N + 1) → C(Q, M))
    (hu₀ : ∀ i s, u i (s, 0) ∈ L₀) (hu₁ : ∀ i s, u i (s, 1) ∈ L₁)
    (huout : ∀ i t, u i (0, t) = chords i.castSucc t)
    (huin : ∀ i t, u i (1, t) = chords i.succ t)
    (c : Fin (N + 1) → ℕ → ℝ)
    (hfixed : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      OriginalLongitudinalCutReading
        (fun n ↦ originalCompactifiedSlice (w n))
        (fun i ↦ originalCompactifiedSlice (u i))
        c output input (fun j ↦ chords j.castSucc.succ) n R ε) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop,
        signedSquareClass (stripLabels L₀ L₁) false true (w (τ n)) (hw₀ (τ n)) (hw₁ (τ n)) =
          ∑ i, signedSquareClass (stripLabels L₀ L₁) false true (u i) (hu₀ i) (hu₁ i) := by
  let Kref : Set M := ⋃ i, range (u i)
  have hKref : IsCompact Kref := isCompact_iUnion (fun i ↦ isCompact_range (u i).continuous)
  have huKref (i : Fin (N + 1)) : range (u i) ⊆ Kref := by
    intro x hx
    exact mem_iUnion.2 ⟨i, hx⟩
  obtain ⟨τ, R, hτ, hR, hRtop, hGap, hSmall⟩ := exists_strict_growing_original_cuts hfixed
  have hBody (i : Fin (N + 1)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
        dist ((w (τ n)) (stripParameter (s + c i (τ n)), t)) ((u i) (stripParameter s, t)) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt (hn.body i s hs)
  have hLeft (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 (τ n) - R n), ∀ t : CI,
        dist ((w (τ n)) (s, t)) (output t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · have ht : (w (τ n)) (0, t) = output t := hwout (τ n) t
      rw [ht, dist_self]
      exact hε
    · exact ((V4.stripParameter_val_mem_Ioo (c 0 (τ n) - R n)).2.not_ge hs).elim
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.left a (stripParameter_strictMono.le_iff_le.mp hs))
  have hRight (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) (τ n) + R n), ∀ t : CI,
        dist ((w (τ n)) (s, t)) (input t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c (Fin.last N) (τ n) + R n)).1.not_ge hs).elim
    · have ht : (w (τ n)) (1, t) = input t := hwin (τ n) t
      rw [ht, dist_self]
      exact hε
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.right a (stripParameter_strictMono.le_iff_le.mp hs))
  have hInner (i : Fin N) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop,
        ∀ s ∈ Icc (stripParameter (c i.castSucc (τ n) + R n)) (stripParameter (c i.succ (τ n) - R n)),
          ∀ t : CI, dist ((w (τ n)) (s, t)) (chords i.castSucc.succ t) < ε := by
    filter_upwards [hSmall ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨a, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (c i.castSucc (τ n) + R n)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (c i.succ (τ n) - R n)).2.not_ge hs.2).elim
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      (hn.between i a ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
        stripParameter_strictMono.le_iff_le.mp hs.2⟩)
  exact ⟨τ, hτ, continuous_square_eventually_signedClass_eq_sum_of_finite_physical_necks
    ret hKref hClosed₀ hClosed₁ (fun n ↦ w (τ n))
    (fun n ↦ hw₀ (τ n)) (fun n ↦ hw₁ (τ n))
    (fun n ↦ hwout (τ n)) (fun n ↦ hwin (τ n))
    chords hOut hIn u huKref hu₀ hu₁ huout huin
    (fun i n ↦ c i (τ n)) R hR hRtop (fun i n ↦ hGap n i) hBody hLeft hRight hInner⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_pos_signedClass_eq_sum_near_reference_sewn_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_pos_signedClass_eq_sum_near_reference_sewn_clocks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.continuous_square_eventually_signedClass_eq_sum_of_finite_physical_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.continuous_square_eventually_signedClass_eq_sum_of_finite_physical_necks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.continuous_square_signedClass_on_strict_refinement_of_original_cut_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.continuous_square_signedClass_on_strict_refinement_of_original_cut_readings
