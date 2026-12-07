module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup

/-! The half-strip comparison with non-strictly separated body windows.
The trine diagonal choice allows the outer endpoints of the adjacent
windows to meet at the seam. That equality does not affect the estimate. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output li lo ri ro : HamiltonianChord A L₀ L₁}

/-- The exact half-strip comparison survives equality at the single
seam of the two nominal accounting windows. -/
theorem reverseTwoProfilePhysicalSupClose_of_ordered_windows
    (w : ℕ → Strip A input output) (u : Strip A li lo) (v : Strip A ri ro)
    (cL cR R : ℕ → ℝ) (hRlarge : Tendsto R atTop atTop)
    (hGap : ∀ n, cL n + R n ≤ cR n - R n)
    (hout : lo = output) (hmid : li = ro) (hin : ri = input)
    (hBodyL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).slice (s + cL n) t) (u.slice s t) < ε)
    (hBodyR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).slice (s + cR n) t) (v.slice s t) < ε)
    (hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ cL n - R n, ∀ t : ChordInterval,
      dist ((w n).slice s t) (output.val t) < ε)
    (hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ cR n + R n, ∀ t : ChordInterval,
      dist ((w n).slice s t) (input.val t) < ε)
    (hMiddle : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (cL n + R n) (cR n - R n), ∀ t : ChordInterval,
        dist ((w n).slice s t) (li.val t) < ε) :
    reverseTwoProfilePhysicalSupClose w u v cL cR := by
  let c (n : ℕ) := (cL n + cR n) / 2
  let ℓ (n : ℕ) := (cR n - cL n) / 2
  have hℓR (n : ℕ) : R n ≤ ℓ n := by
    dsimp [ℓ]
    linarith only [hGap n]
  have hℓ : Tendsto ℓ atTop atTop :=
    tendsto_atTop_mono hℓR hRlarge
  have hLcoord (n : ℕ) (s : ℝ) : (s + ℓ n) + cL n = c n + s := by
    dsimp [ℓ, c]
    ring
  have hRcoord (n : ℕ) (s : ℝ) : (s - ℓ n) + cR n = c n + s := by
    dsimp [ℓ, c]
    ring
  have hHalves (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      (∀ s ≤ (0 : ℝ), ∀ t : ChordInterval,
        dist ((w n).slice (c n + s) t) (u.slice (s + ℓ n) t) < ε) ∧
      (∀ s ≥ (0 : ℝ), ∀ t : ChordInterval,
        dist ((w n).slice (c n + s) t) (v.slice (s - ℓ n) t) < ε) := by
    obtain ⟨uo, huo⟩ := eventually_atBot.1 (slice_eventually_close_output u (half_pos hε))
    obtain ⟨ui, hui⟩ := eventually_atTop.1 (slice_eventually_close_input u (half_pos hε))
    obtain ⟨vo, hvo⟩ := eventually_atBot.1 (slice_eventually_close_output v (half_pos hε))
    obtain ⟨vi, hvi⟩ := eventually_atTop.1 (slice_eventually_close_input v (half_pos hε))
    let S := max (-uo) (max ui (max (-vo) vi))
    have hS (n : ℕ) (hn : S ≤ R n) :
        -R n ≤ uo ∧ ui ≤ R n ∧ -R n ≤ vo ∧ vi ≤ R n := by
      have h₀ : -uo ≤ R n := (le_max_left _ _).trans hn
      have h₁ : ui ≤ R n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have h₂ : -vo ≤ R n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      have h₃ : vi ≤ R n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      exact ⟨by linarith only [h₀], h₁, by linarith only [h₂], h₃⟩
    filter_upwards [hRlarge.eventually (eventually_ge_atTop S), hBodyL ε hε, hBodyR ε hε,
      hLeft (ε / 2) (half_pos hε), hRight (ε / 2) (half_pos hε),
      hMiddle (ε / 2) (half_pos hε)] with n hRadius hBL hBR hNL hNR hNM
    obtain ⟨hUO, hUI, hVO, hVI⟩ := hS n hRadius
    constructor
    · intro s hs t
      let x := s + ℓ n
      by_cases hFar : x < -R n
      · have hb : c n + s ≤ cL n - R n := by
          have he := hLcoord n s
          dsimp [x] at hFar
          linarith only [hFar, he]
        have h₁ := hNL _ hb t
        have h₂ := huo x (hFar.le.trans hUO) t
        rw [congrArg (fun c : HamiltonianChord A L₀ L₁ ↦ c.val t) hout] at h₂
        exact (dist_triangle _ (output.val t) _).trans_lt (by
          rw [dist_comm (output.val t)]
          linarith only [h₁, h₂])
      · by_cases hThick : x ≤ R n
        · rw [← hLcoord n s]
          exact hBL x ⟨le_of_not_gt hFar, hThick⟩ t
        · have hb₀ : cL n + R n ≤ c n + s := by
            have he := hLcoord n s
            have hh : R n < x := lt_of_not_ge hThick
            dsimp [x] at hh
            linarith only [hh, he]
          have hb₁ : c n + s ≤ cR n - R n := by
            have hg := hGap n
            dsimp [c]
            linarith only [hs, hg]
          have h₁ := hNM _ ⟨hb₀, hb₁⟩ t
          have h₂ := hui x (hUI.trans (le_of_lt (lt_of_not_ge hThick))) t
          exact (dist_triangle _ (li.val t) _).trans_lt (by
            rw [dist_comm (li.val t)]
            linarith only [h₁, h₂])
    · intro s hs t
      let x := s - ℓ n
      by_cases hFar : R n < x
      · have hb : cR n + R n ≤ c n + s := by
          have he := hRcoord n s
          dsimp [x] at hFar
          linarith only [hFar, he]
        have h₁ := hNR _ hb t
        have h₂ := hvi x (hVI.trans hFar.le) t
        rw [congrArg (fun c : HamiltonianChord A L₀ L₁ ↦ c.val t) hin] at h₂
        exact (dist_triangle _ (input.val t) _).trans_lt (by
          rw [dist_comm (input.val t)]
          linarith only [h₁, h₂])
      · by_cases hThick : -R n ≤ x
        · rw [← hRcoord n s]
          exact hBR x ⟨hThick, le_of_not_gt hFar⟩ t
        · have hb₀ : cL n + R n ≤ c n + s := by
            have hg := hGap n
            dsimp [c]
            linarith only [hs, hg]
          have hb₁ : c n + s ≤ cR n - R n := by
            have he := hRcoord n s
            have hh : x < -R n := lt_of_not_ge hThick
            dsimp [x] at hh
            linarith only [hh, he]
          have h₁ := hNM _ ⟨hb₀, hb₁⟩ t
          have h₂ := hvo x ((lt_of_not_ge hThick).le.trans hVO) t
          rw [(congrArg (fun c : HamiltonianChord A L₀ L₁ ↦ c.val t) hmid).symm] at h₂
          exact (dist_triangle _ (li.val t) _).trans_lt (by
            rw [dist_comm (li.val t)]
            linarith only [h₁, h₂])
  change Tendsto ℓ atTop atTop ∧ _
  refine ⟨hℓ, ?_⟩
  intro ε hε
  obtain ⟨ui, hui⟩ := eventually_atTop.1 (slice_eventually_close_input u (half_pos hε))
  obtain ⟨vo, hvo⟩ := eventually_atBot.1 (slice_eventually_close_output v (half_pos hε))
  filter_upwards [hHalves (ε / 2) (half_pos hε),
    hℓ.eventually (eventually_ge_atTop (max (ui + 1) (1 - vo)))] with n hn hLarge
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t
    exact (hn.1 s hs t).trans (half_lt_self hε)
  · intro s hs t
    exact (hn.2 s hs t).trans (half_lt_self hε)
  · intro s hs t
    by_cases h : s ≤ 0
    · have hL := (le_max_left (ui + 1) (1 - vo)).trans hLarge
      have h₂ := hui (s + ℓ n) (by linarith only [hL, hs.1]) t
      exact (dist_triangle _ (u.slice (s + ℓ n) t) _).trans_lt (by
        linarith only [hn.1 s h t, h₂])
    · have hR' := (le_max_right (ui + 1) (1 - vo)).trans hLarge
      have h₂ := hvo (s - ℓ n) (by linarith only [hR', hs.2]) t
      rw [(congrArg (fun c : HamiltonianChord A L₀ L₁ ↦ c.val t) hmid).symm] at h₂
      exact (dist_triangle _ (v.slice (s - ℓ n) t) _).trans_lt (by
        linarith only [hn.2 s (le_of_not_ge h) t, h₂])

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose_of_ordered_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose_of_ordered_windows
