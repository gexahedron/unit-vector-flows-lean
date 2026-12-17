module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryProfiles
public import JainFirst.Pairwise.NativeCylindricalBrokenNecks
public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts
import all JainFirst.Pairwise.NativeCylindricalRigidNecks

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
Physical reverse closeness for two *given* exhaustive profiles in the
original noncompact cylindrical target. The diagonal extraction retains
their actual centres and profile strips. All three complementary necks
are controlled in the same compact confinement set, including the two
complete exterior half-strips. No weighted size or phase condition is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 GraphTrace StripCompactness
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

section HalfSup

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output li lo ri ro : HamiltonianChord A L₀ L₁}

private theorem slice_eventually_close_input (u : Strip A li lo) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t : ChordInterval, dist (u.slice s t) (li.val t) < ε := by
  filter_upwards [Metric.tendsto_nhds.1 u.tendsto_slice_atInput ε hε] with s hs t
  exact (ContinuousMap.dist_apply_le_dist (f := u.slice s) (g := li.val) t).trans_lt hs

private theorem slice_eventually_close_output (u : Strip A li lo) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atBot, ∀ t : ChordInterval, dist (u.slice s t) (lo.val t) < ε := by
  filter_upwards [Metric.tendsto_nhds.1 u.tendsto_slice_atOutput ε hε] with s hs t
  exact (ContinuousMap.dist_apply_le_dist (f := u.slice s) (g := lo.val) t).trans_lt hs

/-- Global physical metric comparison in the original coordinates. The
middle of the original sequence is translated by the midpoint of the two
given profile centres; their half difference is the splice length. -/
def reverseTwoProfilePhysicalSupClose (w : ℕ → Strip A input output)
    (u : Strip A li lo) (v : Strip A ri ro) (cL cR : ℕ → ℝ) : Prop :=
  let c (n : ℕ) := (cL n + cR n) / 2
  let ℓ (n : ℕ) := (cR n - cL n) / 2
  Tendsto ℓ atTop atTop ∧
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    (∀ s ≤ (0 : ℝ), ∀ t : ChordInterval,
      dist ((w n).slice (c n + s) t) (u.slice (s + ℓ n) t) < ε) ∧
    (∀ s ≥ (0 : ℝ), ∀ t : ChordInterval,
      dist ((w n).slice (c n + s) t) (v.slice (s - ℓ n) t) < ε) ∧
    ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : ChordInterval,
      dist ((w n).slice (c n + s) t) (li.val t) < ε

/-- Glue the *estimates*, not the maps. Both closed thick windows and all
three entire complementary necks are used. The result is a global sup
comparison on both halves, with the original middle chord on the fixed band. -/
theorem reverseTwoProfilePhysicalSupClose_of_windows
    (w : ℕ → Strip A input output) (u : Strip A li lo) (v : Strip A ri ro)
    (cL cR R : ℕ → ℝ) (_hR : ∀ n, 0 < R n) (hRlarge : Tendsto R atTop atTop)
    (hGap : ∀ n, cL n + R n < cR n - R n)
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
  have hℓR (n : ℕ) : R n < ℓ n := by
    dsimp [ℓ]
    linarith only [hGap n]
  have hℓ : Tendsto ℓ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hℓR n).le) hRlarge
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

/-- Feed the half- and middle-band estimates to the *actual* spliced
centre. The caller supplies only the two literal exterior equations of
its own centre and its middle-band value limit; no replacement centre,
fibre readout, uniform derivative estimate, or weight occurs here. -/
theorem reverseTwoProfilePhysicalSupClose.toActualSplicedCentre
    {w : ℕ → Strip A input output} {u : Strip A li lo} {v : Strip A ri ro}
    {cL cR : ℕ → ℝ} (hClose : reverseTwoProfilePhysicalSupClose w u v cL cR)
    (centre : ℝ → C(ChordInterval × ChordInterval, M)) (R₀ : ℝ)
    (hLeft : ∀ ℓ > R₀, ∀ s ≤ (-1 : ℝ), ∀ t : ChordInterval,
      centre ℓ (stripParameter s,t) = u.slice (s + ℓ) t)
    (hRight : ∀ ℓ > R₀, ∀ s ≥ (1 : ℝ), ∀ t : ChordInterval,
      centre ℓ (stripParameter s,t) = v.slice (s - ℓ) t)
    (hBand : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : ChordInterval,
        dist (centre ℓ (stripParameter s,t)) (li.val t) < ε) :
    let c (n : ℕ) := (cL n + cR n) / 2
    let ℓ (n : ℕ) := (cR n - cL n) / 2
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, ∀ t : ChordInterval,
      dist ((w n).slice (c n + s) t) (centre (ℓ n) (stripParameter s,t)) < ε := by
  let c (n : ℕ) := (cL n + cR n) / 2
  let ℓ (n : ℕ) := (cR n - cL n) / 2
  obtain ⟨hℓ, hSup⟩ := hClose
  change Tendsto ℓ atTop atTop at hℓ
  change ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, ∀ t : ChordInterval,
    dist ((w n).slice (c n + s) t) (centre (ℓ n) (stripParameter s,t)) < ε
  intro ε hε
  filter_upwards [hℓ.eventually (eventually_gt_atTop R₀), hSup (ε / 2) (half_pos hε),
    hℓ.eventually (hBand (ε / 2) (half_pos hε))] with n hn h hM
  intro s t
  by_cases hsL : s ≤ -1
  · rw [hLeft (ℓ n) hn s hsL t]
    exact (h.1 s (by linarith only [hsL]) t).trans (half_lt_self hε)
  · by_cases hsR : 1 ≤ s
    · rw [hRight (ℓ n) hn s hsR t]
      exact (h.2.1 s (by linarith only [hsR]) t).trans (half_lt_self hε)
    · have hBand' : s ∈ Icc (-1 : ℝ) 1 :=
        ⟨(lt_of_not_ge hsL).le, (lt_of_not_ge hsR).le⟩
      have h₁ := h.2.2 s hBand' t
      have h₂ := hM s hBand' t
      exact (dist_triangle _ (li.val t) _).trans_lt (by
        rw [dist_comm (li.val t)]
        linarith only [h₁, h₂])

end HalfSup

section ExhaustiveReverse

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {input output : HamiltonianChord A L₀ L₁}

include hRange₀ hRange₁ in
/-- Same two actual exhaustive profiles, matched full chords, and
confinement set. A further strict subsequence is only the original
diagonal for the moving thick cuts; no new profile is selected. -/
theorem ExhaustiveProfiles.exists_reversePhysicalSup_of_two
    {w : ℕ → Strip A input output} (C : ExhaustiveProfiles D w) (hTwo : C.length = 1)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    {K : Set (Xₘ D)} (hK : IsCompact K)
    (hConfined : ∀ n, range (w n).map ⊆ K)
    {B : ℝ} (hEnergy : ∀ n, (w n).energy ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      reverseTwoProfilePhysicalSupClose (fun n ↦ w (C.subsequence (σ n)))
        (C.profile 0).strip (C.profile (Fin.last C.length)).strip
        (fun n ↦ C.center 0 (σ n)) (fun n ↦ C.center (Fin.last C.length) (σ n)) := by
  classical
  obtain ⟨σ, R, hσ, hR, hRlarge, hOrder, _, hRightCuts, hBody, _, hMass⟩ :=
    exists_nativeStrip_selected_movingCuts_confined hZero C.profile C.ordered C.residual_small
  let z (n : ℕ) := w (C.subsequence (σ n))
  let center (i : Fin (C.length + 1)) (n : ℕ) := C.center i (σ n)
  let a (i : Fin (C.length + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (C.length + 1)) (n : ℕ) := center i n + R n
  let k : Fin C.length := ⟨0, by omega⟩
  have hk₀ : k.castSucc = 0 := by
    apply Fin.ext
    rfl
  have hk₁ : k.succ = Fin.last C.length := by
    apply Fin.ext
    simpa only [k, Fin.val_succ, Fin.val_last, zero_add] using hTwo.symm
  have hGap (i : Fin C.length) (n : ℕ) : b i.castSucc n < a i.succ n :=
    hOrder i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hGap₂ (n : ℕ) : b 0 n < a (Fin.last C.length) n := by
    simpa only [hk₀, hk₁] using hGap k n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with hij | rfl
    · have h := hOrder i j hij n
      change center i n + R n < center j n - R n at h
      linarith only [h, hR n]
    · rfl
  have hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n,
      (z n).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hMass ε hε] with n hn s hs
    apply hn s
    intro i
    have hc := hMono n (Fin.zero_le i)
    change s ≤ center 0 n - R n at hs
    exact (by linarith only [hs,hc] : R n ≤ -(s - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last C.length) n,
      (z n).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hMass ε hε] with n hn s hs
    apply hn s
    intro i
    have hc := hMono n (Fin.le_last i)
    change center (Fin.last C.length) n + R n ≤ s at hs
    exact (by linarith only [hs,hc] : R n ≤ s - center i n).trans (le_abs_self _)
  have hMassM (i : Fin C.length) : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b i.castSucc n) (a i.succ n), (z n).longitudinalWindowMass s 2 < ε :=
    Floer.V4.nativeStrip_local_mass_between_selected_cuts σ R hR hOrder hMass
      i.castSucc i.succ rfl
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨hNeckL, hNeckR, hNeckM⟩ :=
    NativeCylindricalBroken.selected_finite_neck_close
      (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
      (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion (hω D)
      hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hK z
      (fun n ↦ hEnergy (C.subsequence (σ n))) (fun n ↦ hConfined (C.subsequence (σ n)))
      a b (fun i n ↦ (hGap i n).le) hMassL hMassR hMassM
      (fun i ↦ (C.profile i).input) hRightCuts
  have hMonoParam := NativeCylindricalRigid.stripParameter_strictMono.monotone
  have hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n, ∀ t : ChordInterval,
      dist ((z n).slice s t) (output.val t) < ε := by
    intro ε hε
    filter_upwards [hNeckL ε hε] with n hn s hs t
    exact hn _ (hMonoParam hs) t
  have hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last C.length) n, ∀ t : ChordInterval,
      dist ((z n).slice s t) (input.val t) < ε := by
    intro ε hε
    filter_upwards [hNeckR ε hε] with n hn s hs t
    exact hn _ (hMonoParam hs) t
  have hMiddle : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b 0 n) (a (Fin.last C.length) n), ∀ t : ChordInterval,
        dist ((z n).slice s t) ((C.profile 0).input.val t) < ε := by
    intro ε hε
    filter_upwards [hNeckM k ε hε] with n hn s hs t
    have hS : stripParameter s ∈
        Icc (stripParameter (b k.castSucc n)) (stripParameter (a k.succ n)) := by
      rw [hk₀, hk₁]
      exact ⟨hMonoParam hs.1, hMonoParam hs.2⟩
    have hm := hn _ hS t
    have he := congrArg (fun i : Fin (C.length + 1) ↦ (C.profile i).input.val t) hk₀
    rw [he] at hm
    change dist ((z n).map (stripParameter s,t)) ((C.profile 0).input.val t) < ε
    exact hm
  have hMatched : (C.profile 0).input = (C.profile (Fin.last C.length)).output := by
    exact (congrArg (fun i : Fin (C.length + 1) ↦ (C.profile i).input) hk₀).symm.trans
      ((C.matched k).trans (congrArg (fun i : Fin (C.length + 1) ↦ (C.profile i).output) hk₁))
  exact ⟨σ, hσ, reverseTwoProfilePhysicalSupClose_of_windows z
    (C.profile 0).strip (C.profile (Fin.last C.length)).strip
    (center 0) (center (Fin.last C.length)) R hR hRlarge hGap₂ C.output_eq hMatched C.input_eq
    (hBody 0 (C.concentration_empty 0))
    (hBody (Fin.last C.length) (C.concentration_empty _)) hLeft hRight hMiddle⟩

end ExhaustiveReverse

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose_of_windows

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose.toActualSplicedCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseTwoProfilePhysicalSupClose.toActualSplicedCentre

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ExhaustiveProfiles.exists_reversePhysicalSup_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ExhaustiveProfiles.exists_reversePhysicalSup_of_two
