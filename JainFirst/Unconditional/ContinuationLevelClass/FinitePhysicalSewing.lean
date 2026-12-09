module

public import JainFirst.Floer.FiniteStripPhysicalSewnClass
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.ContinuationNativeLabelledClass
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripEndTopology
import all JainFirst.StripLevelsMatching

/-!
# Finite class sewing on the original confined continuation carrier

Sew one native K level and finitely many levels of its different exact
autonomous ends. At the topological step the equation is immaterial;
each component is its literal compactified map, and each seam retains
the complete transverse path. The same step applies to the literal
fixed-label squares of a moving comparison after adjoining the collars
and caps. It does not supply any analytical neck-closeness hypotheses.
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

section Topological

variable {M F : Type} [MetricSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L₀ L₁ K : Set M}

/-- One tolerance on the original compact carrier for the literal full-chord
sewing. Each comparison clock runs through the appropriate physical piece
of the original source square and the time coordinate is never changed. -/
theorem exists_pos_signedClass_eq_sum_of_confined_sewn_clocks
    (R : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁) :
    ∃ ε > (0 : ℝ), ∀ (w : C(Q, M)) (_hwK : range w ⊆ K)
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
  obtain ⟨ε, hε, hclose⟩ := R.exists_pos_fixed_end_homotopy_on_compact hK hClosed₀ hClosed₁
  refine ⟨ε, hε, ?_⟩
  intro w hwK hw₀ hw₁ N c hwout hwin u huK hu₀ hu₁ huout huin seam hs₀ hs₁ q hPieces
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
  have hWK : range W ⊆ K := by
    rintro _ ⟨z, rfl⟩
    exact hwK ⟨(r z.1, z.2), rfl⟩
  have hVK : range V ⊆ K := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, s, hp⟩ := sewFinitePaths_point c p z.1
    change sewFinitePaths N c p z.1 z.2 ∈ K
    rw [hp]
    exact huK i ⟨(s, z.2), rfl⟩
  obtain ⟨H, hLower, hUpper, hFixed⟩ := hclose W V hWK hVK hW₀ hW₁ hV₀ hV₁ hD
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
    W V hW₀ hW₁ hV₀ hV₁ H (c 0) (c (Fin.last (N + 1))) hLower hUpper
    (fun τ t ↦ (hFixed 0 (fun t ↦ (hWout t).trans (hVout t).symm) τ t).trans (hWout t))
    (fun τ t ↦ (hFixed 1 (fun t ↦ (hWin t).trans (hVin t).symm) τ t).trans (hWin t))
  have hReparam := signedSquareClass_length_reparam (stripLabels L₀ L₁) false true w
    hw₀ hw₁ r hr₀ hr₁
  refine hReparam.symm.trans (hHom.trans ((signedSquareClass_sewFinitePaths
    (stripLabels L₀ L₁) false true c p hp₀ hp₁).trans ?_))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : (p i).toContinuousMap.uncurry = u i := ContinuousMap.ext fun _ ↦ rfl
  exact signedSquareClass_congr (stripLabels L₀ L₁) false true hm (hp₀ i) (hp₁ i) (hu₀ i) (hu₁ i)

end Topological

section PhysicalClocks

open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)

variable {M : Type} [MetricSpace M]

private theorem eventually_square_left_tail (u : C(Q, M)) {c : C(CI, M)}
    (hc : ∀ t : CI, u (0, t) = c t)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ stripParameter (-R n), ∀ t : CI, dist (u (s, t)) (c t) < ε := by
  have heq : u.curry 0 = c := ContinuousMap.ext hc
  have hlim : Tendsto (fun s : ℝ ↦ u.curry (stripParameter s)) atBot (𝓝 c) := by
    simpa only [Function.comp_def, show chordStart = (0 : CI) from rfl, heq] using
      (u.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot)
  obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hlim ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop (-b))] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · rw [hc, dist_self]
    exact hε
  · exact ((V4.stripParameter_val_mem_Ioo (-R n)).2.not_ge hs).elim
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  have hxb : x ≤ b := hx.trans (by linarith only [hn])
  exact (ContinuousMap.dist_apply_le_dist (f := u.curry (stripParameter x)) (g := c) t).trans_lt (hb x hxb)

private theorem eventually_square_right_tail (u : C(Q, M)) {c : C(CI, M)}
    (hc : ∀ t : CI, u (1, t) = c t)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≥ stripParameter (R n), ∀ t : CI, dist (u (s, t)) (c t) < ε := by
  have heq : u.curry 1 = c := ContinuousMap.ext hc
  have hlim : Tendsto (fun s : ℝ ↦ u.curry (stripParameter s)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, show chordFinish = (1 : CI) from rfl, heq] using
      (u.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop b)] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · exact ((V4.stripParameter_val_mem_Ioo (R n)).1.not_ge hs).elim
  · rw [hc, dist_self]
    exact hε
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  exact (ContinuousMap.dist_apply_le_dist (f := u.curry (stripParameter x)) (g := c) t).trans_lt
    (hb x (hn.trans hx))

/-- Produce the physical comparison clocks, rather than postulating them
for a fixed K or at the future collared/capped level. The thickness grows
in the original coordinate, internal seams are the actual positive cuts,
and the windows include the full time interval on the same original maps. -/
theorem eventually_exists_finite_physical_sewn_clocks
    (w : ℕ → C(Q, M)) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (u : Fin (N + 1) → C(Q, M))
    (huout : ∀ i (t : CI), u i (0, t) = chords i.castSucc t)
    (huin : ∀ i (t : CI), u i (1, t) = chords i.succ t)
    (c : Fin (N + 1) → ℕ → ℝ) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (hGap : ∀ (i : Fin N) n, c i.castSucc n + R n ≤ c i.succ n - R n)
    (hBody : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist (w n (stripParameter (s + c i n), t)) (u i (stripParameter s, t)) < ε)
    (hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ stripParameter (c 0 n - R n), ∀ t : CI, dist (w n (s, t)) (chords 0 t) < ε)
    (hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ stripParameter (c (Fin.last N) n + R n), ∀ t : CI,
        dist (w n (s, t)) (chords (Fin.last (N + 1)) t) < ε)
    (hInner : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (c i.castSucc n + R n)) (stripParameter (c i.succ n - R n)),
        ∀ t : CI, dist (w n (s, t)) (chords i.castSucc.succ t) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let seam := finiteProfileSeams (fun i ↦ stripParameter (c i n + R n))
      ∃ q : ∀ i : Fin (N + 1), Path (seam i.castSucc) (seam i.succ),
        ∀ i s t, dist (w n (q i s, t)) (u i (s, t)) < ε := by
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
      ∀ t : CI, dist ((w n) (s, t)) ((chords i.castSucc) t) < ε / 2 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · filter_upwards [hLeft (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.2
      change s ≤ shift n 0 (l n) at hm
      rw [hLread] at hm
      change dist (w n (s, t)) (chords 0 t) < ε / 2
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
      ∀ t : CI, dist ((w n) (s, t)) ((chords i.succ) t) < ε / 2 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · filter_upwards [hRight (ε / 2) (half_pos hε)] with n hn s hs t
      have hm := hs.1
      change right n (Fin.last N) ≤ s at hm
      rw [hRread] at hm
      change dist (w n (s, t)) (chords (Fin.last (N + 1)) t) < ε / 2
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
      dist ((w n) (shift n i s, t)) ((u i) (s, t)) < ε := by
    filter_upwards [hBody i ε hε] with n hn s hs t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (-R n)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (R n)).2.not_ge hs.2).elim
    change dist ((w n) (lengthShift (c i n) (stripParameter x), t))
      ((u i) (stripParameter x, t)) < ε
    rw [lengthShift_stripParameter]
    exact hn x ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
      stripParameter_strictMono.le_iff_le.mp hs.2⟩ t
  filter_upwards [eventually_all.2 hBody', eventually_all.2 hPhysLeft, eventually_all.2 hPhysRight,
    eventually_all.2 (fun i ↦ eventually_square_left_tail (u i) (huout i) hRtop (half_pos hε)),
    eventually_all.2 (fun i ↦ eventually_square_right_tail (u i) (huin i) hRtop (half_pos hε))]
    with n hBodyN hLeftN hRightN hTailL hTailR
  have hQ (i : Fin (N + 1)) := exists_comparison_pieceClock (w n) (u i) (shift n i)
    (V4.stripParameter_val_mem_Ioo (-R n)).1
    (stripParameter_strictMono (by linarith only [hR n] : -R n < R n))
    (V4.stripParameter_val_mem_Ioo (R n)).2 (hA n i) (hB n i)
    (chords i.castSucc) (chords i.succ) (hBodyN i) (hLeftN i) (hRightN i) (hTailL i) (hTailR i)
  choose q hq using hQ
  have hRead : right n = fun i ↦ stripParameter (c i n + R n) := funext (hRread n)
  rw [← hRead]
  exact ⟨q, hq⟩

end PhysicalClocks

section Native

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm IM M} {D : ContinuationData form} {L₀ L₁ K : Set M}
  {input output : C(CI, M)}

/-- The square-pushforward uses the actual fixed-boundary continuation
strip, with its native signs and original boundary labels. -/
theorem continuation_polygonClass_eq_signedSquareClass
    (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    w.polygonClass = signedSquareClass (stripLabels L₀ L₁) false true w.map w.atLower w.atUpper := by
  unfold ContinuationStrip.polygonClass signedSquareClass
  congr 3

/-- Direct application to a genuine fixed-pair continuation sequence.
The compactified native maps and each independently prescribed equation
are retained, so autonomous endpoints are converted by `Strip.toContinuation`
and their summands simplify by `Strip.toContinuation_polygonClass`. -/
theorem continuation_eventually_polygonClass_eq_sum_of_confined_sewn_clocks
    (R : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (w : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hwK : ∀ n, range (w n).map ⊆ K) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (hOut : chords 0 = output)
    (hIn : chords (Fin.last (N + 1)) = input)
    (D' : Fin (N + 1) → ContinuationData form)
    (u : ∀ i, ContinuationStrip (D' i) (fun _ ↦ L₀) (fun _ ↦ L₁) (chords i.succ) (chords i.castSucc))
    (huK : ∀ i, range (u i).map ⊆ K)
    (seam : ℕ → Fin (N + 2) → CI) (hs₀ : ∀ n, seam n 0 = 0)
    (hs₁ : ∀ n, seam n (Fin.last (N + 1)) = 1)
    (q : ∀ n (i : Fin (N + 1)), Path (seam n i.castSucc) (seam n i.succ))
    (hPieces : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i s t,
      dist ((w n).map (q n i s, t)) ((u i).map (s, t)) < ε) :
    ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨ε, hε, hClass⟩ := exists_pos_signedClass_eq_sum_of_confined_sewn_clocks R hK hClosed₀ hClosed₁
  filter_upwards [hPieces ε hε] with n hn
  simp only [continuation_polygonClass_eq_signedSquareClass]
  exact hClass (w n).map (hwK n) (w n).atLower (w n).atUpper chords
    (fun t ↦ (w n).atOutput t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hOut.symm))
    (fun t ↦ (w n).atInput t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hIn.symm))
    (fun i ↦ (u i).map) huK (fun i ↦ (u i).atLower) (fun i ↦ (u i).atUpper)
    (fun i ↦ (u i).atOutput) (fun i ↦ (u i).atInput) (seam n) (hs₀ n) (hs₁ n) (q n) hn

/-- Paper-facing fixed-pair comparison: one actual K sequence and the
literal matched native levels with the same full outer chord paths.
Growing thick windows plus the physical neck bounds, rather than
an assumed homological identity, imply eventual class conservation. -/
theorem continuation_eventually_polygonClass_eq_sum_of_finite_physical_necks
    (ret : SquareNeighborhoodRetracts M F L₀ L₁)
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (w : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hwK : ∀ n, range (w n).map ⊆ K) {N : ℕ}
    (chords : Fin (N + 2) → C(CI, M)) (hOut : chords 0 = output)
    (hIn : chords (Fin.last (N + 1)) = input)
    (D' : Fin (N + 1) → ContinuationData form)
    (u : ∀ i, ContinuationStrip (D' i) (fun _ ↦ L₀) (fun _ ↦ L₁) (chords i.succ) (chords i.castSucc))
    (huK : ∀ i, range (u i).map ⊆ K)
    (c : Fin (N + 1) → ℕ → ℝ) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (hGap : ∀ (i : Fin N) n, c i.castSucc n + R n ≤ c i.succ n - R n)
    (hBody : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + c i n), t)) ((u i).map (stripParameter s, t)) < ε)
    (hLeft : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 n - R n),
      ∀ t : CI, dist ((w n).map (s, t)) (output t) < ε)
    (hRight : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) n + R n),
      ∀ t : CI, dist ((w n).map (s, t)) (input t) < ε)
    (hInner : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (c i.castSucc n + R n)) (stripParameter (c i.succ n - R n)),
        ∀ t : CI, dist ((w n).map (s, t)) (chords i.castSucc.succ t) < ε) :
    ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨ε, hε, hClass⟩ :=
    exists_pos_signedClass_eq_sum_of_confined_sewn_clocks ret hK hClosed₀ hClosed₁
  have hLeft' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (c 0 n - R n),
      ∀ t : CI, dist ((w n).map (s, t)) (chords 0 t) < ε := by
    simpa only [hOut] using hLeft
  have hRight' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (c (Fin.last N) n + R n),
      ∀ t : CI, dist ((w n).map (s, t)) (chords (Fin.last (N + 1)) t) < ε := by
    simpa only [hIn] using hRight
  have hq := eventually_exists_finite_physical_sewn_clocks (fun n ↦ (w n).map) chords
    (fun i ↦ (u i).map) (fun i ↦ (u i).atOutput) (fun i ↦ (u i).atInput)
    c R hR hRtop hGap hBody hLeft' hRight' hInner ε hε
  filter_upwards [hq] with n hn
  obtain ⟨q, hq⟩ := hn
  simp only [continuation_polygonClass_eq_signedSquareClass]
  exact hClass (w n).map (hwK n) (w n).atLower (w n).atUpper chords
    (fun t ↦ (w n).atOutput t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hOut.symm))
    (fun t ↦ (w n).atInput t |>.trans (congrArg (fun x : C(CI, M) ↦ x t) hIn.symm))
    (fun i ↦ (u i).map) huK (fun i ↦ (u i).atLower) (fun i ↦ (u i).atUpper)
    (fun i ↦ (u i).atOutput) (fun i ↦ (u i).atInput) _
    (finiteProfileSeams_zero _) (finiteProfileSeams_last _) q hq

end Native

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_pos_signedClass_eq_sum_of_confined_sewn_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_pos_signedClass_eq_sum_of_confined_sewn_clocks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.continuation_eventually_polygonClass_eq_sum_of_confined_sewn_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.continuation_eventually_polygonClass_eq_sum_of_confined_sewn_clocks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.eventually_exists_finite_physical_sewn_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.eventually_exists_finite_physical_sewn_clocks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.continuation_eventually_polygonClass_eq_sum_of_finite_physical_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.continuation_eventually_polygonClass_eq_sum_of_finite_physical_necks
