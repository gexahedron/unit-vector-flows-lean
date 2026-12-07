module

public import JainFirst.Pairwise.NativeCylindricalBrokenClasses

/-!
# Physical cuts for the prescribed geometric broken strips

The fixed levels here are the original prescribed strips.  Compact-window
convergence and vanishing complementary local mass give growing physical
cuts, including convergence of their complete right-hand slices.  The
confined whole-neck theorem then supplies the compact-image relative
homotopy and its exact original integral class identity.

No selected-profile record, concentration assertion, equality of classes,
or parametrized convergence carrying a class premise is used.  The next
module derives the residual-mass hypothesis from the actual index-two
profile extraction at the prescribed centers.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open JainFirst.Pairwise.NativeCylindricalBroken

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

section MovingCuts

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- Compact convergence after the prescribed original translations gives
uniform physical body control, including both labelled boundary sides. -/
theorem physical_body_close_of_shiftedCompactLimit
    {input output input' output' : HamiltonianChord P L₀ L₁}
    (w : ℕ → Strip P input output) (u : Strip P input' output') (c : ℕ → ℝ)
    (hWin : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n, 0)))
        (stripMap u.map) atTop K)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, ∀ t : ChordInterval,
      dist ((w n).slice (s + c n) t) (u.slice s t) < ε := by
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ closedStrip := fun _ hz ↦ hz.2
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hWin K hK hKS) ε hε] with n hn s hs t
  have h := hn (s, (t : ℝ)) ⟨hs, t.property⟩
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  change dist (u.map (stripParameter s, chordParameter (t : ℝ)))
    ((w n).map (stripParameter (s + c n), chordParameter ((t : ℝ) + 0))) < ε at h
  rw [add_zero, ht, dist_comm] at h
  exact h

/-- A diagonal choice of radii and a further subsequence produces physical
cuts for fixed prescribed levels.  Only their compact-window convergence,
their genuine asymptotic chords and the residual local mass are needed. -/
theorem exists_prescribed_movingCuts
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {input output : HamiltonianChord P L₀ L₁}
    {w : ℕ → Strip P input output} {N : ℕ}
    {inputs outputs : Fin N → HamiltonianChord P L₀ L₁}
    (u : ∀ i, Strip P (inputs i) (outputs i)) (c : Fin N → ℕ → ℝ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hBody : ∀ i R ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-R) R, ∀ t : ChordInterval,
        dist ((w n).slice (s + c i n) t) ((u i).slice s t) < ε)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε) :
    ∃ (σ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono σ ∧ (∀ n, 0 < R n) ∧
      Tendsto R atTop atTop ∧
      (∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n) ∧
      (∀ i, Tendsto (fun n ↦ (w (σ n)).slice (c i (σ n) + R n)) atTop
        (𝓝 (ContinuousMap.const ChordInterval ((inputs i).val chordStart)))) ∧
      (∀ i ε, 0 < ε → ∀ᶠ n in atTop,
        ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
          dist ((w (σ n)).slice (s + c i (σ n)) t) ((u i).slice s t) < ε) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∀ i, R n ≤ |s - c i (σ n)|) → (w (σ n)).longitudinalWindowMass s 2 < ε := by
  classical
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have ha₀ : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hRadii (k : ℕ) : ∃ R > (0 : ℝ), (k : ℝ) ≤ R ∧
      (∀ i, dist ((u i).slice R)
        (ContinuousMap.const ChordInterval ((inputs i).val chordStart)) < a k / 2) ∧
      (∀ᶠ n in atTop, ∀ s : ℝ, (∀ i, R ≤ |s - c i n|) →
        (w n).longitudinalWindowMass s 2 < a k) := by
    obtain ⟨r, hr, hLoc⟩ := hSmall (a k) (ha k)
    have hInput : ∀ᶠ R : ℝ in atTop, ∀ i, dist ((u i).slice R)
        (ContinuousMap.const ChordInterval ((inputs i).val chordStart)) < a k / 2 := by
      refine eventually_all.2 fun i ↦ ?_
      have hc : (inputs i).val = ContinuousMap.const ChordInterval ((inputs i).val chordStart) :=
        ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH (inputs i) t
      rw [← hc]
      exact Metric.tendsto_nhds.1 (u i).tendsto_slice_atInput (a k / 2) (half_pos (ha k))
    obtain ⟨R, hRk, hRr, hRin⟩ := ((eventually_ge_atTop (k : ℝ)).and
      ((eventually_ge_atTop r).and hInput)).exists
    exact ⟨R, hr.trans_le hRr, hRk, hRin,
      hLoc.mono fun n hn s hs ↦ hn s (fun i ↦ hRr.trans (hs i))⟩
  choose R hR hRk hRIn hLoc using hRadii
  have hAt (k : ℕ) : ∀ᶠ n in atTop,
      (∀ i j, i < j → c i n + R k < c j n - R k) ∧
      (∀ i, dist ((w n).slice (c i n + R k))
        (ContinuousMap.const ChordInterval ((inputs i).val chordStart)) < a k) ∧
      (∀ i, ∀ s ∈ Icc (-R k) (R k), ∀ t : ChordInterval,
        dist ((w n).slice (s + c i n) t) ((u i).slice s t) < a k) ∧
      ∀ s : ℝ, (∀ i, R k ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < a k := by
    have hSep : ∀ᶠ n in atTop, ∀ i j, i < j → c i n + R k < c j n - R k := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      by_cases hij : i < j
      · exact ((hOrder i j hij).eventually (eventually_gt_atTop (2 * R k))).mono
          (fun n hn _ ↦ by linarith only [hn])
      exact Eventually.of_forall fun _ hn ↦ (hij hn).elim
    have hRight (i : Fin N) : ∀ᶠ n in atTop,
        dist ((w n).slice (c i n + R k))
          (ContinuousMap.const ChordInterval ((inputs i).val chordStart)) < a k := by
      filter_upwards [hBody i (R k) (a k / 2) (half_pos (ha k))] with n hn
      have hSlice : dist ((w n).slice (R k + c i n)) ((u i).slice (R k)) < a k / 2 := by
        apply (ContinuousMap.dist_lt_iff (half_pos (ha k))).2
        exact hn (R k) ⟨by linarith only [hR k], le_rfl⟩
      rw [add_comm (c i n) (R k)]
      exact (dist_triangle _ ((u i).slice (R k)) _).trans_lt
        (by linarith only [hSlice, hRIn k i])
    exact hSep.and ((eventually_all.2 hRight).and
      ((eventually_all.2 fun i ↦ hBody i (R k) (a k) (ha k)).and (hLoc k)))
  choose Tk hT using fun k ↦ eventually_atTop.1 (hAt k)
  let σ : ℕ → ℕ := Nat.rec (Tk 0) (fun k n ↦ max (Tk (k + 1)) (n + 1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_right _ _)
  have hσT (k : ℕ) : Tk k ≤ σ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hRlarge : Tendsto R atTop atTop := tendsto_atTop_mono hRk tendsto_natCast_atTop_atTop
  refine ⟨σ, R, hσ, hR, hRlarge, ?_, ?_, ?_, ?_⟩
  · exact fun i j h n ↦ (hT n (σ n) (hσT n)).1 i j h
  · intro i
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn
    exact ((hT n (σ n) (hσT n)).2.1 i).trans hn
  · intro i ε hε
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn s hs t
    exact ((hT n (σ n) (hσT n)).2.2.1 i s hs t).trans hn
  · intro ε hε
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn s hs
    exact ((hT n (σ n) (hσT n)).2.2.2 s hs).trans hn

end MovingCuts

section ClassConservation

variable {E H M W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The original classes of fixed prescribed levels add along a further
subsequence.  Whole physical necks and a compact-image relative homotopy
prove the identity; class conservation is not a premise. -/
theorem exists_prescribed_finite_class_subsequence
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (hwK : ∀ n, range (w n).map ⊆ K)
    {N : ℕ} (chords : Fin (N + 2) → HamiltonianChord P L₀ L₁)
    (hOut : chords 0 = output) (hIn : chords (Fin.last (N + 1)) = input)
    (u : ∀ i : Fin (N + 1), Strip P (chords i.succ) (chords i.castSucc))
    (c : Fin (N + 1) → ℕ → ℝ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hBody : ∀ i R ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-R) R, ∀ t : ChordInterval,
        dist ((w n).slice (s + c i n) t) ((u i).slice s t) < ε)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᶠ n in atTop, (w (σ n)).polygonClass = ∑ i, (u i).polygonClass := by
  obtain ⟨σ, R, hσ, hR, hRtop, hOrd, hRight, hBody', hSmall'⟩ :=
    exists_prescribed_movingCuts hH u c hOrder hBody hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let a (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (N + 1)) (n : ℕ) := center i n + R n
  have hGap (i : Fin N) (n : ℕ) : b i.castSucc n < a i.succ n :=
    hOrd i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · have h' := hOrd i j h n
      change center i n + R n < center j n - R n at h'
      linarith only [h', hR n]
    · rfl
  have hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ a 0 n, (w (σ n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hSmall' ε hε] with n hn s hs
    apply hn s
    intro i
    have hl := hMono n (Fin.zero_le i)
    change s ≤ center 0 n - R n at hs
    exact (by linarith only [hs, hl] : R n ≤ -(s - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ b (Fin.last N) n, (w (σ n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hSmall' ε hε] with n hn s hs
    apply hn s
    intro i
    have hr := hMono n (Fin.le_last i)
    change center (Fin.last N) n + R n ≤ s at hs
    exact (by linarith only [hs, hr] : R n ≤ s - center i n).trans (le_abs_self _)
  have hMassM (i : Fin N) := nativeStrip_local_mass_between_selected_cuts
    σ R hR hOrd hSmall' i.castSucc i.succ rfl
  obtain ⟨hPhysL, hPhysR, hPhysM⟩ := selected_finite_neck_close he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hDisc hK (w ∘ σ) (fun n ↦ hA (σ n))
    (fun n ↦ hwK (σ n)) a b (fun i n ↦ (hGap i n).le)
    hMassL hMassR hMassM (fun i ↦ chords i.succ) hRight
  let K' : Set M := K ∪ ⋃ i, range (u i).map
  have hK' : IsCompact K' := hK.union (isCompact_iUnion fun i ↦
    isCompact_range (u i).map.continuous)
  have hwK' (n : ℕ) : range ((w ∘ σ) n).map ⊆ K' :=
    fun _ hx ↦ Or.inl (hwK (σ n) hx)
  have huK' (i : Fin (N + 1)) : range (u i).map ⊆ K' :=
    fun _ hx ↦ Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  have hClass := Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks_on_compact
    retracts hK' hC₀ hC₁ (w ∘ σ) hwK' chords hOut hIn u huK'
    center R hR hRtop (fun i n ↦ (hGap i n).le) hBody' hPhysL hPhysR hPhysM
  exact ⟨σ, hσ, hClass⟩

end ClassConservation

end JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.physical_body_close_of_shiftedCompactLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.physical_body_close_of_shiftedCompactLimit

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_movingCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_movingCuts

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_finite_class_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_finite_class_subsequence
