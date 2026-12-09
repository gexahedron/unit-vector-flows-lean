module

public import JainFirst.Floer.NativeStripSelectedProfiles
public import JainFirst.NativeStripProfileCore
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeStripShiftMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip
import Mathlib.Order.Filter.Finite

/-!
# Physical moving cuts on the actual selected native profiles

The same diagonal subsequence controls the real body maps, end slices,
retained original densities and locally small mass on all complementary gaps.
No external chord matching or total energy identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}


local notation "Point" => ContinuousMap.const ChordInterval

/-- The full original moving-frame slice near an extracted level converges
uniformly at every fixed unpunctured cut, including both labelled endpoints. -/
theorem NativeSelectedStripProfile.tendsto_straightened_fixed_slice
    {hω : form.IsSymplectic} {e : M → W}
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : NativeSelectedStripProfile hω e u c χ) (s : ℝ)
    (hs : ∀ z ∈ p.concentration, z.re ≠ s) :
    Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (s + c n)) atTop
      (𝓝 ((chordFlowStraightenedStrip hω p.strip).slice s)) := by
  let j (t : ChordInterval) := (s : ℂ) + (t : ℝ) • Complex.I
  have hj : Continuous j := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hjRe (t : ChordInterval) : (j t).re = s := by simp [j, Complex.real_smul]
  have hjIm (t : ChordInterval) : (j t).im = (t : ℝ) := by simp [j, Complex.real_smul]
  let Z : Finset ℂ := p.concentration
  have hsub : MapsTo j univ (complexStrip \ (Z : Set ℂ)) := by
    intro t _
    change (j t).im ∈ Icc 0 1 ∧ j t ∉ Z
    refine ⟨by simpa only [hjIm] using t.property, fun h ↦ hs (j t) h (hjRe t)⟩
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).1
    (p.straightened_convergence.comp j hsub hj.continuousOn)
  let A := chordFlowStraightenedData P hω
  have hread {a b : HamiltonianChord A L₀ (chordFlow P 0 1 ⁻¹' L₁)}
      (v : Strip A a b)
      (t : ChordInterval) : v.complexMap (j t) = v.slice s t := by
    have hJ : Complex.equivRealProdCLM (j t) = (s, (t : ℝ)) :=
      Prod.ext (hjRe t) (hjIm t)
    change stripMap v.map (Complex.equivRealProdCLM (j t)) = v.map (stripParameter s, t)
    rw [hJ]
    change v.map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hshift (n : ℕ) (t : ChordInterval) :
      (chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))).slice s t =
        (chordFlowStraightenedStrip hω (u n)).slice (s + c n) t := by
    have h := congrFun (stripMap_shift (u n) (c n)) (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change ((u n).longitudinalShift (c n)).map (stripParameter s, chordParameter (t : ℝ)) =
      (u n).map (stripParameter (s + c n), chordParameter ((t : ℝ) + 0)) at h
    rw [add_zero, ht] at h
    exact congrArg (chordFlow P (t : ℝ) 0) h
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε] with n hn
  apply (ContinuousMap.dist_lt_iff hε).2
  intro t
  have he := hn t (mem_univ t)
  simp only [Function.comp_apply] at he
  rw [hread, hread, hshift] at he
  rw [dist_comm]
  exact he


/-- With no concentration, every actual compact closed body converges
uniformly, in the original coordinates and including both boundary sides. -/
theorem NativeSelectedStripProfile.eventually_physical_body_close
    {hω : form.IsSymplectic} {e : M → W}
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : NativeSelectedStripProfile hω e u c χ) (hZ : p.concentration = ∅)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, ∀ t : ChordInterval,
      dist ((u n).slice (s + c n) t) (p.strip.slice s t) < ε := by
  let j (st : ℝ × ChordInterval) := (st.1 : ℂ) + (st.2 : ℝ) • Complex.I
  have hj : Continuous j := (Complex.continuous_ofReal.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
  let S := Icc (-R) R ×ˢ (univ : Set ChordInterval)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hmap : MapsTo j S (complexStrip \ ↑p.concentration) := by
    rw [hZ, Finset.coe_empty, sdiff_empty]
    intro z _
    change (j z).im ∈ Icc (0 : ℝ) 1
    have hJ : (j z).im = (z.2 : ℝ) := by simp [j]
    rw [hJ]
    exact z.2.property
  have hconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1
    (p.convergence.comp j hmap hj.continuousOn)
  have hread {x y : HamiltonianChord P L₀ L₁} (v : Strip P x y) (s : ℝ) (t : ChordInterval) :
      v.complexMap (j (s, t)) = v.slice s t := by
    have hJ : Complex.equivRealProdCLM (j (s, t)) = (s, (t : ℝ)) := by
      change ((j (s, t)).re, (j (s, t)).im) = _
      ext <;> simp [j]
    change stripMap v.map (Complex.equivRealProdCLM (j (s, t))) = v.map (stripParameter s, t)
    rw [hJ]
    change v.map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hshift (n : ℕ) (s : ℝ) (t : ChordInterval) :
      ((u n).longitudinalShift (c n)).slice s t = (u n).slice (s + c n) t := by
    have h := congrFun (stripMap_shift (u n) (c n)) (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change ((u n).longitudinalShift (c n)).map (stripParameter s, chordParameter (t : ℝ)) =
      (u n).map (stripParameter (s + c n), chordParameter ((t : ℝ) + 0)) at h
    rw [add_zero, ht] at h
    exact h
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv ε hε] with n hn s hs t
  have h := hn (s, t) (show (s, t) ∈ S from ⟨hs, mem_univ t⟩)
  simp only [Function.comp_apply] at h
  rw [hread, hread, hshift, dist_comm] at h
  exact h

/-- A common diagonal sequence lets the two cuts on every actual profile
escape to its genuine ends. The gaps between these closed level windows
remain disjoint, with uniformly vanishing original radius-two local mass.
The same cuts and subsequence recover the filled level energy on the body
outside shrinking balls at its actual concentration points. -/
theorem exists_nativeStrip_selected_movingCuts
    {hω : form.IsSymplectic} {e : M → W}
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output}
    {N : ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, NativeSelectedStripProfile hω e u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε) :
    ∃ (σ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono σ ∧ (∀ n, 0 < R n) ∧
      Tendsto R atTop atTop ∧
      (∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n) ∧
      (∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c i (σ n) - R n)) atTop
        (𝓝 (Point ((p i).output.val chordStart)))) ∧
      (∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c i (σ n) + R n)) atTop
        (𝓝 (Point ((p i).input.val chordStart)))) ∧
      (∀ i, (p i).concentration = ∅ → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
          dist ((u (σ n)).slice (s + c i (σ n)) t) ((p i).strip.slice s t) < ε) ∧
      (∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n ↦ ∫ z in affineFootprint (c i (σ n) : ℂ) 1
          (stripProfileCore (p i).concentration (R n) (r n)), (u (σ n)).complexDensity z)
          atTop (𝓝 (p i).strip.energy)) ∧
        ∀ i z, z ∈ (p i).concentration → ∀ n, χ ≤
          ∫ w in affineFootprint (c i (σ n) : ℂ) 1 (ball z (r n) ∩ complexStrip),
            (u (σ n)).complexDensity w) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∀ i, R n ≤ |s - c i (σ n)|) → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  classical
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have ha₀ : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hRadii (k : ℕ) : ∃ R > (0 : ℝ), (k : ℝ) ≤ R ∧
      (∀ i z, z ∈ (p i).concentration → |z.re| < R) ∧
      (∀ i, dist ((chordFlowStraightenedStrip hω (p i).strip).slice (-R)) (Point ((p i).output.val chordStart)) < a k / 2) ∧
      (∀ i, dist ((chordFlowStraightenedStrip hω (p i).strip).slice R) (Point ((p i).input.val chordStart)) < a k / 2) ∧
      (∀ᶠ n in atTop, ∀ s : ℝ, (∀ i, R ≤ |s - c i n|) →
        (u n).longitudinalWindowMass s 2 < a k) := by
    obtain ⟨r, hr, hLoc⟩ := hSmall (a k) (ha k)
    have hZ : ∀ᶠ R : ℝ in atTop, ∀ i z, z ∈ (p i).concentration → |z.re| < R :=
      eventually_all.2 fun i ↦ (eventually_all_finset (p i).concentration).2
        (fun z _ ↦ eventually_gt_atTop |z.re|)
    have hInput : ∀ᶠ R : ℝ in atTop, ∀ i,
        dist ((chordFlowStraightenedStrip hω (p i).strip).slice R) (Point ((p i).input.val chordStart)) < a k / 2 := by
      refine eventually_all.2 fun i ↦ ?_
      have he : (chordFlowStraightenedChord hω (p i).input).val = Point ((p i).input.val chordStart) :=
        ContinuousMap.ext fun t ↦ chordFlowStraightenedChord_apply hω (p i).input t
      rw [← he]
      exact Metric.tendsto_nhds.1 (chordFlowStraightenedStrip hω (p i).strip).tendsto_slice_atInput (a k / 2) (half_pos (ha k))
    have hOutput : ∀ᶠ R : ℝ in atTop, ∀ i,
        dist ((chordFlowStraightenedStrip hω (p i).strip).slice (-R)) (Point ((p i).output.val chordStart)) < a k / 2 := by
      refine eventually_all.2 fun i ↦ ?_
      have he : (chordFlowStraightenedChord hω (p i).output).val = Point ((p i).output.val chordStart) :=
        ContinuousMap.ext fun t ↦ chordFlowStraightenedChord_apply hω (p i).output t
      rw [← he]
      exact tendsto_neg_atTop_atBot.eventually
        (Metric.tendsto_nhds.1 (chordFlowStraightenedStrip hω (p i).strip).tendsto_slice_atOutput (a k / 2) (half_pos (ha k)))
    obtain ⟨R, hRk, hRr, hRZ, hRout, hRin⟩ := ((eventually_ge_atTop (k : ℝ)).and
      ((eventually_ge_atTop r).and (hZ.and (hOutput.and hInput)))).exists
    exact ⟨R, hr.trans_le hRr, hRk, hRZ, hRout, hRin,
      hLoc.mono fun n hn s hs ↦ hn s (fun i ↦ hRr.trans (hs i))⟩
  choose R hR hRk hZ hROut hRIn hLoc using hRadii
  let K (k : ℕ) (i : Fin N) := stripProfileCore (p i).concentration (R k) (a k)
  let orig (k : ℕ) (i : Fin N) (n : ℕ) :=
    ∫ z in affineFootprint (c i n : ℂ) 1 (K k i), (u n).complexDensity z
  let level (k : ℕ) (i : Fin N) := ∫ z in K k i, (p i).strip.complexDensity z
  have hAt (k : ℕ) : ∀ᶠ n in atTop,
      (∀ i j, i < j → c i n + R k < c j n - R k) ∧
      (∀ i, dist ((chordFlowStraightenedStrip hω (u n)).slice (c i n - R k)) (Point ((p i).output.val chordStart)) < a k) ∧
      (∀ i, dist ((chordFlowStraightenedStrip hω (u n)).slice (c i n + R k)) (Point ((p i).input.val chordStart)) < a k) ∧
      (∀ s : ℝ, (∀ i, R k ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < a k) ∧
      (∀ i, (p i).concentration = ∅ → ∀ s ∈ Icc (-R k) (R k), ∀ t : ChordInterval,
        dist ((u n).slice (s + c i n) t) ((p i).strip.slice s t) < a k) ∧
      (∀ i, dist (orig k i n) (level k i) < a k) ∧
      ∀ i z, z ∈ (p i).concentration → χ ≤
        ∫ w in affineFootprint (c i n : ℂ) 1 (ball z (a k) ∩ complexStrip), (u n).complexDensity w := by
    have hob (i : Fin N) : ∀ᶠ n in atTop,
        dist ((chordFlowStraightenedStrip hω (u n)).slice (c i n - R k)) (Point ((p i).output.val chordStart)) < a k := by
      have hAvoid (z : ℂ) (hz : z ∈ (p i).concentration) : z.re ≠ -R k := by
        have hh := (abs_lt.1 (hZ k i z hz)).1
        exact hh.ne'
      have h := (p i).tendsto_straightened_fixed_slice (-R k) hAvoid
      filter_upwards [Metric.tendsto_nhds.1 h (a k / 2) (half_pos (ha k))] with n hn
      rw [show c i n - R k = -R k + c i n by ring]
      refine (dist_triangle _ ((chordFlowStraightenedStrip hω (p i).strip).slice (-R k)) _).trans_lt ?_
      linarith only [hn, hROut k i]
    have hib (i : Fin N) : ∀ᶠ n in atTop,
        dist ((chordFlowStraightenedStrip hω (u n)).slice (c i n + R k)) (Point ((p i).input.val chordStart)) < a k := by
      have hAvoid (z : ℂ) (hz : z ∈ (p i).concentration) : z.re ≠ R k :=
        (abs_lt.1 (hZ k i z hz)).2.ne
      have h := (p i).tendsto_straightened_fixed_slice (R k) hAvoid
      filter_upwards [Metric.tendsto_nhds.1 h (a k / 2) (half_pos (ha k))] with n hn
      rw [add_comm (c i n) (R k)]
      refine (dist_triangle _ ((chordFlowStraightenedStrip hω (p i).strip).slice (R k)) _).trans_lt ?_
      linarith only [hn, hRIn k i]
    have hSep : ∀ᶠ n in atTop, ∀ i j, i < j → c i n + R k < c j n - R k := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      by_cases hij : i < j
      · exact ((hOrder i j hij).eventually (eventually_gt_atTop (2 * R k))).mono
          (fun n hn _ ↦ by linarith only [hn])
      exact Eventually.of_forall fun _ hn ↦ (hij hn).elim
    have hE : ∀ᶠ n in atTop, ∀ i, dist (orig k i n) (level k i) < a k := by
      refine eventually_all.2 fun i ↦ ?_
      have h := (p i).compact_mass (K k i) (isCompact_stripProfileCore _ _ _)
        (stripProfileCore_subset_punctured (ha k))
      exact Metric.tendsto_nhds.1 h (a k) (ha k)
    have hB : ∀ᶠ n in atTop, ∀ i z, z ∈ (p i).concentration → χ ≤
        ∫ w in affineFootprint (c i n : ℂ) 1 (ball z (a k) ∩ complexStrip), (u n).complexDensity w :=
      eventually_all.2 fun i ↦ (eventually_all_finset (p i).concentration).2
        (fun z hz ↦ (p i).concentration_mass z hz (a k) (ha k))
    have hBody : ∀ᶠ n in atTop, ∀ i, (p i).concentration = ∅ → ∀ s ∈ Icc (-R k) (R k),
        ∀ t : ChordInterval, dist ((u n).slice (s + c i n) t) ((p i).strip.slice s t) < a k := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases h : (p i).concentration = ∅
      · exact ((p i).eventually_physical_body_close h (R k) (a k) (ha k)).mono fun _ hn _ ↦ hn
      · exact Eventually.of_forall fun _ h' ↦ (h h').elim
    exact hSep.and ((eventually_all.2 hob).and ((eventually_all.2 hib).and
      ((hLoc k).and (hBody.and (hE.and hB)))))
  choose T hT using fun k ↦ eventually_atTop.1 (hAt k)
  let σ : ℕ → ℕ := Nat.rec (T 0) (fun k n ↦ max (T (k + 1)) (n + 1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_right _ _)
  have hσT (k : ℕ) : T k ≤ σ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hRlarge : Tendsto R atTop atTop := tendsto_atTop_mono hRk tendsto_natCast_atTop_atTop
  refine ⟨σ, R, hσ, hR, hRlarge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j h n ↦ (hT n (σ n) (hσT n)).1 i j h
  · intro i
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn
    exact ((hT n (σ n) (hσT n)).2.1 i).trans hn
  · intro i
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn
    exact ((hT n (σ n) (hσT n)).2.2.1 i).trans hn
  · intro i hZ ε hε
    filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn s hs t
    exact ((hT n (σ n) (hσT n)).2.2.2.2.1 i hZ s hs t).trans hn
  · refine ⟨a, ha, ha₀, ?_, ?_⟩
    · intro i
      have hE : Tendsto (fun n ↦ level n i) atTop (𝓝 (p i).strip.energy) :=
        tendsto_stripProfileCore_energy (p i).strip (p i).concentration hRlarge ha₀
      change Tendsto (fun n ↦ orig n i (σ n)) atTop (𝓝 (p i).strip.energy)
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [ha₀.eventually (gt_mem_nhds (half_pos hε)),
        Metric.tendsto_nhds.1 hE (ε / 2) (half_pos hε)] with n haLim hlevel
      have hOrig := (hT n (σ n) (hσT n)).2.2.2.2.2.1 i
      exact (dist_triangle _ (level n i) _).trans_lt (by linarith only [haLim, hlevel, hOrig])
    exact fun i z hz n ↦ (hT n (σ n) (hσT n)).2.2.2.2.2.2 i z hz
  intro ε hε
  filter_upwards [ha₀.eventually (gt_mem_nhds hε)] with n hn s hs
  exact ((hT n (σ n) (hσT n)).2.2.2.1 s hs).trans hn

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [BoundarylessManifold I M] in
/-- Every center in a gap between consecutive thick windows is outside the
chosen radius of every level. This converts the selected residual-mass bound
into the local hypothesis of the actual native no-neck theorem. -/
theorem nativeStrip_local_mass_between_selected_cuts
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output}
    {N : ℕ} {c : Fin N → ℕ → ℝ}
    (σ : ℕ → ℕ) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hOrder : ∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R n ≤ |s - c i (σ n)|) → (u (σ n)).longitudinalWindowMass s 2 < ε)
    (i j : Fin N) (hNext : j.val = i.val + 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (c i (σ n) + R n) (c j (σ n) - R n),
      (u (σ n)).longitudinalWindowMass s 2 < ε := by
  have hMono (n : ℕ) : Monotone (fun k : Fin N ↦ c k (σ n)) := by
    intro k l hkl
    rcases hkl.lt_or_eq with hk | rfl
    · have hh := hOrder k l hk n
      exact le_of_lt (by linarith only [hh, hR n])
    exact le_rfl
  intro ε hε
  filter_upwards [hSmall ε hε] with n hn s hs
  apply hn s
  intro k
  have hkl : k ≤ i ∨ j ≤ k := by
    change k.val ≤ i.val ∨ j.val ≤ k.val
    omega
  rcases hkl with hk | hk
  · have h := hMono n hk
    exact (by linarith only [h, hs.1] : R n ≤ s - c k (σ n)).trans (le_abs_self _)
  have h := hMono n hk
  exact (by linarith only [h, hs.2] : R n ≤ -(s - c k (σ n))).trans (neg_le_abs _)


end JainFirst.Floer.V4
