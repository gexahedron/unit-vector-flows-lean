module

public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedProfiles
public import JainFirst.NativeStripProfileCore
public import JainFirst.StripEndConvergence
public import JainFirst.StripLevelsMatching
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.NativeStripShiftMass
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip
import Mathlib.Order.Filter.Finite

/-!
# Moving cuts on confined selected profiles and exterior cuts, zero Hamiltonian

Package P8 (first file) of `research/agents/cross_block_bubbles/compactness/PLAN.md`. Zero-Hamiltonian copies of

* `NativeSelectedStripProfile.tendsto_straightened_fixed_slice`, `NativeSelectedStripProfile.eventually_physical_body_close`
  and `exists_nativeStrip_selected_movingCuts` (Floer/NativeStripSelectedCuts:43, 95, 145), on the profile structure
  `ConfinedSelectedStripProfile` of `Interfaces.lean`;
* `exists_hamiltonianStrip_exterior_cuts` (NativeStripExteriorCuts:32).

Changes against the base proofs: for zero Hamiltonian the moving frame is the identity, so the straightened strips
`chordFlowStraightenedStrip hω (u n)` are the actual strips `u n` and their slices are the plain slices; the
straightened end chords are replaced by the constancy of zero-Hamiltonian chords
(`Native.Gluing.chord_constant_of_zeroHamiltonian`, in place of `chordFlowStraightenedChord_apply`), and the
straightened convergence field of the base profile structure by the plain `convergence` field. The only compact sets
used are in the source (`[0,1]`, `Icc (-R) R ×ˢ [0,1]`); no compactness of the target is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option linter.unusedSectionVars false

local notation "Point" => ContinuousMap.const ChordInterval
local notation "T" => Icc (0 : ℝ) 1

/-! ### Exterior cuts -/

section Exterior

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- **Exterior cuts, zero Hamiltonian.** Copy of `exists_hamiltonianStrip_exterior_cuts` (NativeStripExteriorCuts:32)
with plain slices: for arbitrary provisional exterior cuts, choose farther finite cuts whose slices tend to the
actual (constant) external chords and whose discarded original tail energies tend to zero. -/
theorem exists_hamiltonianStrip_exterior_cuts_confined
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (u : ℕ → Strip P input output) (a b : ℕ → ℝ) :
    ∃ l r : ℕ → ℝ, (∀ n, l n < a n ∧ b n < r n) ∧
      Tendsto (fun n ↦ (u n).slice (l n)) atTop (𝓝 (Point (output.val chordStart))) ∧
      Tendsto (fun n ↦ (u n).slice (r n)) atTop (𝓝 (Point (input.val chordStart))) ∧
      Tendsto (fun n ↦ ∫ z in Iic (l n) ×ˢ T, stripDensity P (u n).map z) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ z in Ici (r n) ×ˢ T, stripDensity P (u n).map z) atTop (𝓝 0) := by
  let q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq₀ : Tendsto q atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let g₀ := Point (output.val chordStart)
  let g₁ := Point (input.val chordStart)
  have hInput (n : ℕ) : Tendsto (u n).slice atTop (𝓝 g₁) := by
    have hg : input.val = g₁ :=
      ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH input t
    rw [← hg]
    exact (u n).tendsto_slice_atInput
  have hOutput (n : ℕ) : Tendsto (u n).slice atBot (𝓝 g₀) := by
    have hg : output.val = g₀ :=
      ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH output t
    rw [← hg]
    exact (u n).tendsto_slice_atOutput
  have hIntegrable (n : ℕ) : IntegrableOn (stripDensity P (u n).map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact (u n).finiteEnergy
  have hL (n : ℕ) : ∃ s < a n, dist ((u n).slice s) g₀ < q n ∧
      dist (∫ z in Iic s ×ˢ T, stripDensity P (u n).map z) 0 < q n :=
    ((eventually_lt_atBot (a n)).and ((Metric.tendsto_nhds.1 (hOutput n) (q n) (hq n)).and
      (Metric.tendsto_nhds.1 (tendsto_stripTailIntegrals_zero (hIntegrable n)).2 (q n) (hq n)))).exists
  have hR (n : ℕ) : ∃ s > b n, dist ((u n).slice s) g₁ < q n ∧
      dist (∫ z in Ici s ×ˢ T, stripDensity P (u n).map z) 0 < q n :=
    ((eventually_gt_atTop (b n)).and ((Metric.tendsto_nhds.1 (hInput n) (q n) (hq n)).and
      (Metric.tendsto_nhds.1 (tendsto_stripTailIntegrals_zero (hIntegrable n)).1 (q n) (hq n)))).exists
  choose l hl hlg hlE using hL
  choose r hr hrg hrE using hR
  refine ⟨l, r, fun n ↦ ⟨hl n, hr n⟩, ?_, ?_, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hlg n).trans hn
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hrg n).trans hn
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hlE n).trans hn
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hrE n).trans hn

end Exterior

/-! ### Moving cuts on the selected profiles -/

section MovingCuts

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- Copy of `NativeSelectedStripProfile.tendsto_straightened_fixed_slice` (Floer/NativeStripSelectedCuts:43) with
plain slices: the full original slice near a confined selected level converges uniformly at every fixed unpunctured
cut, including both labelled endpoints. -/
theorem ConfinedSelectedStripProfile.tendsto_fixed_slice {e : M → W}
    {input output : HamiltonianChord P L₀ L₁} {u : ℕ → Strip P input output}
    {c : ℕ → ℝ} {χ : ℝ} (p : ConfinedSelectedStripProfile e u c χ) (s : ℝ)
    (hs : ∀ z ∈ p.concentration, z.re ≠ s) :
    Tendsto (fun n ↦ (u n).slice (s + c n)) atTop (𝓝 (p.strip.slice s)) := by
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
    (p.convergence.comp j hsub hj.continuousOn)
  have hread {a b : HamiltonianChord P L₀ L₁} (v : Strip P a b)
      (t : ChordInterval) : v.complexMap (j t) = v.slice s t := by
    have hJ : Complex.equivRealProdCLM (j t) = (s, (t : ℝ)) :=
      Prod.ext (hjRe t) (hjIm t)
    change stripMap v.map (Complex.equivRealProdCLM (j t)) = v.map (stripParameter s, t)
    rw [hJ]
    change v.map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hshift (n : ℕ) (t : ChordInterval) :
      ((u n).longitudinalShift (c n)).slice s t = (u n).slice (s + c n) t := by
    have h := congrFun (stripMap_shift (u n) (c n)) (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change ((u n).longitudinalShift (c n)).map (stripParameter s, chordParameter (t : ℝ)) =
      (u n).map (stripParameter (s + c n), chordParameter ((t : ℝ) + 0)) at h
    rw [add_zero, ht] at h
    exact h
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε] with n hn
  apply (ContinuousMap.dist_lt_iff hε).2
  intro t
  have hnt := hn t (mem_univ t)
  simp only [Function.comp_apply] at hnt
  rw [hread, hread, hshift] at hnt
  rw [dist_comm]
  exact hnt

/-- Copy of `NativeSelectedStripProfile.eventually_physical_body_close` (Floer/NativeStripSelectedCuts:95): with no
concentration, every actual compact closed body converges uniformly, in the original coordinates and including both
boundary sides. -/
theorem ConfinedSelectedStripProfile.eventually_physical_body_close {e : M → W}
    {input output : HamiltonianChord P L₀ L₁} {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile e u c χ) (hZ : p.concentration = ∅)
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

/-- **Moving cuts, zero Hamiltonian.** Copy of `exists_nativeStrip_selected_movingCuts`
(Floer/NativeStripSelectedCuts:145) on confined selected profiles, with plain slices: a common diagonal sequence lets
the two cuts on every actual profile escape to its genuine ends. The gaps between these closed level windows remain
disjoint, with uniformly vanishing original radius-two local mass. The same cuts and subsequence recover the filled
level energy on the body outside shrinking balls at its actual concentration points. -/
theorem exists_nativeStrip_selected_movingCuts_confined
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {e : M → W}
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output}
    {N : ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ConfinedSelectedStripProfile e u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε) :
    ∃ (σ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono σ ∧ (∀ n, 0 < R n) ∧
      Tendsto R atTop atTop ∧
      (∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n) ∧
      (∀ i, Tendsto (fun n ↦ (u (σ n)).slice (c i (σ n) - R n)) atTop
        (𝓝 (Point ((p i).output.val chordStart)))) ∧
      (∀ i, Tendsto (fun n ↦ (u (σ n)).slice (c i (σ n) + R n)) atTop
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
      (∀ i, dist ((p i).strip.slice (-R)) (Point ((p i).output.val chordStart)) < a k / 2) ∧
      (∀ i, dist ((p i).strip.slice R) (Point ((p i).input.val chordStart)) < a k / 2) ∧
      (∀ᶠ n in atTop, ∀ s : ℝ, (∀ i, R ≤ |s - c i n|) →
        (u n).longitudinalWindowMass s 2 < a k) := by
    obtain ⟨r, hr, hLoc⟩ := hSmall (a k) (ha k)
    have hZ : ∀ᶠ R : ℝ in atTop, ∀ i z, z ∈ (p i).concentration → |z.re| < R :=
      eventually_all.2 fun i ↦ (eventually_all_finset (p i).concentration).2
        (fun z _ ↦ eventually_gt_atTop |z.re|)
    have hInput : ∀ᶠ R : ℝ in atTop, ∀ i,
        dist ((p i).strip.slice R) (Point ((p i).input.val chordStart)) < a k / 2 := by
      refine eventually_all.2 fun i ↦ ?_
      have hc : (p i).input.val = Point ((p i).input.val chordStart) :=
        ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH (p i).input t
      rw [← hc]
      exact Metric.tendsto_nhds.1 (p i).strip.tendsto_slice_atInput (a k / 2) (half_pos (ha k))
    have hOutput : ∀ᶠ R : ℝ in atTop, ∀ i,
        dist ((p i).strip.slice (-R)) (Point ((p i).output.val chordStart)) < a k / 2 := by
      refine eventually_all.2 fun i ↦ ?_
      have hc : (p i).output.val = Point ((p i).output.val chordStart) :=
        ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH (p i).output t
      rw [← hc]
      exact tendsto_neg_atTop_atBot.eventually
        (Metric.tendsto_nhds.1 (p i).strip.tendsto_slice_atOutput (a k / 2) (half_pos (ha k)))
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
      (∀ i, dist ((u n).slice (c i n - R k)) (Point ((p i).output.val chordStart)) < a k) ∧
      (∀ i, dist ((u n).slice (c i n + R k)) (Point ((p i).input.val chordStart)) < a k) ∧
      (∀ s : ℝ, (∀ i, R k ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < a k) ∧
      (∀ i, (p i).concentration = ∅ → ∀ s ∈ Icc (-R k) (R k), ∀ t : ChordInterval,
        dist ((u n).slice (s + c i n) t) ((p i).strip.slice s t) < a k) ∧
      (∀ i, dist (orig k i n) (level k i) < a k) ∧
      ∀ i z, z ∈ (p i).concentration → χ ≤
        ∫ w in affineFootprint (c i n : ℂ) 1 (ball z (a k) ∩ complexStrip), (u n).complexDensity w := by
    have hob (i : Fin N) : ∀ᶠ n in atTop,
        dist ((u n).slice (c i n - R k)) (Point ((p i).output.val chordStart)) < a k := by
      have hAvoid (z : ℂ) (hz : z ∈ (p i).concentration) : z.re ≠ -R k := by
        have hh := (abs_lt.1 (hZ k i z hz)).1
        exact hh.ne'
      have h := (p i).tendsto_fixed_slice (-R k) hAvoid
      filter_upwards [Metric.tendsto_nhds.1 h (a k / 2) (half_pos (ha k))] with n hn
      rw [show c i n - R k = -R k + c i n by ring]
      refine (dist_triangle _ ((p i).strip.slice (-R k)) _).trans_lt ?_
      linarith only [hn, hROut k i]
    have hib (i : Fin N) : ∀ᶠ n in atTop,
        dist ((u n).slice (c i n + R k)) (Point ((p i).input.val chordStart)) < a k := by
      have hAvoid (z : ℂ) (hz : z ∈ (p i).concentration) : z.re ≠ R k :=
        (abs_lt.1 (hZ k i z hz)).2.ne
      have h := (p i).tendsto_fixed_slice (R k) hAvoid
      filter_upwards [Metric.tendsto_nhds.1 h (a k / 2) (half_pos (ha k))] with n hn
      rw [add_comm (c i n) (R k)]
      refine (dist_triangle _ ((p i).strip.slice (R k)) _).trans_lt ?_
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
  choose Tk hT using fun k ↦ eventually_atTop.1 (hAt k)
  let σ : ℕ → ℕ := Nat.rec (Tk 0) (fun k n ↦ max (Tk (k + 1)) (n + 1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_right _ _)
  have hσT (k : ℕ) : Tk k ≤ σ k := by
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

end MovingCuts

end JainFirst.Unconditional.CrossBlock.Confined
