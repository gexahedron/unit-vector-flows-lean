module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryBrokenUniqueness
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardBrokenTopology
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseCenterCapture
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryBrokenUniqueness

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Geometric boundary convergence is intrinsic to the actual native
translation quotient. Compare any two choices of representatives on
the same physical exhaustive extraction, with the full middle chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false
set_option Elab.async false


section Representative

local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- Two local limits at bounded relative longitudinal shifts are
translations of the same physical strip, even if they are initially
declared with different complete chords. -/
private theorem map_eq_shift_of_bounded_centres_native
    {i₀ o₀ i₁ o₁ input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (u : Strip A i₀ o₀) (v : Strip A i₁ o₁)
    (a b : ℕ → ℝ) (M : ℝ)
    (hBound : ∀ᶠ n in atTop, |b n-a n| ≤ M)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0))) (stripMap v.map) atTop K) :
    ∃ d : ℝ, v.map = (u.longitudinalShift d).map := by
  let β (n : ℕ) := b n-a n
  have hh : ∃ᶠ n in atTop, β n ∈ Icc (-M) M :=
    (hBound.mono (fun _ h ↦ abs_le.mp h)).frequently
  obtain ⟨d,_,σ,hσ,hLim⟩ := isCompact_Icc.tendsto_subseq' hh
  refine ⟨d,compactStripMap_ext (fun s t ↦ ?_)⟩
  let Iₛ : Set Point := Icc (s-M) (s+M) ×ˢ Icc (0:ℝ) 1
  let t₀ : ℝ := t
  let G (n : ℕ) := (s+β (σ n),t₀)
  let wB (n : ℕ) := stripMap (w (σ n)).map ((s,t₀)+(b (σ n),0))
  let uA (n : ℕ) := stripMap u.map (G n)
  have hK : IsCompact Iₛ := isCompact_Icc.prod isCompact_Icc
  have hKs : Iₛ ⊆ Floer.closedStrip := fun _ h ↦ h.2
  have hPt : ∀ᶠ n in atTop, G n ∈ Iₛ := by
    filter_upwards [hσ.tendsto_atTop.eventually hBound] with n hn
    obtain ⟨hl,hr⟩ := abs_le.mp hn
    exact ⟨⟨by dsimp [G,β]; linarith,by dsimp [G,β]; linarith⟩,t.property⟩
  have hCalc (n : ℕ) : G n+(a (σ n),0) = (s,t₀)+(b (σ n),0) := by
    apply Prod.ext
    · dsimp [G,β]; ring
    · rfl
  have hRead : chordParameter t₀ = t := projIcc_of_mem zero_le_one t.property
  have hV : Tendsto wB atTop (𝓝 (v.map (stripParameter s,t))) := by
    have hWin := hB {(s,t₀)} isCompact_singleton (singleton_subset_iff.mpr t.property)
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 hWin ε hε)]
      with n h
    have hh := h (s,t₀) (mem_singleton _)
    rw [dist_comm] at hh
    simpa only [wB,stripMap,hRead] using hh
  have hU : Tendsto uA atTop (𝓝 (u.map (stripParameter (s+d),t))) := by
    have hu : Continuous (fun x : ℝ ↦ u.map (stripParameter (s+x),t)) :=
      u.map.continuous.comp ((continuous_stripParameter.comp (continuous_const.add continuous_id)).prodMk
        continuous_const)
    simpa only [uA,G,stripMap,hRead,Function.comp_def] using hu.continuousAt.tendsto.comp hLim
  have hErr : Tendsto (fun n ↦ dist (wB n) (uA n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [hσ.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.1 (hA Iₛ hK hKs) ε hε),hPt] with n h hn
    have hh := h (G n) hn
    rw [hCalc,dist_comm] at hh
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,wB,uA] using hh
  have hEq : dist (v.map (stripParameter s,t)) (u.map (stripParameter (s+d),t)) = 0 :=
    tendsto_nhds_unique (hV.dist hU) hErr
  rw [Strip.longitudinalShift_map,compactStripShift_finite]
  exact dist_eq_zero.mp hEq

/-- The geometric broken limit of a sequence of native quotient
points can be read on any full strip representatives of those points.
The genuine translation only changes the common centre, not the
neck length, two limits or strip energy. -/
theorem CylindricalNativeBrokenLimit.read_on
    {q : ℕ → Floer.StripModuli input output}
    {u : Strip A middle output} {v : Strip A input middle}
    (h : CylindricalNativeBrokenLimit q u v)
    (w : ℕ → {w : Strip A input output // w.Nonstationary})
    (hw : ∀ n, stripPoint A input output (w n) = q n) :
    StripBrokenConverges A (fun n ↦ (w n).val) u v := by
  obtain ⟨v₀,hv₀,c,ell,hLong,hWin,hEnergy⟩ := h
  have hShift (n : ℕ) : ∃ a : ℝ, (v₀ n).val.map = ((w n).val.longitudinalShift a).map := by
    have hr : (Floer.stripTranslation input output).r (v₀ n) (w n) :=
      Quotient.exact ((hv₀ n).trans (hw n).symm)
    obtain ⟨a,ha⟩ := hr
    refine ⟨a,compactStripMap_ext (fun s t ↦ ?_)⟩
    rw [Strip.longitudinalShift_map,compactStripShift_finite]
    exact ha s t
  choose a ha using hShift
  refine ⟨fun n ↦ c n+a n,ell,hLong,?_,?_⟩
  · intro K hK hKs
    obtain ⟨hL,hR⟩ := hWin K hK hKs
    have hmap (n : ℕ) (z : Point) (b : ℝ) :
        stripMap (v₀ n).val.map (z+(c n+b,0)) =
          stripMap (w n).val.map (z+(c n+a n+b,0)) := by
      rw [ha n,Strip.longitudinalShift_map,stripMap_compactStripShift]
      congr 1
      apply Prod.ext
      · simp only [Prod.fst_add]; ring
      · simp only [Prod.snd_add,add_zero]
    constructor
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hL ε hε] with n hn z hz
      have hh := hn z hz
      rw [sub_eq_add_neg,hmap] at hh
      simpa only [sub_eq_add_neg] using hh
    · refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hR ε hε] with n hn z hz
      have hh := hn z hz
      rwa [hmap] at hh
  · have hEq : (fun n ↦ (v₀ n).val.energy) = fun n ↦ (w n).val.energy := by
      funext n
      calc
        (v₀ n).val.energy = ((w n).val.longitudinalShift (a n)).energy := by
          simp only [Strip.energy,ha n]
        _ = _ := Strip.longitudinalShift_energy _ _
    rwa [hEq] at hEnergy

/-- A convergent sequence in the genuine native quotient has a
strict subsequence whose representatives converge uniformly on the
compactified closed square to any chosen representative of its limit.
This uses the original open quotient, not a local gluing coordinate. -/
theorem exists_stripPoint_compactified_subsequence_lift
    {q : ℕ → Floer.StripModuli input output} (g : Strip A input output)
    (hg : g.Nonstationary)
    (h : Tendsto q atTop (𝓝 (stripPoint A input output ⟨g,hg⟩))) :
    ∃ (σ : ℕ → ℕ) (w : ℕ → {w : Strip A input output // w.Nonstationary}),
      StrictMono σ ∧ (∀ n, stripPoint A input output (w n) = q (σ n)) ∧
      Tendsto (fun n ↦ (w n).val.map) atTop (𝓝 g.map) := by
  let N := {w : Strip A input output // w.Nonstationary}
  let π := stripPoint A input output
  let gN : N := ⟨g,hg⟩
  let tol (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have htol (n : ℕ) : 0 < tol n := by dsimp [tol]; positivity
  have hMaps : Continuous (fun w : N ↦ w.val.map) :=
    (continuous_induced_dom : Continuous (fun w : Strip A input output ↦ w.map)).comp continuous_subtype_val
  have ev (n : ℕ) : ∀ᶠ k in atTop, ∃ w : N,
      π w = q k ∧ dist w.val.map g.map < tol n := by
    let B : Set N := (fun w : N ↦ w.val.map) ⁻¹' ball g.map (tol n)
    have hB : IsOpen B := isOpen_ball.preimage hMaps
    have hgB : gN ∈ B := mem_ball_self (htol n)
    have hC := (isOpenMap_stripPoint A input output _ hB).mem_nhds (mem_image_of_mem π hgB)
    filter_upwards [h.eventually hC] with k hk
    obtain ⟨w,hw,hEq⟩ := hk
    exact ⟨w,hEq,hw⟩
  choose L hL using fun n ↦ eventually_atTop.1 (ev n)
  let σ : ℕ → ℕ := Nat.rec (L 0) (fun n k ↦ max (L (n+1)) (k+1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (le_max_right _ _)
  have hLσ (n : ℕ) : L n ≤ σ n := by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  choose w hw hClose using fun n ↦ hL n (σ n) (hLσ n)
  have htolTop : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨σ,w,hσ,hw,Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)⟩
  filter_upwards [htolTop.eventually_lt_const hε] with n hn
  exact (hClose n).trans hn

/-- If the entire compactified same-ended representatives tend to a
single native strip, a locally nonstationary shifted body cannot be
read at shifts escaping into either end. -/
private theorem cylindrical_shift_centres_bounded_of_compactified_limit
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    (w : ℕ → Strip A input output) (g : Strip A input output)
    (hMap : Tendsto (fun n ↦ (w n).map) atTop (𝓝 g.map))
    {i o : HamiltonianChord A L₀ L₁}
    (v : Strip A i o) (hv : v.Nonstationary) (a : ℕ → ℝ)
    (hConv : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap v.map) atTop K) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |a n| ≤ M := by
  obtain ⟨s,t,ε,ht,hε,hWide⟩ := eventually_cylindrical_width_of_shiftedCompactLimit
    v hv hDisc w a hConv
  let τ : ChordInterval := ⟨t,ht⟩
  obtain ⟨L,hL⟩ := eventually_atBot.1
    (Metric.tendsto_nhds.1 g.tendsto_slice_atOutput (ε/8) (by positivity))
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 g.tendsto_slice_atInput (ε/8) (by positivity))
  let M := max (-L) R
  refine ⟨M+|s|,?_⟩
  filter_upwards [hWide,Metric.tendsto_nhds.1 hMap (ε/8) (by positivity)] with n hn hClose
  let c := a n+s
  have hWidth : ε ≤ dist ((w n).slice c τ) ((w n).slice c chordStart) := by
    rw [complexWidthRead (w n) c t,complexWidthRead_zero (w n) c] at hn
    have ht' : chordParameter t = τ := projIcc_of_mem zero_le_one ht
    simpa only [c,ht',Strip.slice_apply] using hn
  have hApprox (u : ChordInterval) : dist ((w n).slice c u) (g.slice c u) < ε/8 :=
    (ContinuousMap.dist_apply_le_dist (f := (w n).map) (g := g.map) (stripParameter c,u)).trans_lt hClose
  have noChord (q : HamiltonianChord A L₀ L₁) (hq : dist (g.slice c) q.val < ε/8) : False := by
    have hTarget (u : ChordInterval) : dist (g.slice c u) (q.val chordStart) < ε/8 := by
      rw [← Native.Gluing.chord_constant_of_zeroHamiltonian A hZero q u]
      exact (ContinuousMap.dist_apply_le_dist (f := g.slice c) (g := q.val) u).trans_lt hq
    have hW (u : ChordInterval) : dist ((w n).slice c u) (q.val chordStart) < ε/4 :=
      (dist_triangle ((w n).slice c u) (g.slice c u) (q.val chordStart)).trans_lt
        (by linarith only [hApprox u,hTarget u])
    have hLt : dist ((w n).slice c τ) ((w n).slice c chordStart) < ε :=
      (dist_triangle_right _ _ (q.val chordStart)).trans_lt (by linarith [hW τ,hW chordStart])
    exact (not_lt_of_ge hWidth) hLt
  have hl : L < c := lt_of_not_ge (fun h ↦ noChord output (hL c h))
  have hr : c < R := lt_of_not_ge (fun h ↦ noChord input (hR c h))
  have hc : |c| ≤ M := abs_le.mpr
    ⟨by linarith only [hl,le_max_left (-L) R],hr.le.trans (le_max_right (-L) R)⟩
  calc
    |a n| = |c+(-s)| := congrArg abs (by dsimp [c]; ring)
    _ ≤ |c|+|-s| := abs_add_le _ _
    _ ≤ M+|s| := by rw [abs_neg]; linarith

/-- An actual native quotient sequence cannot converge to both an
unbroken strip and a geometric two-component broken strip. This is
the interior/boundary separation input for the global compactification
of the original index-two carrier. -/
theorem cylindrical_nativeBrokenLimit_not_tendsto_unbroken
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {u : Strip A middle output} {v : Strip A input middle}
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    {q : ℕ → Floer.StripModuli input output} (hB : CylindricalNativeBrokenLimit q u v)
    (g : Strip A input output) (hg : g.Nonstationary) :
    ¬ Tendsto q atTop (𝓝 (stripPoint A input output ⟨g,hg⟩)) := by
  intro hQ
  obtain ⟨σ,w,hσ,hw,hMap⟩ := exists_stripPoint_compactified_subsequence_lift g hg hQ
  obtain ⟨c,ell,hLong,hWin,_⟩ :=
    (cylindrical_nativeBrokenLimit_comp_atTop hB σ hσ.tendsto_atTop).read_on w hw
  obtain ⟨B,hBound⟩ := cylindrical_shift_centres_bounded_of_compactified_limit hZero hDisc
    (fun n ↦ (w n).val) g hMap u hu (fun n ↦ c n-ell n) (fun K hK hKs ↦ (hWin K hK hKs).1)
  obtain ⟨B',hBound'⟩ := cylindrical_shift_centres_bounded_of_compactified_limit hZero hDisc
    (fun n ↦ (w n).val) g hMap v hv (fun n ↦ c n+ell n) (fun K hK hKs ↦ (hWin K hK hKs).2)
  obtain ⟨n,⟨hL,hR⟩,hLong'⟩ := ((hBound.and hBound').and
    (hLong.eventually_gt_atTop (B+B'+1))).exists
  have he := (abs_le.mp hL).1
  have hf := (abs_le.mp hR).2
  have hNon : 0 ≤ B := abs_nonneg _ |>.trans hL
  have hNon' : 0 ≤ B' := abs_nonneg _ |>.trans hR
  linarith

/-- Change the two representatives of the same original full-chord
limiting orbits. The long half-gap changes by only a fixed scalar,
and each tested compact set is translated by its own fixed shift. -/
theorem CylindricalNativeBrokenLimit.change_limits
    {q : ℕ → Floer.StripModuli input output}
    {u u' : Strip A middle output} {v v' : Strip A input middle}
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hu' : u'.Nonstationary) (hv' : v'.Nonstationary)
    (hU : stripPoint A middle output ⟨u',hu'⟩ = stripPoint A middle output ⟨u,hu⟩)
    (hV : stripPoint A input middle ⟨v',hv'⟩ = stripPoint A input middle ⟨v,hv⟩)
    (h : CylindricalNativeBrokenLimit q u v) :
    CylindricalNativeBrokenLimit q u' v' := by
  have hrL : (Floer.stripTranslation middle output).r ⟨u',hu'⟩ ⟨u,hu⟩ := Quotient.exact hU
  have hrR : (Floer.stripTranslation input middle).r ⟨v',hv'⟩ ⟨v,hv⟩ := Quotient.exact hV
  obtain ⟨a,ha⟩ := hrL
  obtain ⟨b,hb⟩ := hrR
  have hL : u'.map = (u.longitudinalShift a).map := by
    apply compactStripMap_ext
    intro s t
    rw [Strip.longitudinalShift_map,compactStripShift_finite]
    exact ha s t
  have hR : v'.map = (v.longitudinalShift b).map := by
    apply compactStripMap_ext
    intro s t
    rw [Strip.longitudinalShift_map,compactStripShift_finite]
    exact hb s t
  have hEL : u'.energy = u.energy := by
    calc
      _ = (u.longitudinalShift a).energy := by simp only [Strip.energy,hL]
      _ = _ := Strip.longitudinalShift_energy _ _
  have hER : v'.energy = v.energy := by
    calc
      _ = (v.longitudinalShift b).energy := by simp only [Strip.energy,hR]
      _ = _ := Strip.longitudinalShift_energy _ _
  obtain ⟨w,hw,c,ell,hLong,hWin,hE⟩ := h
  let c' (n : ℕ) := c n+(a+b)/2
  let l' (n : ℕ) := ell n+(b-a)/2
  have hLong' : Tendsto l' atTop atTop := tendsto_atTop_add_const_right _ _ hLong
  refine ⟨w,hw,c',l',hLong',?_,by rwa [hEL,hER]⟩
  have hLeft (n : ℕ) : c' n-l' n = c n-ell n+a := by dsimp [c',l']; ring
  have hRight (n : ℕ) : c' n+l' n = c n+ell n+b := by dsimp [c',l']; ring
  intro K hK hKs
  let trans (d : ℝ) (z : Point) := z+(d,0)
  have hc (d : ℝ) : Continuous (trans d) := continuous_id.add continuous_const
  have hS (d : ℝ) : trans d '' K ⊆ Floer.closedStrip := by
    rintro z ⟨y,hy,rfl⟩
    change y.2 + (0:ℝ) ∈ Icc (0:ℝ) 1
    rw [add_zero]
    exact hKs hy
  constructor
  · have hWin' := (hWin (trans a '' K) (hK.image (hc a)) (hS a)).1
    refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hWin' ε hε] with n hn z hz
    have hh := hn (trans a z) (mem_image_of_mem _ hz)
    change dist (stripMap u.map (z+(a,0))) _ < ε at hh
    have hReorder : trans a z+(c n-ell n,0) = z+(c' n-l' n,0) := by
      apply Prod.ext
      · simp only [trans,hLeft,Prod.fst_add]; ring
      · simp only [trans,Prod.snd_add,add_zero]
    rw [hReorder] at hh
    rw [hL,Strip.longitudinalShift_map,stripMap_compactStripShift]
    have hzpair : z + (a,0) = (z.1+a,z.2) := Prod.ext rfl (add_zero _)
    simpa only [hzpair] using hh
  · have hWin' := (hWin (trans b '' K) (hK.image (hc b)) (hS b)).2
    refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hWin' ε hε] with n hn z hz
    have hh := hn (trans b z) (mem_image_of_mem _ hz)
    change dist (stripMap v.map (z+(b,0))) _ < ε at hh
    have hReorder : trans b z+(c n+ell n,0) = z+(c' n+l' n,0) := by
      apply Prod.ext
      · simp only [trans,hRight,Prod.fst_add]; ring
      · simp only [trans,Prod.snd_add,add_zero]
    rw [hReorder] at hh
    rw [hR,Strip.longitudinalShift_map,stripMap_compactStripShift]
    have hzpair : z + (b,0) = (z.1+b,z.2) := Prod.ext rfl (add_zero _)
    simpa only [hzpair] using hh

/-- Two unbroken limits in the native quotient are the same native
orbit. One common diagonal lift has uniform compactified convergence
to the fixed representatives; the relative shift is bounded by the
nonstationary width and hence has a finite limiting shift. -/
theorem cylindrical_native_unbrokenLimit_unique
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {q : ℕ → Floer.StripModuli input output}
    (u v : Strip A input output) (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hU : Tendsto q atTop (𝓝 (stripPoint A input output ⟨u,hu⟩)))
    (hV : Tendsto q atTop (𝓝 (stripPoint A input output ⟨v,hv⟩))) :
    stripPoint A input output ⟨v,hv⟩ = stripPoint A input output ⟨u,hu⟩ := by
  obtain ⟨σ,w,hσ,hw,hMap⟩ := exists_stripPoint_compactified_subsequence_lift u hu hU
  obtain ⟨τ,y,hτ,hy,hMap'⟩ := exists_stripPoint_compactified_subsequence_lift v hv
    (hV.comp hσ.tendsto_atTop)
  let ww (n : ℕ) := (w (τ n)).val
  have hShift (n : ℕ) : ∃ a : ℝ, (y n).val.map = ((ww n).longitudinalShift a).map := by
    have hr : (Floer.stripTranslation input output).r (y n) (w (τ n)) :=
      Quotient.exact ((hy n).trans (hw (τ n)).symm)
    obtain ⟨a,ha⟩ := hr
    refine ⟨a,compactStripMap_ext (fun s t ↦ ?_)⟩
    rw [Strip.longitudinalShift_map,compactStripShift_finite]
    exact ha s t
  choose a ha using hShift
  have hUMap : Tendsto (fun n ↦ (ww n).map) atTop (𝓝 u.map) := hMap.comp hτ.tendsto_atTop
  have uniform (W : ℕ → Strip A input output) (z : Strip A input output)
      (hZ : Tendsto (fun n ↦ (W n).map) atTop (𝓝 z.map))
      (K : Set Point) : TendstoUniformlyOn (fun n p ↦ stripMap (W n).map p)
        (stripMap z.map) atTop K := by
    refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
    filter_upwards [Metric.tendsto_nhds.1 hZ ε hε] with n hn p _
    change dist (z.map (stripParameter p.1,chordParameter p.2))
      ((W n).map (stripParameter p.1,chordParameter p.2)) < ε
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn
  have hWin (K : Set Point) : TendstoUniformlyOn
      (fun n z ↦ stripMap (ww n).map (z+(a n,0))) (stripMap v.map) atTop K := by
    refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (uniform (fun n ↦ (y n).val) v hMap' K) ε hε]
      with n h z hz
    have hh := h z hz
    rw [ha n,Strip.longitudinalShift_map,stripMap_compactStripShift] at hh
    have hzpair : z + (a n,0) = (z.1 + a n,z.2) := Prod.ext rfl (add_zero _)
    simpa only [hzpair] using hh
  obtain ⟨M,hM⟩ := cylindrical_shift_centres_bounded_of_compactified_limit hZero hDisc
    ww u hUMap v hv a (fun K _ _ ↦ hWin K)
  obtain ⟨d,hd⟩ := map_eq_shift_of_bounded_centres_native ww u v (fun _ ↦ 0) a M
    (hM.mono (fun _ h ↦ by rwa [sub_zero]))
    (fun K _ _ ↦ by
      have hh : ∀ z : Point, z+(0,0) = z := by intro z; ext <;> simp
      simpa only [hh] using uniform ww u hUMap K)
    (fun K _ _ ↦ hWin K)
  exact Quotient.sound ⟨d,fun s t ↦ by
    change v.map (stripParameter s,t) = u.map (stripParameter (s+d),t)
    rw [hd,Strip.longitudinalShift_map,compactStripShift_finite]⟩

end Representative

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryQuotientLimitsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "Point" => (ℝ × ℝ)

include hRange₀ hRange₁ in
/-- Two limiting faces reached by the same original native quotient
sequence identify the same middle chord and two translation orbits.
They may have used entirely different representatives to define their
geometric convergence; the comparison is carried out on the one
supplied physical exhaustive extraction. -/
theorem cylindrical_nativeBrokenLimit_unique_of_exactExhaustive
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output mid mid' : HamiltonianChord A L₀ L₁}
    {q : ℕ → Floer.StripModuli input output}
    (w : ℕ → {w : Strip A input output // w.Nonstationary})
    (hw : ∀ n, stripPoint A input output (w n) = q n)
    (hwK : ∀ n, range (w n).val.map ⊆ K) {Menergy : ℝ}
    (hEnergy : ∀ n, (w n).val.energy ≤ Menergy)
    (C : ExhaustiveProfiles D (fun n ↦ (w n).val)) (hTwo : C.length ≤ 1)
    (u : Strip A mid output) (v : Strip A input mid) (hu : u.Nonstationary) (hv : v.Nonstationary)
    (u' : Strip A mid' output) (v' : Strip A input mid') (hu' : u'.Nonstationary) (hv' : v'.Nonstationary)
    (hBroken : CylindricalNativeBrokenLimit q u v) (hBroken' : CylindricalNativeBrokenLimit q u' v') :
    ∃ hm : mid' = mid,
      (hm ▸ stripPoint A mid' output ⟨u',hu'⟩) = stripPoint A mid output ⟨u,hu⟩ ∧
      (hm ▸ stripPoint A input mid' ⟨v',hv'⟩) = stripPoint A input mid ⟨v,hv⟩ := by
  obtain ⟨hm,c₀,c₁,h₀,h₁⟩ := cylindrical_same_exhaustive_brokenPair_unique D
    j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ hC₀ hC₁ hZero hDisc hK (fun n ↦ (w n).val) hwK hEnergy
    C hTwo u v hu hv u' v' hu' hv' (hBroken.read_on w hw) (hBroken'.read_on w hw)
  subst mid'
  refine ⟨rfl,?_,?_⟩
  · exact Quotient.sound ⟨c₀,fun s t ↦ by
      change u'.map (stripParameter s,t) = u.map (stripParameter (s+c₀),t)
      rw [h₀,Strip.longitudinalShift_map,compactStripShift_finite]⟩
  · exact Quotient.sound ⟨c₁,fun s t ↦ by
      change v'.map (stripParameter s,t) = v.map (stripParameter (s+c₁),t)
      rw [h₁,Strip.longitudinalShift_map,compactStripShift_finite]⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CylindricalNativeBrokenLimit.read_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CylindricalNativeBrokenLimit.read_on

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_stripPoint_compactified_subsequence_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_stripPoint_compactified_subsequence_lift

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_not_tendsto_unbroken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_not_tendsto_unbroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CylindricalNativeBrokenLimit.change_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CylindricalNativeBrokenLimit.change_limits

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_native_unbrokenLimit_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_native_unbrokenLimit_unique

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_unique_of_exactExhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_nativeBrokenLimit_unique_of_exactExhaustive
