module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedEndCoordinates
public import JainFirst.Native.CompactnessEnergy
import all JainFirst.Native.CompactnessEnergy
import JainFirst.DiscBoundaryExpansionEmbedding
import JainFirst.Floer.V4.RelativeRescaling
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth capping on the original polygon disc

A polygon map already equal to its chord on an end is filled at that puncture
by a smooth interpolation of the time coordinate to the midpoint. The cap
contributes no symplectic area because its differential factors through time.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open NativeInterface.PolygonEndLocalization (signedEndLength mem_endHalfStrip_iff_signedEndLength
  continuous_signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The strip time oriented by the counterclockwise boundary of the polygon. -/
@[expose] def sourceEndTime {n : ℕ} (i : Fin (n + 1)) (q : ℝ × ℝ) : ℝ :=
  if i = 0 then 1 - q.2 else q.2

theorem sourceEndTime_mem {n : ℕ} (i : Fin (n + 1)) {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    sourceEndTime i q ∈ Icc (0 : ℝ) 1 := by
  by_cases hi : i = 0
  · rw [sourceEndTime, ite_eq_left hi]
    exact ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  · rwa [sourceEndTime, ite_eq_right hi]

theorem contDiff_sourceEndTime {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (sourceEndTime i) := by
  by_cases hi : i = 0
  · convert (contDiff_const.sub contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ 1 - q.2) using 1
    funext q
    simp [sourceEndTime, hi]
  · convert (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)) using 1
    funext q
    simp [sourceEndTime, hi]

theorem contDiff_signedEndLength_for_recap {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (signedEndLength i) := by
  by_cases hi : i = 0
  · convert (contDiff_fst.neg : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ -q.1) using 1
    funext q
    simp [signedEndLength, hi]
  · convert (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ)) using 1
    funext q
    simp [signedEndLength, hi]

/-- The cap is unchanged until `L + 1` and constant from `L + 2` onward. -/
@[expose] def sourceRecapTime (L s t : ℝ) : ℝ :=
  1 / 2 + Real.smoothTransition (L + 2 - s) * (t - 1 / 2)

theorem sourceRecapTime_eq_time {L s : ℝ} (h : s ≤ L + 1) (t : ℝ) :
    sourceRecapTime L s t = t := by
  rw [sourceRecapTime, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

theorem sourceRecapTime_eq_midpoint {L s : ℝ} (h : L + 2 ≤ s) (t : ℝ) :
    sourceRecapTime L s t = 1 / 2 := by
  rw [sourceRecapTime, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul,
    add_zero]

theorem sourceRecapTime_mem (L s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sourceRecapTime L s t ∈ Icc (0 : ℝ) 1 := by
  let k := Real.smoothTransition (L + 2 - s)
  have hk₀ : 0 ≤ k := Real.smoothTransition.nonneg _
  have hk₁ : k ≤ 1 := Real.smoothTransition.le_one _
  change 0 ≤ 1 / 2 + k * (t - 1 / 2) ∧ 1 / 2 + k * (t - 1 / 2) ≤ 1
  constructor
  · nlinarith only [mul_nonneg hk₀ ht.1, hk₁]
  · nlinarith only [mul_nonneg hk₀ (sub_nonneg.mpr ht.2), hk₁]

theorem contDiff_sourceRecapTime (L : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ sourceRecapTime L q.1 q.2 :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_fst)).mul (contDiff_snd.sub contDiff_const))

section Recap

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))

/-- The punctured part of a deeper closed end chart. -/
@[expose] def sourceDeepCollar (A : ℝ) (i : Fin (n + 1)) : Set ℂ :=
  {z ∈ d.surface | A < signedEndLength i ((coord i).toFun z)}

theorem sourceDeepCollar_mem_chart {A : ℝ} (hA : 0 ≤ A) {i : Fin (n + 1)}
    {z : ℂ} (hz : z ∈ sourceDeepCollar D coord A i) :
    (coord i).toFun z ∈ endHalfStrip (decide (i = 0)) :=
  (mem_endHalfStrip_iff_signedEndLength i).2
    ⟨hA.trans hz.2.le, (coord i).mem_closedStrip z hz.1⟩

theorem sourceDeepCollar_chart {A : ℝ} (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) (h : A < signedEndLength i q) :
    (D.endChart i).toFun q ∈ sourceDeepCollar D coord A i := by
  refine ⟨(D.endChart i).mapsTo_surface hq, ?_⟩
  rwa [(coord i).toFun_chart q hq]

theorem sourceDeepCollar_disjoint {A : ℝ} (hA : 0 ≤ A) :
    Pairwise fun i j ↦ Disjoint (sourceDeepCollar D coord A i) (sourceDeepCollar D coord A j) := by
  intro i j hij
  refine Set.disjoint_left.2 fun z hi hj ↦ (Set.disjoint_left.1 (D.separatedEnds hij)) (a := z) ?_ ?_
  · refine ⟨(coord i).toFun z, sourceDeepCollar_mem_chart D coord hA hi, ?_⟩
    exact (coord i).chart_toFun z hi.1 (sourceDeepCollar_mem_chart D coord hA hi)
  · refine ⟨(coord j).toFun z, sourceDeepCollar_mem_chart D coord hA hj, ?_⟩
    exact (coord j).chart_toFun z hj.1 (sourceDeepCollar_mem_chart D coord hA hj)

theorem sourceDeepCollar_eventually_at_puncture (A : ℝ) (i : Fin (n + 1)) :
    sourceDeepCollar D coord A i ∈ 𝓝[d.surface] (d.puncture i) := by
  let a := D.endChart i
  let T := endHalfStrip (decide (i = 0))
  let K := (Icc (-A) A ×ˢ Icc (0 : ℝ) 1) ∩ T
  have hT : IsClosed T := by
    by_cases hi : i = 0
    · have h : IsClosed (Iic (0 : ℝ)) := isClosed_Iic
      convert h.prod (isClosed_Icc (a := (0 : ℝ)) (b := 1)) using 1
      ext q
      simp [T, endHalfStrip, hi]
    · have h : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
      convert h.prod (isClosed_Icc (a := (0 : ℝ)) (b := 1)) using 1
      ext q
      simp [T, endHalfStrip, hi]
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hT
  have hAK : IsClosed (a.toFun '' K) :=
    (hK.image_of_continuousOn (a.smooth.continuousOn.mono inter_subset_right)).isClosed
  have hp : d.puncture i ∉ a.toFun '' K := by
    rintro ⟨q, hq, h⟩
    exact (a.mapsTo_surface hq.2).2 ⟨i, h.symm⟩
  have hc : (a.toFun '' K)ᶜ ∈ 𝓝[d.surface] (d.puncture i) :=
    mem_nhdsWithin_of_mem_nhds (hAK.isOpen_compl.mem_nhds hp)
  filter_upwards [a.neighborhood, hc] with z hz hnot
  obtain ⟨q, hq, rfl⟩ := hz
  apply sourceDeepCollar_chart D coord i hq
  by_contra! h
  apply hnot
  refine ⟨q, ⟨⟨?_, hq.2⟩, hq⟩, rfl⟩
  have hpos := ((mem_endHalfStrip_iff_signedEndLength i).1 hq).1
  by_cases hi : i = 0
  · simp only [signedEndLength, ite_eq_left hi] at hpos h
    exact ⟨by linarith, by linarith⟩
  · simp only [signedEndLength, ite_eq_right hi] at hpos h
    exact ⟨by linarith, h⟩

variable (A L : ℝ) (γ : Fin (n + 1) → ℝ → M) (u : ℂ → M)

/-- Fill a deep collar through the chosen smooth change of chord time and send
the old puncture to the midpoint. Away from the collars the original map is used. -/
def recapSourceMap (z : ℂ) : M := by
  classical
  exact if hp : z ∈ range d.puncture then γ hp.choose (1 / 2)
    else if h : ∃ i, z ∈ sourceDeepCollar D coord A i then
      γ h.choose (sourceRecapTime L
        (signedEndLength h.choose ((coord h.choose).toFun z))
        (sourceEndTime h.choose ((coord h.choose).toFun z)))
    else u z

theorem recapSourceMap_puncture (i : Fin (n + 1)) :
    recapSourceMap D coord A L γ u (d.puncture i) = γ i (1 / 2) := by
  have hp : d.puncture i ∈ range d.puncture := mem_range_self i
  rw [recapSourceMap, dite_eq_left hp,
    V4.polygonDomain_puncture_injective d hp.choose_spec]

theorem recapSourceMap_of_not_deep {z : ℂ} (hz : z ∈ d.surface)
    (h : ∀ i, z ∉ sourceDeepCollar D coord A i) :
    recapSourceMap D coord A L γ u z = u z := by
  rw [recapSourceMap, dite_eq_right hz.2, dite_eq_right (not_exists.mpr h)]

theorem recapSourceMap_of_deep (hA : 0 ≤ A) {i : Fin (n + 1)} {z : ℂ}
    (hz : z ∈ sourceDeepCollar D coord A i) :
    recapSourceMap D coord A L γ u z =
      γ i (sourceRecapTime L (signedEndLength i ((coord i).toFun z))
        (sourceEndTime i ((coord i).toFun z))) := by
  have h : ∃ j, z ∈ sourceDeepCollar D coord A j := ⟨i, hz⟩
  have hi : h.choose = i := by
    by_contra hj
    exact (Set.disjoint_left.1 (sourceDeepCollar_disjoint D coord hA hj)) h.choose_spec hz
  rw [recapSourceMap, dite_eq_right hz.1.2, dite_eq_left h, hi]

theorem recapSourceMap_chart (hA : 0 ≤ A) (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) (h : A < signedEndLength i q) :
    recapSourceMap D coord A L γ u ((D.endChart i).toFun q) =
      γ i (sourceRecapTime L (signedEndLength i q) (sourceEndTime i q)) := by
  rw [recapSourceMap_of_deep D coord A L γ u hA (sourceDeepCollar_chart D coord i hq h),
    (coord i).toFun_chart q hq]

variable {A L γ u} (hA : 0 ≤ A)
  (hexact : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) → A < signedEndLength i q →
    u ((D.endChart i).toFun q) = γ i (sourceEndTime i q))

include hA hexact in
theorem recapOriginal_of_deep {i : Fin (n + 1)} {z : ℂ}
    (hz : z ∈ sourceDeepCollar D coord A i) :
    u z = γ i (sourceEndTime i ((coord i).toFun z)) := by
  have hq := sourceDeepCollar_mem_chart D coord hA hz
  have he := hexact i ((coord i).toFun z) hq hz.2
  rwa [(coord i).chart_toFun z hz.1 hq] at he

include hA hexact in
theorem recapSourceMap_eq_original_of_depth_le {z : ℂ} (hz : z ∈ d.surface)
    (h : ∀ i, signedEndLength i ((coord i).toFun z) ≤ L + 1) :
    recapSourceMap D coord A L γ u z = u z := by
  by_cases hdeep : ∃ i, z ∈ sourceDeepCollar D coord A i
  · obtain ⟨i, hi⟩ := hdeep
    rw [recapSourceMap_of_deep D coord A L γ u hA hi, sourceRecapTime_eq_time (h i),
      recapOriginal_of_deep D coord hA hexact hi]
  · exact recapSourceMap_of_not_deep D coord A L γ u hz (not_exists.mp hdeep)

private theorem surface_mem_nhdsWithin_closedDisc {z : ℂ} (hz : z ∈ d.surface) :
    d.surface ∈ 𝓝[closedDisc] z := by
  have hc : (range d.puncture)ᶜ ∈ 𝓝 z :=
    (finite_range d.puncture).isClosed.isOpen_compl.mem_nhds hz.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with w hw hn
  exact ⟨hw, hn⟩

include hA in
private theorem recap_eventuallyEq_midpoint (i : Fin (n + 1)) :
    recapSourceMap D coord A L γ u =ᶠ[𝓝[closedDisc] (d.puncture i)] fun _ ↦ γ i (1 / 2) := by
  classical
  have hdeep : sourceDeepCollar D coord (max A (L + 2)) i ∈ 𝓝[d.surface] (d.puncture i) :=
    sourceDeepCollar_eventually_at_puncture D coord _ i
  have havoid (j : Fin (n + 1)) : ∀ᶠ z in 𝓝 (d.puncture i), d.puncture j = z → j = i := by
    by_cases h : j = i
    · exact Eventually.of_forall fun _ _ ↦ h
    · have hne : d.puncture i ≠ d.puncture j := fun h' ↦
        h (V4.polygonDomain_puncture_injective d h').symm
      have hnear : ∀ᶠ z in 𝓝 (d.puncture i), z ≠ d.puncture j := isOpen_ne.mem_nhds hne
      exact hnear.mono fun z hz he ↦ (hz he.symm).elim
  have hp : ∀ᶠ z in 𝓝 (d.puncture i), z ∈ d.surface →
      z ∈ sourceDeepCollar D coord (max A (L + 2)) i :=
    eventually_nhdsWithin_iff.mp hdeep
  filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 havoid).filter_mono nhdsWithin_le_nhds] with z hz hd ha
  by_cases hs : z ∈ d.surface
  · have h := hd hs
    have hc : z ∈ sourceDeepCollar D coord A i := ⟨hs, (le_max_left _ _).trans_lt h.2⟩
    rw [recapSourceMap_of_deep D coord A L γ u hA hc,
      sourceRecapTime_eq_midpoint ((le_max_right _ _).trans h.2.le)]
  · obtain ⟨j, hj⟩ : z ∈ range d.puncture := by
      by_contra hn
      exact hs ⟨hz, hn⟩
    rw [← hj, recapSourceMap_puncture, ha j hj]

private theorem continuousAt_readDepth {z : ℂ} (hz : z ∈ d.surface) (i : Fin (n + 1)) :
    ContinuousAt (fun w ↦ signedEndLength i ((coord i).toFun w)) z :=
  (continuous_signedEndLength i).continuousAt.comp ((coord i).smooth z hz).continuousAt

include hA hexact in
private theorem recap_eventuallyEq_original (hAL : A < L) {z : ℂ} (hz : z ∈ d.surface)
    (hbare : ¬ ∃ i, z ∈ sourceDeepCollar D coord A i) :
    recapSourceMap D coord A L γ u =ᶠ[𝓝[closedDisc] z] u := by
  have hdepth (i : Fin (n + 1)) : ∀ᶠ w in 𝓝 z, signedEndLength i ((coord i).toFun w) < L :=
    (continuousAt_readDepth D coord hz i).eventually
      (gt_mem_nhds ((le_of_not_gt fun h ↦ hbare ⟨i, hz, h⟩).trans_lt hAL))
  filter_upwards [surface_mem_nhdsWithin_closedDisc hz,
    (eventually_all.2 hdepth).filter_mono nhdsWithin_le_nhds] with w hw hd
  exact recapSourceMap_eq_original_of_depth_le D coord hA hexact hw fun i ↦ (hd i).le.trans (by linarith)

include hA in
private theorem recap_eventuallyEq_curve {i : Fin (n + 1)} {z : ℂ}
    (hz : z ∈ sourceDeepCollar D coord A i) :
    recapSourceMap D coord A L γ u =ᶠ[𝓝[closedDisc] z] (fun w ↦
      γ i (sourceRecapTime L (signedEndLength i ((coord i).toFun w))
        (sourceEndTime i ((coord i).toFun w)))) := by
  have hnear := (continuousAt_readDepth D coord hz.1 i).eventually (lt_mem_nhds hz.2)
  filter_upwards [surface_mem_nhdsWithin_closedDisc hz.1,
    hnear.filter_mono nhdsWithin_le_nhds] with w hw hd
  exact recapSourceMap_of_deep D coord A L γ u hA ⟨hw, hd⟩

private theorem contDiffAt_recappedTime (L : ℝ) {z : ℂ} (hz : z ∈ d.surface) (i : Fin (n + 1)) :
    ContDiffAt ℝ ∞ (fun w ↦ sourceRecapTime L (signedEndLength i ((coord i).toFun w))
      (sourceEndTime i ((coord i).toFun w))) z :=
  (contDiff_sourceRecapTime L).contDiffAt.comp z
    (((contDiff_signedEndLength_for_recap i).contDiffAt.comp z ((coord i).smooth z hz)).prodMk
      ((contDiff_sourceEndTime i).contDiffAt.comp z ((coord i).smooth z hz)))

variable (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc 0 1))

include hA hexact hγ in
/-- The exact collar formula is smooth on the original closed disc, including
the original punctures. -/
theorem contMDiffOn_recapSourceMap (hAL : A < L) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (recapSourceMap D coord A L γ u) closedDisc := by
  intro z hz
  by_cases hs : z ∈ d.surface
  · by_cases hdeep : ∃ i, z ∈ sourceDeepCollar D coord A i
    · obtain ⟨i, hi⟩ := hdeep
      let g (w : ℂ) := sourceRecapTime L (signedEndLength i ((coord i).toFun w))
        (sourceEndTime i ((coord i).toFun w))
      have hg : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g d.surface z :=
        (contMDiffAt_iff_contDiffAt.2 (contDiffAt_recappedTime D coord L hs i)).contMDiffWithinAt
      have hmap : MapsTo g d.surface (Icc 0 1) := fun w hw ↦ sourceRecapTime_mem L _
        (sourceEndTime_mem i ((coord i).mem_closedStrip w hw))
      have hlocal := (hγ i _ (hmap hs)).comp z hg hmap
      have hclosed := hlocal.mono_of_mem_nhdsWithin (surface_mem_nhdsWithin_closedDisc hs)
      exact hclosed.congr_of_eventuallyEq_of_mem (recap_eventuallyEq_curve D coord hA hi) hz
    · have hclosed := (hu z hs).mono_of_mem_nhdsWithin (surface_mem_nhdsWithin_closedDisc hs)
      exact hclosed.congr_of_eventuallyEq_of_mem (recap_eventuallyEq_original D coord hA hexact hAL hs hdeep) hz
  · obtain ⟨i, rfl⟩ : z ∈ range d.puncture := by
      by_contra hp
      exact hs ⟨hz, hp⟩
    exact contMDiffWithinAt_const.congr_of_eventuallyEq_of_mem
      (recap_eventuallyEq_midpoint D coord hA i) hz

private theorem areaDensity_congr_nhds {f g : ℂ → M} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    NativeCompactness.areaDensity form f z = NativeCompactness.areaDensity form g z := by
  let df (k : ℂ → M) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I k z
  have hd : df f = df g := h.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := I)
  have he : (f z, df f) = (g z, df g) := Prod.ext h.self_of_nhds hd
  exact congrArg (fun p : M × (ℂ →L[ℝ] E) ↦ form.eval₂ p.1 (p.2 1) (p.2 Complex.I)) he

private theorem areaDensity_comp_time_eq_zero {path : ℝ → M} {g : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ openDisc) (hg : ContDiffAt ℝ ∞ g z) (hmap : MapsTo g openDisc (Icc 0 1))
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ path (Icc 0 1)) :
    NativeCompactness.areaDensity form (path ∘ g) z = 0 := by
  have hN : openDisc ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z :=
    (mdifferentiableAt_iff_differentiableAt).2 (hg.differentiableAt (by simp))
  have hd := mfderivWithin_comp z ((hpath (g z) (hmap hz)).mdifferentiableWithinAt (by simp))
    hg'.mdifferentiableWithinAt hmap (isOpen_ball.uniqueMDiffWithinAt hz)
  rw [mfderivWithin_of_mem_nhds hN] at hd
  let A := mfderivWithin 𝓘(ℝ, ℝ) I path (Icc 0 1) (g z)
  have hA (r : ℝ) : A r = r • A 1 := by
    rw [← map_smul]
    simp
  unfold NativeCompactness.areaDensity
  rw [hd]
  let dg : ℂ →L[ℝ] ℝ := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g openDisc z
  change form.eval₂ (path (g z)) (A (dg 1)) (A (dg Complex.I)) = 0
  rw [hA (dg 1), hA (dg Complex.I), SmoothBundleForm.eval₂_smul_left,
    SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_self, smul_zero, smul_zero]

include hA hexact hγ in
/-- The recap has exactly the same area density on the open disc. -/
theorem areaDensity_recapSourceMap (hAL : A < L) :
    EqOn (NativeCompactness.areaDensity form (recapSourceMap D coord A L γ u))
      (NativeCompactness.areaDensity form u) openDisc := by
  intro z hz
  have hs : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hN : 𝓝[closedDisc] z = 𝓝 z :=
    nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  by_cases hdeep : ∃ i, z ∈ sourceDeepCollar D coord A i
  · obtain ⟨i, hi⟩ := hdeep
    let g (w : ℂ) := sourceEndTime i ((coord i).toFun w)
    let g' (w : ℂ) := sourceRecapTime L (signedEndLength i ((coord i).toFun w)) (g w)
    have hg : ContDiffAt ℝ ∞ g z := (contDiff_sourceEndTime i).contDiffAt.comp z
      ((coord i).smooth z hs)
    have hg' : ContDiffAt ℝ ∞ g' z := contDiffAt_recappedTime D coord L hs i
    have hgmap : MapsTo g openDisc (Icc 0 1) := fun w hw ↦ sourceEndTime_mem i
      ((coord i).mem_closedStrip w (DiscBoundaryExpansion.openDisc_subset_surface d hw))
    have hg'map : MapsTo g' openDisc (Icc 0 1) := fun _ hw ↦ sourceRecapTime_mem _ _ (hgmap hw)
    have hR : recapSourceMap D coord A L γ u =ᶠ[𝓝 z] (γ i ∘ g') := by
      rw [← hN]
      exact recap_eventuallyEq_curve D coord hA hi
    have hU : u =ᶠ[𝓝 z] (γ i ∘ g) := by
      have hnear := (continuousAt_readDepth D coord hs i).eventually (lt_mem_nhds hi.2)
      filter_upwards [isOpen_ball.mem_nhds hz, hnear] with w hw hd
      exact recapOriginal_of_deep D coord hA hexact
        ⟨DiscBoundaryExpansion.openDisc_subset_surface d hw, hd⟩
    rw [areaDensity_congr_nhds hR, areaDensity_congr_nhds hU,
      areaDensity_comp_time_eq_zero hz hg' hg'map (hγ i),
      areaDensity_comp_time_eq_zero hz hg hgmap (hγ i)]
  · exact areaDensity_congr_nhds
      (hN ▸ recap_eventuallyEq_original D coord hA hexact hAL hs hdeep)

include hA hexact hγ in
/-- Filling the punctures by chord time preserves the polygon's symplectic area integral. -/
theorem integral_areaDensity_recapSourceMap (hAL : A < L) :
    (∫ z in openDisc, NativeCompactness.areaDensity form (recapSourceMap D coord A L γ u) z) =
      ∫ z in openDisc, NativeCompactness.areaDensity form u z :=
  setIntegral_congr_fun isOpen_ball.measurableSet
    (areaDensity_recapSourceMap D coord hA hexact hγ hAL)

end Recap

end JainFirst.Unconditional.Extraction.EnergyArea
