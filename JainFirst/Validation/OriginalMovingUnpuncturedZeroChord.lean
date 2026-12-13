module

public import JainFirst.Validation.OriginalMovingDependentWindowDensity
public import JainFirst.Unconditional.MovingHomotopyLevels.Footprint
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.Floor.Defs
import all JainFirst.StripCompactnessRescaling

/-!
# The same unpunctured exhausted band is a complete zero-energy chord

PRIVATE SOURCE ONLY. Compiler and all four literal Std3 guards are UNRUN.
Public pin: 987f220b4b91eb3f6b2aa2e629ee999781914e74.
The first import is the exact private physical-density/Fatou candidate.

Every integral is the original native density in physical Lebesgue
measure. The countable footprints below are only a measure cover; no
prelimit map or actual equation domain is cut off. It suffices that the
true radius-two mass tends to zero at every fixed longitudinal offset.
The main extraction, original varying datum, full paths and both rail
labels are unchanged. Chord completion is invoked only on this SAME
unpunctured auxiliary map. It is not fixed-K synthesis.

The actual retained endpoint-regime producer is supplied by the next
original-holder root, not postulated as a theorem about an unrelated
stationary chart. The zero-energy rigidity is the public original
ContinuationStrip theorem.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Private.OriginalMovingUnpuncturedZeroChord

open JainFirst.Floer JainFirst.StripCompactness
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Private.OriginalMovingDependentWindowDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "R2" => ℝ × ℝ
local notation "L" => Complex.equivRealProdCLM

/-- Genuine original radius-two footprints at integer translates cover
the whole original closed strip, including its two physical rails. -/
theorem original_integer_footprints_cover :
    closedStrip ⊆ ⋃ j : ℤ, shiftedContinuationWindow (j : ℝ) disc := by
  intro q hq
  let j : ℤ := Int.floor q.1
  have hj₀ : (j : ℝ) ≤ q.1 := Int.floor_le q.1
  have hj₁ : q.1 < (j : ℝ)+1 := Int.floor_le_iff.mp (le_refl j)
  let y : R2 := q - ((j : ℝ),0)
  have hre : ((L).symm y).re = q.1-(j : ℝ) := by
    simp [Complex.equivRealProdCLM_symm_apply,y]
  have him : ((L).symm y).im = q.2 := by
    simp [Complex.equivRealProdCLM_symm_apply,y]
  have hnorm : ‖(L).symm y‖ ≤ (2 : ℝ) := by
    calc
      _ ≤ |((L).symm y).re| + |((L).symm y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = (q.1-(j : ℝ))+q.2 := by
        rw [hre,him,abs_of_nonneg (sub_nonneg.mpr hj₀),abs_of_nonneg hq.1]
      _ ≤ 2 := by linarith [hq.2]
  refine mem_iUnion.2 ⟨j,y,?_,sub_add_cancel q ((j : ℝ),0)⟩
  refine ⟨(L).symm y,?_,ContinuousLinearEquiv.apply_symm_apply L y⟩
  constructor
  · have hqRail : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1,hq.2⟩
    simpa only [StripCompactness.complexStrip, Set.mem_ofPred_eq, him] using hqRail
  · simpa only [mem_closedBall,dist_zero_right] using hnorm

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M}
  {input output : ℕ → C(ChordInterval,M)}

/-- Translation of the literal integration footprint only. No map or
density is replaced; addition is in the original physical source. -/
theorem original_shifted_footprint_integral_eq_mass
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    (n : ℕ) (a r : ℝ) :
    (∫ q in shiftedContinuationWindow r disc,
      continuationDensity (D n) (u n).map (q+(a,0))) = mass u n (a+r) := by
  have hSet : shiftedContinuationWindow a (shiftedContinuationWindow r disc) =
      shiftedContinuationWindow (a+r) disc := by
    unfold shiftedContinuationWindow
    rw [Set.image_image]
    congr 1
    funext q
    ext <;> simp; ring
  calc
    _ = ∫ q in shiftedContinuationWindow a (shiftedContinuationWindow r disc),
        continuationDensity (D n) (u n).map q :=
      shiftedContinuationWindow_integral (u n) a _
    _ = ∫ q in shiftedContinuationWindow (a+r) disc,
        continuationDensity (D n) (u n).map q := by rw [hSet]
    _ = mass u n (a+r) := by
      simpa only [mass] using (shiftedContinuationWindow_integral (u n) (a+r) disc).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Zero original footprint mass at all fixed offsets forces the SAME
unpunctured auxiliary map to be a complete chord, with full transverse
path convergence. No whole prelimit energy budget is required. -/
theorem same_unpunctured_original_band_is_complete_zero_energy_chord
    (hf : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    (a : ℕ → ℝ)
    {P : StripData form} {L₀ K : Set M} (hK : IsCompact K)
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P)
      (fun _ ↦ L₀) (fun _ ↦ U) P P L₀ U L₀ U)
    {v : ℂ → M}
    (hLim : NativeEscapingLimit P L₀ U K
      (fun n ↦ shiftedComplexMap (u n) (a n)) ∅ v)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q,
        z.1+a n ∈ exactEndpointLocus (D n) P (low n) (fun _ ↦ U) L₀ U)
    (hMass : ∀ r : ℝ,
      Tendsto (fun n ↦ mass u n (a n+r)) atTop (𝓝 0)) :
    ∃ x : HamiltonianChord P L₀ U,
      (∀ q ∈ closedStrip, (v ∘ (L).symm) q = x.val (chordParameter q.2)) ∧
      Tendsto (fun n ↦ slice (u n) (a n)) atTop (𝓝 x.val) := by
  obtain ⟨hvs,hvconv,-⟩ := dependent_native_escaping_real_readout u a hLim
  have hRU : realUnpunctured (∅ : Finset R2) = closedStrip := by simp [realUnpunctured]
  rw [hRU] at hvs hvconv
  let e : R2 → ℝ := continuationLimitDensity (ContinuationData.ofStripData P) (v ∘ (L).symm)
  have hDens (q : R2) (hq : q ∈ openStrip) :
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q+(a n,0)))
        atTop (𝓝 (e q)) := by
    simpa only [e] using
      (dependent_native_escaping_density_readout hf u a hLim hExact (q := q) ⟨hq,by simp⟩)
  have hWin (j : ℤ) :
      ∀ᵐ q ∂volume.restrict (shiftedContinuationWindow (j : ℝ) disc), e q = 0 := by
    let Q : Set R2 := shiftedContinuationWindow (j : ℝ) disc
    have hQM : MeasurableSet Q :=
      shiftedContinuationWindow_measurable _ disc_compact.measurableSet
    have hQS : Q ⊆ closedStrip :=
      shiftedContinuationWindow_subset_closedStrip _ disc_strip
    have hlim : ∀ᵐ q ∂volume.restrict Q,
        Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q+(a n,0)))
          atTop (𝓝 (e q)) := by
      rw [ae_restrict_iff' hQM]
      filter_upwards [closedStrip_ae_le_openStrip hQS] with q hq hqQ
      exact hDens q (hq hqQ)
    have hm : Tendsto (fun n ↦ ∫ q in Q,
        continuationDensity (D n) (u n).map (q+(a n,0))) atTop (𝓝 0) :=
      (hMass (j : ℝ)).congr fun n ↦
        (original_shifted_footprint_integral_eq_mass u n (a n) (j : ℝ)).symm
    exact (dependent_original_window_mass_zero_of_density_limit u a hQM hQS hlim hm).2.2
  have hae : ∀ᵐ q ∂volume.restrict openStrip, e q = 0 := by
    refine ae_restrict_of_ae_restrict_of_subset
      (fun q hq ↦ original_integer_footprints_cover (Ioo_subset_Icc_self hq)) ?_
    rw [ae_restrict_iUnion_iff]
    exact hWin
  have hfin : IntegrableOn e openStrip :=
    (integrable_zero R2 ℝ (volume.restrict openStrip)).congr (hae.mono fun q hq ↦ hq.symm)
  have hzero : (∫ q in openStrip, e q) = 0 := by
    rw [integral_congr_ae hae]
    simp
  have hEq (q : R2) (hq : q ∈ openStrip) :
      ContinuationEquationAt (ContinuationData.ofStripData P) (v ∘ (L).symm) q :=
    continuationEquationAt_ofStripData_of_floer (hLim.2.2.2.2.2.1 q hq (by simp))
  have hQC (q : R2) (hq : q ∈ closedStrip) :
      (L).symm q ∈ complexUnpunctured (∅ : Finset R2) := by
    refine ⟨?_,by simp⟩
    have hqRail : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1,hq.2⟩
    simpa only [StripCompactness.complexStrip, Set.mem_ofPred_eq,
      Complex.equivRealProdCLM_symm_apply_im] using hqRail
  have hlo (q : R2) (hq : q ∈ closedStrip) (h0 : q.2 = 0) :
      (v ∘ (L).symm) q ∈ L₀ :=
    hLim.2.2.2.1 _ (hQC q hq)
      (by rw [Complex.equivRealProdCLM_symm_apply_im]; exact h0)
  have hup (q : R2) (hq : q ∈ closedStrip) (h1 : q.2 = 1) :
      (v ∘ (L).symm) q ∈ U :=
    hLim.2.2.2.2.1 _ (hQC q hq)
      (by rw [Complex.equivRealProdCLM_symm_apply_im]; exact h1)
  have himg : (v ∘ (L).symm) '' closedStrip ⊆ K := by
    rintro _ ⟨q,hq,rfl⟩
    exact hLim.2.1 (hQC q hq)
  have hcpt : IsCompact (closure ((v ∘ (L).symm) '' closedStrip)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal himg hK.isClosed)
  have hden : continuationRawDensity (ContinuationData.ofStripData P) (v ∘ (L).symm) = e := by
    funext q
    dsimp only [e]
    rw [JainFirst.Unconditional.ContinuationChordEnds.continuationRawDensity_eq,
      JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationLimitDensity_eq_native]
  have hfinRaw : IntegrableOn
      (continuationRawDensity (ContinuationData.ofStripData P) (v ∘ (L).symm)) openStrip := by
    rw [hden]
    exact hfin
  obtain ⟨xNeg,xPos,V,-,-,hmap,-,henergy⟩ := hLLE _ hvs hEq hlo hup hcpt hfinRaw
  have hV0 : V.energy = 0 := by
    have henergy' : V.energy = ∫ q in openStrip, e q := by
      simpa only [hden] using henergy
    exact henergy'.trans hzero
  have hconst := V.map_eq_output_of_energy_eq_zero hV0
  have hRead (q : R2) (hq : q ∈ closedStrip) :
      (v ∘ (L).symm) q = xNeg.val (chordParameter q.2) := by
    rw [← hmap q hq]
    exact hconst _
  have hunif : TendstoUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map))
      (v ∘ (L).symm) atTop ({0} ×ˢ Icc (0 : ℝ) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1 (hvconv.mono fun q hq ↦ hq.2)
  refine ⟨xNeg,hRead,tendsto_of_tendstoUniformlyOn_segment hunif ?_ ?_⟩
  · intro n t
    simp only [slice_apply_eq_stripMap,stripMap_compactStripShift,zero_add]
  · intro t
    simpa only [chordParameter_coe] using (hRead (0,(t : ℝ)) t.2).symm

/-- The complete-chord readback contradicts an alleged bad slice on
this SAME auxiliary subsequence. This is only the contradiction leaf,
not a new extraction or a uniform near-set terminal. -/
theorem not_bad_slices_of_same_unpunctured_original_band
    (hf : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    (a : ℕ → ℝ)
    {P : StripData form} {L₀ K : Set M} (hK : IsCompact K)
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P)
      (fun _ ↦ L₀) (fun _ ↦ U) P P L₀ U L₀ U)
    {v : ℂ → M}
    (hLim : NativeEscapingLimit P L₀ U K
      (fun n ↦ shiftedComplexMap (u n) (a n)) ∅ v)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q,
        z.1+a n ∈ exactEndpointLocus (D n) P (low n) (fun _ ↦ U) L₀ U)
    (hMass : ∀ r : ℝ, Tendsto (fun n ↦ mass u n (a n+r)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hBad : ∀ n (x : HamiltonianChord P L₀ U), ε ≤ dist (slice (u n) (a n)) x.val) :
    False := by
  obtain ⟨x,-,hx⟩ := same_unpunctured_original_band_is_complete_zero_energy_chord
    hf u a hK hLLE hLim hExact hMass
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.1 hx ε hε).exists
  exact (not_lt_of_ge (hBad n x)) hn

end JainFirst.Private.OriginalMovingUnpuncturedZeroChord

/-- info: 'JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_integer_footprints_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_integer_footprints_cover

/-- info: 'JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_shifted_footprint_integral_eq_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_shifted_footprint_integral_eq_mass

/-- info: 'JainFirst.Private.OriginalMovingUnpuncturedZeroChord.same_unpunctured_original_band_is_complete_zero_energy_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingUnpuncturedZeroChord.same_unpunctured_original_band_is_complete_zero_energy_chord

/-- info: 'JainFirst.Private.OriginalMovingUnpuncturedZeroChord.not_bad_slices_of_same_unpunctured_original_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingUnpuncturedZeroChord.not_bad_slices_of_same_unpunctured_original_band

