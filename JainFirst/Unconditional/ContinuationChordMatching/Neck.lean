module

public import JainFirst.Unconditional.ContinuationChordMatching.Generic
public import JainFirst.Unconditional.ContinuationChordEnds.Families
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NoSpuriousStationaryLevel
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Floer.ContinuationZeroEnergy
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.StripCompactnessRescaling

/-!
# The slices of a long continuation neck are close to complete chords

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The ordered-levels extraction (`continuation-maps--ordered-levels`) retains, on its one subsequence
`σ = S.subsequence` with its ordered centres `c i = S.centre i` (one of them the zero centre), the vanishing of
the original continuation energy on every fixed compact window whose shifts escape all selected centres. Here
this clause is turned into the statement used for matching:

`eventually_slice_near_chord`: on each side `b` of the zero centre, for every `ε > 0` there is a radius `R`
such that eventually every slice `slice (u (σ n)) s` with `s` on side `b` and at distance at least `R` from all
centres is within `ε` of a complete chord of the end datum of that side.

The proof is the manuscript argument (vanishing neck energy, small-energy closeness to chords, chords of a
zero-energy limit), carried out by compactness: a sequence of bad points escapes all centres, hence into the
exact collar of the end datum; the producers' escaping-limit theorem for that end (`hEsc`: the form of
`compact_selected_escaping_limits` / `retained_cylindrical_escaping_limits`, proved through the endpoint window
passage `EscapingEndpointPassageAt`, which contains the small-energy gradient estimate) gives a locally
convergent subsequence of the translated strips; it has no concentration point, since every window mass around
the bad points tends to zero; its limit has zero energy (Fatou on windows, `shiftedContinuationWindow_limit_fatou`,
with the density readout `native_escaping_density_readout`); the chord-end statement of the end datum (`hLLE`)
and zero-energy rigidity (`ContinuationStrip.map_eq_output_of_energy_eq_zero`) show that the limit is a complete
chord at every longitudinal position; uniform convergence on the transverse segment contradicts the choice of the
points. No subsequence, centre or level of the extraction is changed: the bad points and their subsequences
only enter the proof by contradiction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

section Slices

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The slice of a continuation strip at the longitudinal coordinate `s`: the path `t ↦ u(s, t)` on the
chord interval. -/
def slice (w : ContinuationStrip D lower upper input output) (s : ℝ) : C(ChordInterval, M) :=
  w.map.curry (stripParameter s)

theorem slice_apply (w : ContinuationStrip D lower upper input output) (s : ℝ) (t : ChordInterval) :
    slice w s t = w.map (stripParameter s, t) := rfl

theorem slice_apply_eq_stripMap (w : ContinuationStrip D lower upper input output) (s : ℝ)
    (t : ChordInterval) : slice w s t = stripMap w.map (s, (t : ℝ)) := by
  rw [slice_apply, stripMap, chordParameter_coe]

theorem continuous_slice (w : ContinuationStrip D lower upper input output) : Continuous (slice w) :=
  w.map.curry.continuous.comp continuous_stripParameter

/-- The slices converge to the output chord at `-∞`. -/
theorem tendsto_slice_atBot (w : ContinuationStrip D lower upper input output) :
    Tendsto (slice w) atBot (𝓝 output) := by
  have h := (w.map.curry.continuous.tendsto chordStart).comp stripParameter_tendsto_atBot
  have h0 : w.map.curry chordStart = output := by
    ext t
    exact w.atOutput t
  rw [h0] at h
  exact h

/-- The slices converge to the input chord at `+∞`. -/
theorem tendsto_slice_atTop (w : ContinuationStrip D lower upper input output) :
    Tendsto (slice w) atTop (𝓝 input) := by
  have h := (w.map.curry.continuous.tendsto chordFinish).comp stripParameter_tendsto_atTop
  have h0 : w.map.curry chordFinish = input := by
    ext t
    exact w.atInput t
  rw [h0] at h
  exact h

/-- Uniform convergence of maps on the transverse segment at `s` gives convergence of slices. -/
theorem tendsto_of_tendstoUniformlyOn_segment {F : ℕ → R2 → M} {f : R2 → M} {s : ℝ}
    (h : TendstoUniformlyOn F f atTop ({s} ×ˢ Icc (0 : ℝ) 1))
    {g : ℕ → C(ChordInterval, M)} (hg : ∀ n (t : ChordInterval), g n t = F n (s, (t : ℝ)))
    {γ : C(ChordInterval, M)} (hγ : ∀ t : ChordInterval, γ t = f (s, (t : ℝ))) :
    Tendsto g atTop (𝓝 γ) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)] with n hn
  have hle : dist (g n) γ ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro t
    rw [hg, hγ, dist_comm]
    exact (hn (s, (t : ℝ)) ⟨rfl, t.2⟩).le
  linarith

end Slices

section Neck

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The Floer equation of an autonomous datum, read in complex coordinates, is the intrinsic equation of its
length-independent continuation datum. -/
theorem continuationEquationAt_ofStripData_of_floer {P : StripData form} {v : ℂ → M} {z : R2}
    (h : FloerEquationAt P v z) :
    ContinuationEquationAt (ContinuationData.ofStripData P) (realRead v) z := by
  have hK := ofStripData_exactOnStripData P (univ : Set ℝ)
  rw [continuationEquationAt_iff]
  have hH : (fun x ↦ (ContinuationData.ofStripData P).hamiltonian (z, x)) =
      fun x ↦ P.hamiltonian (z.2, x) :=
    funext fun x ↦ hK.hamiltonian z.1 (mem_univ _) z.2 x
  have hJ : (ContinuationData.ofStripData P).complexStructure.tangentEndomorphism (z, realRead v z) =
      P.complexStructure.tangentEndomorphism (z.2, realRead v z) :=
    hK.complexStructure z.1 (mem_univ _) z.2 (realRead v z)
  rw [hH, hJ]
  exact h

private theorem mem_complexUnpunctured_empty {z : R2} (hz : z ∈ closedStrip) :
    Complex.equivRealProdCLM.symm z ∈ complexUnpunctured (∅ : Finset R2) := by
  refine ⟨?_, ?_⟩
  · change (Complex.equivRealProdCLM.symm z).im ∈ Icc (0 : ℝ) 1
    rw [Complex.equivRealProdCLM_symm_apply_im]
    exact hz
  · simp

/-- **Slices of the neck are near complete chords.** For the given continuation sequence `u`, subsequence
`σ` and centres `c` (one of them, `k`, identically zero) with the vanishing escaping-window clause `hres` of the
ordered-levels extraction, and for the end datum `P` of side `b` (exact on the ray `hRay`, with the published
escaping-limit theorem `hEsc` of the ordered-levels producers for that end and the compact region `K` of its
limits, and the chord-end completion `hLLE` of its finite-energy limit levels, the statement of
`continuation-maps--central-level-chord-ends` for the autonomous datum): for every `ε > 0` there
is `R` such that eventually every slice at a point `s` of side `b` at distance at least `R` from all centres is
within `ε` of a complete chord of `P`. -/
theorem eventually_slice_near_chord (hf : form.IsNondegenerate) {P : StripData form}
    {L₀ L₁ : Set M}
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P) (fun _ ↦ L₀) (fun _ ↦ L₁) P P
      L₀ L₁ L₀ L₁)
    {K : Set M} (hK : IsCompact K) (b : Bool) {r : ℝ}
    (hRay : (if b then Ici r else Iic r) ⊆ exactEndpointLocus D P lower upper L₀ L₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hEsc : ∀ (w : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ),
      Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ}, (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    (u : ℕ → ContinuationStrip D lower upper input output) {Bd : ℝ}
    (hBd : ∀ n, (u n).energy ≤ Bd)
    {σ : ℕ → ℕ} {N : ℕ} (c : Fin (N + 1) → ℕ → ℝ) (k : Fin (N + 1)) (hk : ∀ n, c k n = 0)
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - c i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (σ n) (a n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, (if b then 0 < s else s < 0) →
      (∀ i, R ≤ |s - c i n|) →
      ∃ x : HamiltonianChord P L₀ L₁, dist (slice (u (σ n)) s) x.val < ε := by
  intro ε hε
  by_contra hbad
  push Not at hbad
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently fun m : ℕ ↦ hbad (m : ℝ)
  choose a haSide haFar haBad using hφP
  -- the bad shifts escape every centre, hence to the end of side `b`
  have haEsc (i : Fin (N + 1)) : Tendsto (fun m ↦ |a m - c i (φ m)|) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ haFar m i) tendsto_natCast_atTop_atTop
  have haAbs : Tendsto (fun m ↦ |a m|) atTop atTop := by
    have h := haEsc k
    simp only [hk, sub_zero] at h
    exact h
  have haTend : Tendsto a atTop (if b then atTop else atBot) := by
    cases b with
    | true =>
      have hpos (m : ℕ) : 0 < a m := by simpa using haSide m
      show Tendsto a atTop atTop
      exact haAbs.congr fun m ↦ abs_of_pos (hpos m)
    | false =>
      have hneg (m : ℕ) : a m < 0 := by simpa using haSide m
      have h := tendsto_neg_atTop_atBot.comp haAbs
      show Tendsto a atTop atBot
      refine h.congr fun m ↦ ?_
      simp only [comp_apply, abs_of_neg (hneg m), neg_neg]
  have hExact := eventually_exact_endpoint_windows_of_escape b hRay haTend
  -- every compact window around the bad shifts has vanishing mass
  have hMass (W : Set R2) (hW : IsCompact W) (hWS : W ⊆ closedStrip) :
      Tendsto (fun m ↦ continuationNativeWindowMass u W (σ (φ m)) (a m)) atTop (𝓝 0) :=
    tendsto_zero_of_escaping_subsequence c (fun n s ↦ continuationNativeWindowMass u W (σ n) s)
      (hres W hW hWS) hφ haEsc
  have hS : IsClosed (closedStrip : Set R2) := isClosed_Icc.preimage continuous_snd
  -- the published escaping limit along a further subsequence
  obtain ⟨τ, Z, v, hτ, hconc, hLim⟩ := hEsc (fun m ↦ u (σ (φ m))) a haTend (fun m ↦ hBd _)
  -- no concentration point: every window mass around the bad shifts tends to zero
  have hZ : Z = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hW : IsCompact (closedBall z 1 ∩ closedStrip) := (isCompact_closedBall _ _).inter_right hS
    have h1 := hconc z hz 1 one_pos
    have h2 := ((hMass _ hW inter_subset_right).comp hτ.tendsto_atTop).eventually (gt_mem_nhds hε₀)
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    have hle : (∫ q in relativeBall z 1,
        continuationDensity D (u (σ (φ (τ m)))).map (q + (a (τ m), 0))) ≤
        continuationNativeWindowMass u (closedBall z 1 ∩ closedStrip) (σ (φ (τ m))) (a (τ m)) := by
      rw [shiftedContinuationWindow_integral]
      exact continuationNativeWindowMass_mono u (Q := relativeBall z 1) hW.isClosed.measurableSet
        inter_subset_right (fun q hq ↦ ⟨ball_subset_closedBall hq.1, hq.2⟩) _ _
    have hm2' : continuationNativeWindowMass u (closedBall z 1 ∩ closedStrip) (σ (φ (τ m)))
        (a (τ m)) < ε₀ := hm2
    linarith
  subst hZ
  obtain ⟨hvs, hvconv, -⟩ := native_escaping_real_readout (fun m ↦ u (σ (φ (τ m))))
    (fun m ↦ a (τ m)) hLim
  have hRU : realUnpunctured (∅ : Finset R2) = closedStrip := by simp [realUnpunctured]
  rw [hRU] at hvs hvconv
  have hExactτ : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ m in atTop, ∀ z ∈ Q,
      z.1 + a (τ m) ∈ exactEndpointLocus D P lower upper L₀ L₁ :=
    fun Q hQ hQS ↦ hτ.tendsto_atTop.eventually (hExact Q hQ hQS)
  -- its density is the pointwise limit of the original densities
  let e : R2 → ℝ := continuationLimitDensity (ContinuationData.ofStripData P)
    (v ∘ Complex.equivRealProdCLM.symm)
  have hDens (q : R2) (hq : q ∈ openStrip) :
      Tendsto (fun m ↦ continuationDensity D (u (σ (φ (τ m)))).map (q + (a (τ m), 0))) atTop
        (𝓝 (e q)) :=
    native_escaping_density_readout hf (fun m ↦ u (σ (φ (τ m))))
      (fun m ↦ a (τ m)) hLim hExactτ ⟨hq, by simp⟩
  have he_nonneg (q : R2) (hq : q ∈ openStrip) : 0 ≤ e q := by
    refine ge_of_tendsto' (hDens q hq) fun m ↦ (u (σ (φ (τ m)))).density_nonneg ?_
    change q.2 + 0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact hq
  -- Fatou on every window: the limit has zero energy
  have hWin (T : ℝ) : (∫ q in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, e q) = 0 ∧
      IntegrableOn e (Icc (-T) T ×ˢ Icc (0 : ℝ) 1) := by
    have hWm : MeasurableSet (Icc (-T) T ×ˢ Icc (0 : ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
    have hWS : Icc (-T) T ×ˢ Icc (0 : ℝ) 1 ⊆ closedStrip := fun q hq ↦ hq.2
    have hWc : IsCompact (Icc (-T) T ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hlim : ∀ᵐ q ∂volume.restrict (Icc (-T) T ×ˢ Icc (0 : ℝ) 1),
        Tendsto (fun m ↦ continuationDensity D (u (σ (φ (τ m)))).map (q + (a (τ m), 0))) atTop
          (𝓝 (e q)) := by
      rw [ae_restrict_iff' hWm]
      filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
      exact hDens q (hq hqW)
    obtain ⟨hInt, hnn, hle⟩ := shiftedContinuationWindow_limit_fatou
      (fun m ↦ u (σ (φ (τ m)))) (fun m ↦ a (τ m)) hWm hWS hlim (B := Bd)
      (Eventually.of_forall fun m ↦ hBd _)
    have hm0 : Tendsto (fun m ↦ ∫ q in shiftedContinuationWindow (a (τ m)) (Icc (-T) T ×ˢ Icc (0 : ℝ) 1),
        continuationDensity D (u (σ (φ (τ m)))).map q) atTop (𝓝 0) :=
      (hMass _ hWc hWS).comp hτ.tendsto_atTop
    have hliminf : liminf (fun m ↦ ENNReal.ofReal (∫ q in shiftedContinuationWindow (a (τ m))
        (Icc (-T) T ×ˢ Icc (0 : ℝ) 1), continuationDensity D (u (σ (φ (τ m)))).map q)) atTop = 0 := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hm0
      rw [ENNReal.ofReal_zero] at h
      exact h.liminf_eq
    rw [hliminf, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact ⟨le_antisymm hle hnn, hInt⟩
  have hae : ∀ᵐ q ∂volume.restrict openStrip, e q = 0 := by
    have hcover : openStrip ⊆ ⋃ T : ℕ, Icc (-(T : ℝ)) T ×ˢ Icc (0 : ℝ) 1 := by
      intro q hq
      obtain ⟨T, hT⟩ := exists_nat_ge |q.1|
      exact mem_iUnion.2 ⟨T, ⟨abs_le.1 hT, Ioo_subset_Icc_self hq⟩⟩
    refine ae_restrict_of_ae_restrict_of_subset hcover ?_
    rw [ae_restrict_iUnion_iff]
    intro T
    obtain ⟨h0, hI⟩ := hWin T
    have hWm : MeasurableSet (Icc (-(T : ℝ)) T ×ˢ Icc (0 : ℝ) 1) :=
      measurableSet_Icc.prod measurableSet_Icc
    have hWS : Icc (-(T : ℝ)) T ×ˢ Icc (0 : ℝ) 1 ⊆ closedStrip := fun q hq ↦ hq.2
    have hnn : 0 ≤ᵐ[volume.restrict (Icc (-(T : ℝ)) T ×ˢ Icc (0 : ℝ) 1)] e := by
      rw [EventuallyLE, ae_restrict_iff' hWm]
      filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
      exact he_nonneg q (hq hqW)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 h0
  have hfin : IntegrableOn e openStrip :=
    (integrable_zero R2 ℝ (volume.restrict openStrip)).congr (hae.mono fun q hq ↦ hq.symm)
  have hzero : (∫ q in openStrip, e q) = 0 := by
    rw [integral_congr_ae hae]
    simp
  -- the chord-end theorem and zero-energy rigidity: the limit is a complete chord
  have hEq (z : R2) (hz : z ∈ openStrip) :
      ContinuationEquationAt (ContinuationData.ofStripData P) (v ∘ Complex.equivRealProdCLM.symm) z :=
    continuationEquationAt_ofStripData_of_floer (hLim.2.2.2.2.2.1 z hz (by simp))
  have hlo (z : R2) (hz : z ∈ closedStrip) (h0 : z.2 = 0) :
      (v ∘ Complex.equivRealProdCLM.symm) z ∈ L₀ :=
    hLim.2.2.2.1 _ (mem_complexUnpunctured_empty hz)
      (by rw [Complex.equivRealProdCLM_symm_apply_im]; exact h0)
  have hup (z : R2) (hz : z ∈ closedStrip) (h1 : z.2 = 1) :
      (v ∘ Complex.equivRealProdCLM.symm) z ∈ L₁ :=
    hLim.2.2.2.2.1 _ (mem_complexUnpunctured_empty hz)
      (by rw [Complex.equivRealProdCLM_symm_apply_im]; exact h1)
  have himg : (v ∘ Complex.equivRealProdCLM.symm) '' closedStrip ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact hLim.2.1 (mem_complexUnpunctured_empty hz)
  have hcpt : IsCompact (closure ((v ∘ Complex.equivRealProdCLM.symm) '' closedStrip)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal himg hK.isClosed)
  obtain ⟨xNeg, xPos, U, -, -, hmap, -, henergy⟩ := hLLE _ hvs hEq hlo hup hcpt hfin
  have hU0 : U.energy = 0 := henergy.trans hzero
  have hconst := U.map_eq_output_of_energy_eq_zero hU0
  have hv0 (t : ChordInterval) : (v ∘ Complex.equivRealProdCLM.symm) (0, (t : ℝ)) = xNeg.val t := by
    rw [← hmap (0, (t : ℝ)) t.2]
    show U.map (stripParameter 0, chordParameter (t : ℝ)) = xNeg.val t
    rw [hconst, chordParameter_coe]
  -- uniform convergence on the transverse segment contradicts the choice of the bad points
  have hunif : TendstoUniformlyOn
      (fun m ↦ stripMap (compactStripShift (a (τ m)) (u (σ (φ (τ m)))).map))
      (v ∘ Complex.equivRealProdCLM.symm) atTop ({0} ×ˢ Icc (0 : ℝ) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1
      (hvconv.mono fun q hq ↦ hq.2)
  have hconv := tendsto_of_tendstoUniformlyOn_segment hunif
    (g := fun m ↦ slice (u (σ (φ (τ m)))) (a (τ m)))
    (fun m t ↦ by simp only [slice_apply_eq_stripMap, stripMap_compactStripShift, zero_add])
    (fun t ↦ (hv0 t).symm)
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 hconv ε hε).exists
  exact (not_lt_of_ge (haBad (τ m) xNeg)) hm

end Neck

end JainFirst.Unconditional.ContinuationChordMatching
