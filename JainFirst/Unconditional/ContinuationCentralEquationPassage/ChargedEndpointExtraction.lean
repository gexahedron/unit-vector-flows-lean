module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingProfileRefinement
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingLevelCharges
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.V4.PairExistence.StripChordDecay

/-! The retained escape refinement is charged either by a genuine
puncture or by the energy of its actual nonstationary autonomous strip.
All charges are read on fixed physical windows of the original sequence. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 ContinuationEndWindowPassage Extraction.SmallEnergy
open StripCompactness EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {L₀ L₁ K : Set M}

local notation "R2" => (ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "ρ" P:max v:max => continuationLimitDensity (ContinuationData.ofStripData P)
  (v ∘ Complex.equivRealProdCLM.symm)

/-- The positive-energy, unpunctured limit in its supplied confined
native geometry is represented by a full **original** autonomous strip.
The represented map and its energy both agree with the exact limit. -/
def NativeUnpuncturedTailRealization (P : StripData form) (L₀ L₁ K : Set M) : Prop :=
  ∀ v : ℂ → M, ContMDiffOn IC I ∞ v complexStrip → MapsTo v complexStrip K →
    (∀ z ∈ complexStrip, z.im = 0 → v z ∈ L₀) →
    (∀ z ∈ complexStrip, z.im = 1 → v z ∈ L₁) →
    (∀ q ∈ openStrip, FloerEquationAt P v q) →
    IntegrableOn (ρ P v) closedStrip → (0 < ∫ q in closedStrip, (ρ P v) q) →
    ∃ (i o : HamiltonianChord P L₀ L₁) (w : Strip P i o),
      EqOn w.complexMap v complexStrip ∧ w.energy = ∫ q in closedStrip, (ρ P v) q

/-- Sequence-aware realization: the exact signed collar, physical
sequence and convergent native jets remain available to prove full
asymptotics. This is stronger data than the bare limiting map. -/
def NativeUnpuncturedTailSequenceRealization (P : StripData form) (L₀ L₁ K : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) : Prop :=
  ∀ (σ : ℕ → ℕ) (a : ℕ → ℝ) (v : ℂ → M), StrictMono σ →
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ᶠ n in atTop, ∀ q ∈ W,
      q.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁) →
    NativeEscapingLimit P L₀ L₁ K
      (fun n ↦ shiftedComplexMap (u (σ n)) (a n)) ∅ v →
    IntegrableOn (ρ P v) closedStrip → (0 < ∫ q in closedStrip, (ρ P v) q) →
    ∃ (i o : HamiltonianChord P L₀ L₁) (w : Strip P i o),
      EqOn w.complexMap v complexStrip ∧ w.energy = ∫ q in closedStrip, (ρ P v) q

/-- A direct realization of the exact limit may be used without the
additional information about its originating sequence. -/
theorem NativeUnpuncturedTailRealization.toSequence
    {u : ℕ → ContinuationStrip D lower upper input output}
    (h : NativeUnpuncturedTailRealization P L₀ L₁ K) :
    NativeUnpuncturedTailSequenceRealization P L₀ L₁ K u := by
  intro σ a v _ _ hlim hInt hPos
  obtain ⟨hs,hK,_,hL,hU,hEq,_⟩ := hlim
  have hFull : complexUnpunctured (∅ : Finset R2) = complexStrip := by
    simp [complexUnpunctured]
  rw [hFull] at hs hK hL hU
  exact h v hs hK hL hU (fun q hq ↦ hEq q hq (by simp)) hInt hPos

/-- Positive energy excludes stationarity for the original Hamiltonian
strip itself, independently of any normalized or gauged representative. -/
theorem native_tail_nonstationary_of_energy_pos {i o : HamiltonianChord P L₀ L₁}
    (w : Strip P i o) (hEnergy : 0 < w.energy) : w.Nonstationary := by
  by_contra hw
  have hMap : w.map = (chordStationaryStrip P i).map := by
    apply compactStripMap_ext
    intro s t
    have h := w.stripMap_eq_chord_of_not_nonstationary hw false (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change w.map (stripParameter s, chordParameter (t : ℝ)) = i.val (chordParameter (t : ℝ)) at h
    change w.map (stripParameter s, t) = i.val t
    simpa only [ht] using h
  have hwE : w.energy = 0 := by
    unfold Strip.energy
    rw [hMap]
    exact chordStationaryStrip_energy P i
  exact hEnergy.ne' hwE

variable [I.Boundaryless] [FiniteDimensional ℝ E]

/-- At each actual signed endpoint a puncture pays the concentration
threshold without a global limit realization. If no puncture occurs, the
positive mass of the proposed centre yields positive finite limit energy;
the actual full-strip realization and original energy gap then pay the same
common charge, independent of how small the original detection mass was. -/
theorem native_escaping_profile_of_sequence_limit
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ℕ → ℝ) (positive : Bool) (ha : Tendsto a atTop (if positive then atTop else atBot))
    {δ A χ : ℝ} (hχδ : χ ≤ δ) (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset R2) (v : ℂ → M)
    (hExact : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ᶠ n in atTop, ∀ q ∈ W,
      q.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁)
    (hZ : (Z : Set R2) ⊆ closedStrip) (hCost : (Z.card : ℝ) * δ ≤ A)
    (hConc : ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ q in relativeBall z r, continuationDensity D (u (σ n)).map (q + (a n, 0)))
    (hlim : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u (σ n)) (a n)) Z v)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip) {d : ℝ} (hd : 0 < d)
    (hPersist : ∀ᶠ n in atTop, d ≤ continuationNativeWindowMass u W (σ n) (a n))
    (hRealize : NativeUnpuncturedTailSequenceRealization P L₀ L₁ K u)
    (hGap : ∀ (i o : HamiltonianChord P L₀ L₁) (w : Strip P i o), w.Nonstationary → χ < w.energy) :
    ∃ (Q : Set R2) (R : ℝ), NativeEscapingProfile P L₀ L₁ K u σ a positive δ A χ Z v Q R := by
  let u' : ℕ → ContinuationStrip D lower upper input output := u ∘ σ
  have hPay : ∃ (Q : Set R2) (R : ℝ), NativeEscapingWindowCharge u σ a χ Q R := by
    by_cases hZ₀ : Z = ∅
    · subst Z
      have hNative := hlim
      obtain ⟨hs,_,hv,_,_,_,hj⟩ := hlim
      have hFull : complexUnpunctured (∅ : Finset R2) = complexStrip := by
        simp [complexUnpunctured]
      rw [hFull] at hs hv hj
      let S := exactEndpointLocus D P lower upper L₀ L₁
      have hCoe : D.ExactOnStripData P S := exactEndpointLocus_coefficients D P lower upper L₀ L₁
      have hAt (q : R2) (hq : q ∈ openStrip) : ∀ᶠ n in atTop, q.1 + a n ∈ S :=
        (hExact {q} isCompact_singleton (singleton_subset_iff.2 (Ioo_subset_Icc_self hq))).mono
          fun _ h ↦ h q (mem_singleton _)
      have hWin (Q : Set R2) (hQ : IsCompact Q) (hQS : Q ⊆ closedStrip) :
          ∀ᶠ n in atTop, ∀ q ∈ Q ∩ openStrip, q.1 + a n ∈ S :=
        (hExact Q hQ hQS).mono fun _ h q hq ↦ h q hq.1
      have hlower : ENNReal.ofReal d ≤ limsup
          (fun n ↦ ENNReal.ofReal (continuationNativeWindowMass u' W n (a n))) atTop :=
        le_limsup_of_frequently_le' ((hPersist.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h).frequently)
      have hp := (ENNReal.ofReal_pos.mpr hd).trans_le hlower
      obtain ⟨hInt,hPos⟩ := unpunctured_autonomous_complex_limit_pos_energy_of_window_limsup
        hω u' a hCoe v hs hv hj hAt hW hWS (hWin W hW hWS)
        (Eventually.of_forall fun n ↦ hA (σ n)) hp
      obtain ⟨i,o,w,_,hwE⟩ := hRealize σ a v hσ hExact hNative hInt hPos
      have hwN := native_tail_nonstationary_of_energy_pos w (hwE.symm ▸ hPos)
      have hLarge : χ < ∫ q in closedStrip, (ρ P v) q := hwE ▸ hGap i o w hwN
      have hMass (Q : Set R2) (hQ : IsCompact Q) (hQS : Q ⊆ closedStrip) :
          Tendsto (fun n ↦ continuationNativeWindowMass u' Q n (a n)) atTop
            (𝓝 (∫ q in Q, (ρ P v) q)) := by
        exact shifted_autonomous_complex_window_mass_tendsto hω u' a hCoe ∅ v
          (by simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ] using hs)
          (by simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ, u', comp_apply] using hv)
          (fun p k ↦ by
            simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ, u', comp_apply] using hj p k) hQ
          (by simpa only [Finset.coe_empty,sdiff_empty] using hQS)
          (hWin Q hQ hQS)
      obtain ⟨Q,R,hQ,hQS,hR,hCharge⟩ :=
        continuation_window_charge_of_limit_energy u' a hInt hLarge hMass
      exact ⟨Q,R,hQ,hQS,hR,hCharge⟩
    · obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZ₀
      obtain ⟨Q,R,hQ,hQS,hR,hCharge⟩ :=
        continuation_window_charge_of_concentration u' a (hConc z hz 1 zero_lt_one)
      exact ⟨Q,R,hQ,hQS,hR,hCharge.mono fun _ h ↦ hχδ.trans h⟩
  obtain ⟨Q,R,hPay⟩ := hPay
  exact ⟨Q,R,hσ,ha,hExact,hZ,hCost,hConc,hlim,hPay⟩

/-- Compatibility form for a direct native realization of the
unpunctured limit, independent of the originating sequence. -/
theorem native_escaping_profile_of_limit
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ℕ → ℝ) (positive : Bool) (ha : Tendsto a atTop (if positive then atTop else atBot))
    {δ A χ : ℝ} (hχδ : χ ≤ δ) (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset R2) (v : ℂ → M)
    (hExact : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ᶠ n in atTop, ∀ q ∈ W,
      q.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁)
    (hZ : (Z : Set R2) ⊆ closedStrip) (hCost : (Z.card : ℝ) * δ ≤ A)
    (hConc : ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ q in relativeBall z r, continuationDensity D (u (σ n)).map (q + (a n, 0)))
    (hlim : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u (σ n)) (a n)) Z v)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip) {d : ℝ} (hd : 0 < d)
    (hPersist : ∀ᶠ n in atTop, d ≤ continuationNativeWindowMass u W (σ n) (a n))
    (hRealize : NativeUnpuncturedTailRealization P L₀ L₁ K)
    (hGap : ∀ (i o : HamiltonianChord P L₀ L₁) (w : Strip P i o), w.Nonstationary → χ < w.energy) :
    ∃ (Q : Set R2) (R : ℝ), NativeEscapingProfile P L₀ L₁ K u σ a positive δ A χ Z v Q R :=
  native_escaping_profile_of_sequence_limit hω u hσ a positive ha hχδ hA Z v hExact
    hZ hCost hConc hlim hW hWS hd hPersist hRealize.toSequence hGap

/-- Absolute escape admits a further subsequence escaping along one fixed
signed ray. Every previously retained property is preserved by composition. -/
theorem signed_escape_subsequence (a : ℕ → ℝ)
    (ha : Tendsto (fun n ↦ |a n|) atTop atTop) :
    ∃ (τ : ℕ → ℕ) (positive : Bool), StrictMono τ ∧
      Tendsto (a ∘ τ) atTop (if positive then atTop else atBot) := by
  classical
  let code (n : ℕ) : Bool := decide (0 ≤ a n)
  obtain ⟨positive,hInf⟩ := Finite.exists_infinite_fiber code
  obtain ⟨τ,hτ,hCode⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ code n = positive) (by
    intro N
    obtain ⟨n,hn,hN⟩ := (infinite_coe_iff.1 hInf).exists_gt N
    exact ⟨n,hN,hn⟩)
  have hAbs : Tendsto (fun n ↦ |a (τ n)|) atTop atTop := ha.comp hτ.tendsto_atTop
  refine ⟨τ,positive,hτ,?_⟩
  cases positive with
  | false =>
    change Tendsto (a ∘ τ) atTop atBot
    apply tendsto_atBot.2
    intro R
    filter_upwards [hAbs.eventually (eventually_ge_atTop (-R))] with n hn
    have hNonpos : a (τ n) ≤ 0 := (lt_of_not_ge (of_decide_eq_false (hCode n))).le
    change -R ≤ |a (τ n)| at hn
    rw [abs_of_nonpos hNonpos] at hn
    exact neg_le_neg_iff.mp hn
  | true =>
    change Tendsto (a ∘ τ) atTop atTop
    apply tendsto_atTop.2
    intro R
    filter_upwards [hAbs.eventually (eventually_ge_atTop R)] with n hn
    have hNonneg : 0 ≤ a (τ n) := of_decide_eq_true (hCode n)
    change R ≤ |a (τ n)| at hn
    change R ≤ a (τ n)
    simpa only [abs_of_nonneg hNonneg] using hn

/-- The selected endpoint extraction interface identifies the signature
shared by the actual compact and retained cylindrical wrappers. -/
def NativeSignedEndpointExtractionAt (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (δ A : ℝ) : Prop :=
  ∀ (positive : Bool) (σ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono σ →
    Tendsto a atTop (if positive then atTop else atBot) →
    ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M),
      StrictMono τ ∧ (Z : Set R2) ⊆ closedStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in relativeBall z r, continuationDensity D (u (σ (τ n))).map (q + (a (τ n), 0))) ∧
      NativeEscapingLimit (ends positive) (left positive) (right positive) (target positive)
        (fun n ↦ shiftedComplexMap (u (σ (τ n))) (a (τ n))) Z v

/-- The concrete realization premise for maximal escaping centres. First
retain one compact-window positive limsup as persistent mass, then fix
its sign, then extract the actual signed endpoint on a further common
subsequence. Its fixed charge follows by the native punctured/unpunctured
split, not from any assumed lower bound on the detection window. -/
theorem exists_native_charged_escaping_profile_refinement_from_sequence
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {δ A χ : ℝ}
    (hχδ : χ ≤ δ) (hA : ∀ n, (u n).energy ≤ A)
    {ends : Bool → StripData form} {left right target : Bool → Set M}
    (hExtract : NativeSignedEndpointExtractionAt ends left right target u δ A)
    (cut : Bool → ℝ)
    (hRay : ∀ positive, (if positive then Ici (cut positive) else Iic (cut positive)) ⊆
      exactEndpointLocus D (ends positive) lower upper (left positive) (right positive))
    (hRealize : ∀ positive, NativeUnpuncturedTailSequenceRealization (ends positive)
      (left positive) (right positive) (target positive) u)
    (hGap : ∀ positive (i o : HamiltonianChord (ends positive) (left positive) (right positive))
      (w : Strip (ends positive) i o), w.Nonstationary → χ < w.energy)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (a : ℕ → ℝ)
    (ha : Tendsto (fun n ↦ |a n|) atTop atTop) (d : ℝ) (hd : 0 < d)
    (hLimsup : ENNReal.ofReal d < limsup (fun n ↦ ENNReal.ofReal
      (continuationNativeWindowMass u W (σ n) (a n))) atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      NativeChargedEscapingProfile ends left right target u δ A χ (σ ∘ τ) (a ∘ τ) := by
  have hFreq := frequently_lt_of_lt_limsup (h := hLimsup)
  obtain ⟨τ₀,hτ₀,hAbove⟩ := Nat.exists_strictMono_subsequence (by
    intro N
    obtain ⟨n,hn,hA⟩ := frequently_atTop.1 hFreq (N+1)
    exact ⟨n,hn,hA⟩)
  have hPersist (n : ℕ) : d ≤ continuationNativeWindowMass u W (σ (τ₀ n)) (a (τ₀ n)) := by
    exact le_of_not_gt fun h ↦ (not_le_of_gt (hAbove n)) (ENNReal.ofReal_le_ofReal h.le)
  obtain ⟨τ₁,positive,hτ₁,hSign⟩ :=
    signed_escape_subsequence (a ∘ τ₀) (ha.comp hτ₀.tendsto_atTop)
  have hSign₀ : Tendsto (a ∘ τ₀ ∘ τ₁) atTop (if positive then atTop else atBot) := by
    simpa only [comp_assoc] using hSign
  obtain ⟨τ₂,Z,v,hτ₂,hZ,hCost,hConc,hlim⟩ :=
    hExtract positive (σ ∘ τ₀ ∘ τ₁) (a ∘ τ₀ ∘ τ₁) (hσ.comp (hτ₀.comp hτ₁)) hSign₀
  let τ := τ₀ ∘ τ₁ ∘ τ₂
  have hτ : StrictMono τ := hτ₀.comp (hτ₁.comp hτ₂)
  have hSign' : Tendsto (a ∘ τ) atTop (if positive then atTop else atBot) :=
    hSign.comp hτ₂.tendsto_atTop
  have hExact := eventually_exact_endpoint_windows_of_escape positive (hRay positive) hSign'
  have hPersist' : ∀ᶠ n in atTop, d ≤ continuationNativeWindowMass u W ((σ ∘ τ) n) ((a ∘ τ) n) :=
    Eventually.of_forall fun n ↦ hPersist (τ₁ (τ₂ n))
  obtain ⟨Q,R,hProfile⟩ := native_escaping_profile_of_sequence_limit hω u (hσ.comp hτ) (a ∘ τ) positive
    hSign' hχδ hA Z v hExact hZ hCost hConc hlim hW hWS hd hPersist' (hRealize positive) (hGap positive)
  exact ⟨τ,hτ,positive,Z,v,Q,R,hProfile⟩

/-- Compatibility form for direct realization of each original native
endpoint map, without using the additional sequence data. -/
theorem exists_native_charged_escaping_profile_refinement
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {δ A χ : ℝ}
    (hχδ : χ ≤ δ) (hA : ∀ n, (u n).energy ≤ A)
    {ends : Bool → StripData form} {left right target : Bool → Set M}
    (hExtract : NativeSignedEndpointExtractionAt ends left right target u δ A)
    (cut : Bool → ℝ)
    (hRay : ∀ positive, (if positive then Ici (cut positive) else Iic (cut positive)) ⊆
      exactEndpointLocus D (ends positive) lower upper (left positive) (right positive))
    (hRealize : ∀ positive, NativeUnpuncturedTailRealization (ends positive)
      (left positive) (right positive) (target positive))
    (hGap : ∀ positive (i o : HamiltonianChord (ends positive) (left positive) (right positive))
      (w : Strip (ends positive) i o), w.Nonstationary → χ < w.energy)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (a : ℕ → ℝ)
    (ha : Tendsto (fun n ↦ |a n|) atTop atTop) (d : ℝ) (hd : 0 < d)
    (hLimsup : ENNReal.ofReal d < limsup (fun n ↦ ENNReal.ofReal
      (continuationNativeWindowMass u W (σ n) (a n))) atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      NativeChargedEscapingProfile ends left right target u δ A χ (σ ∘ τ) (a ∘ τ) :=
  exists_native_charged_escaping_profile_refinement_from_sequence hω u hχδ hA hExtract cut hRay
    (fun positive ↦ (hRealize positive).toSequence) hGap hW hWS σ hσ a ha d hd hLimsup

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_tail_nonstationary_of_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_tail_nonstationary_of_energy_pos

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_profile_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_profile_of_limit

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.signed_escape_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.signed_escape_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_charged_escaping_profile_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_charged_escaping_profile_refinement

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeUnpuncturedTailRealization.toSequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeUnpuncturedTailRealization.toSequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_profile_of_sequence_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_profile_of_sequence_limit

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_charged_escaping_profile_refinement_from_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_charged_escaping_profile_refinement_from_sequence
