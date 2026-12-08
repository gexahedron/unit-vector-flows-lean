module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
public import JainFirst.NativeStripLimitRealization
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.NativeStripLimitRealization
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! The exact full native strip associated with a smooth compact autonomous
limit. Compactification takes place in the literal final-time frame, and the
inverse actual Hamiltonian flow recovers the original labels, whole chords
and original energy without changing the physical limit. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 EquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- The actual time-one change of frame; in particular this is not the
physical limit with its Hamiltonian suppressed. -/
def compactTailFinalGauge (P : StripData form) (v : ℂ → M) (z : ℂ) : M :=
  chordFlow P z.im 1 (v z)

/-- The only asymptotic analytic hypothesis of the compactification:
the actual gauged transverse slices shrink uniformly at both ends. -/
def CompactTailGaugedWidth (P : StripData form) (v : ℂ → M) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
    dist (compactTailFinalGauge P v ((s : ℂ) + t • Complex.I))
      (compactTailFinalGauge P v (s : ℂ)) < ε

omit [I.Boundaryless] in
theorem compactTailFinalGauge_smooth (P : StripData form) (hω : form.IsSymplectic)
    {v : ℂ → M} (hv : ContMDiffOn IC I ∞ v complexStrip) :
    ContMDiffOn IC I ∞ (compactTailFinalGauge P v) complexStrip := by
  have him : ContMDiff IC 𝓘(ℝ) ∞ Complex.im :=
    Complex.equivRealProdCLM.contDiff.snd.contMDiff
  exact (chordFlow_contMDiff P hω.isNondegenerate).comp_contMDiffOn
    ((him.prodMk (contMDiff_const (c := (1 : ℝ)))).contMDiffOn.prodMk hv)

private theorem compactTail_strip_measure_restrict :
    (volume : Measure R2).restrict closedStrip = volume.restrict openStrip := by
  have hc : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [closedStrip]
  have ho : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp [openStrip]
  rw [hc,ho,Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc]

/-- Recover the full original strip from its exact autonomous limit. Both
complete chords are obtained by the full chord-final-point equivalence, and
the geometric energy is exactly the integral of the original physical
limit density, with no switch of normalization or of Hamiltonian. -/
theorem exists_compact_hamiltonian_strip_of_unpunctured_limit
    (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) (hf : Finite (HamiltonianChord P L₀ L₁))
    {v : ℂ → M} (hv : ContMDiffOn IC I ∞ v complexStrip)
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q)
    (hv₀ : ∀ z : ℂ, z.im = 0 → v z ∈ L₀) (hv₁ : ∀ z : ℂ, z.im = 1 → v z ∈ L₁)
    (hInt : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (realRead v)) closedStrip)
    (hw : CompactTailGaugedWidth P v) :
    ∃ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      EqOn u.complexMap v complexStrip ∧
      EqOn (chordFinalFrameStrip hω u).complexMap (compactTailFinalGauge P v) complexStrip ∧
      EqOn (stripDensity P u.map) (continuationLimitDensity (ContinuationData.ofStripData P)
        (realRead v)) openStrip ∧
      u.energy = ∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
        (realRead v) q := by
  let h := hω.isNondegenerate
  let f := compactTailFinalGauge P v
  let L' := chordFinalLower P L₀
  let e := chordFinalEquiv P h (L₀ := L₀) (L₁ := L₁)
  let d := continuationLimitDensity (ContinuationData.ofStripData P) (realRead v)
  have hflow : Continuous (chordFlow P 0 1) :=
    ((chordFlow_contMDiff P h).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous
  have hL' : IsCompact L' := h₀.image hflow
  let _ := hf
  let _ : Finite (chordFinalPoints P L₀ L₁) := Finite.of_equiv _ e
  have hdisc : IsDiscrete (L' ∩ L₁) := (Set.toFinite (chordFinalPoints P L₀ L₁)).isDiscrete
  have hf₀ (z : ℂ) (hz : z.im = 0) : f z ∈ L' := by
    refine ⟨v z,hv₀ z hz,?_⟩
    change chordFlow P 0 1 (v z) = chordFlow P z.im 1 (v z)
    rw [hz]
  have hf₁ (z : ℂ) (hz : z.im = 1) : f z ∈ L₁ := by
    change chordFlow P z.im 1 (v z) ∈ L₁
    rw [hz, chordFlow_self]
    exact hv₁ z hz
  have hfSm := compactTailFinalGauge_smooth P hω hv
  obtain ⟨a,b,V,ha,hb,hV,hV₀,hV₁⟩ :=
    exists_nativeStrip_limit_compactification hL' h₁ hdisc hfSm.continuousOn hf₀ hf₁ hw
  let W := chordFromFinalMap P h V
  let out := e.symm ⟨a,ha⟩
  let inp := e.symm ⟨b,hb⟩
  have hChord (p : chordFinalPoints P L₀ L₁) (t : ChordInterval) :
      chordFlow P 1 t p.val = (e.symm p).val t := by
    rw [← chord_eq_flow_from_final P h (e.symm p) t]
    have he : (e.symm p).val chordFinish = p.val := by
      rw [← chordFinalEquiv_apply P h, show chordFinalEquiv P h = e from rfl, e.apply_symm_apply]
    rw [he]
  have hW₀ (t : ChordInterval) : W (chordStart, t) = out.val t := by
    rw [show W = chordFromFinalMap P h V from rfl, chordFromFinalMap_apply,hV₀]
    exact hChord ⟨a,ha⟩ t
  have hW₁ (t : ChordInterval) : W (chordFinish, t) = inp.val t := by
    rw [show W = chordFromFinalMap P h V from rfl, chordFromFinalMap_apply,hV₁]
    exact hChord ⟨b,hb⟩ t
  have hVr (z : R2) (hz : z ∈ closedStrip) : stripMap V z = realRead f z := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change V (stripParameter z.1, chordParameter z.2) = f (Complex.equivRealProdCLM.symm z)
    rw [hV,ht]
  have hWr (z : R2) (hz : z ∈ closedStrip) : stripMap W z = realRead v z := by
    rw [show W = chordFromFinalMap P h V from rfl, stripMap_chordFromFinalMap P h V hz, hVr z hz]
    change chordFlow P 1 z.2 (chordFlow P z.2 1 (v (Complex.equivRealProdCLM.symm z))) = v (Complex.equivRealProdCLM.symm z)
    rw [chordFlow_trans P h,chordFlow_self]
  have hWLower (s : ChordInterval) : W (s, chordStart) ∈ L₀ := by
    obtain ⟨p,rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot,hW₀]; exact out.property.1
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top,hW₁]; exact inp.property.1
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe]
      have hpar : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter,projIcc]
      rw [← hpar,show W (stripParameter r, chordParameter 0) = stripMap W (r,0) from rfl,
        hWr (r,0) ⟨le_rfl,zero_le_one⟩]
      exact hv₀ _ rfl
  have hWUpper (s : ChordInterval) : W (s, chordFinish) ∈ L₁ := by
    obtain ⟨p,rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot,hW₀]; exact out.property.2.1
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top,hW₁]; exact inp.property.2.1
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe]
      have hpar : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter,projIcc]
      rw [← hpar,show W (stripParameter r, chordParameter 1) = stripMap W (r,1) from rfl,
        hWr (r,1) ⟨zero_le_one,le_rfl⟩]
      exact hv₁ _ rfl
  have hReal (g : ℂ → M) (hg : ContMDiffOn IC I ∞ g complexStrip) :
      ContMDiffOn IR I ∞ (realRead g) closedStrip :=
    hg.comp Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hWsm := (hReal v hv).congr hWr
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hSub : openStrip ⊆ closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hDer (z : R2) (hz : z ∈ openStrip) :
      mfderiv IR I (stripMap W) z = mfderiv IR I (realRead v) z :=
    (eventuallyEq_of_mem (hOpen.mem_nhds hz) (fun q hq ↦ hWr q (hSub hq))).mfderiv_eq
  have hWCR (z : R2) (hz : z ∈ openStrip) : chordFrameResidual P W z = 0 := by
    unfold chordFrameResidual stripTimeDerivative
    rw [hDer z hz,hWr z (hSub hz)]
    exact hEq z hz
  have hD (z : R2) (hz : z ∈ openStrip) : stripDensity P W z = d z := by
    change stripDensity P W z = continuationLimitDensity (ContinuationData.ofStripData P) (realRead v) z
    rw [continuationLimitDensity_eq_native,stripDensity,stripTimeDerivative,
      hDer z hz,hWr z (hSub hz)]
    rfl
  have hWint : IntegrableOn (stripDensity P W) openStrip :=
    (hInt.mono_set hSub).congr_fun (fun q hq ↦ (hD q hq).symm) hOpen.measurableSet
  let u : Strip P inp out := ⟨W,hW₀,hW₁,hWLower,hWUpper,hWsm,hWCR,hWint⟩
  refine ⟨inp,out,u,?_,?_,hD,?_⟩
  · intro z hz
    change stripMap W (L z) = v z
    rw [hWr (L z) hz]
    exact congrArg v (Complex.equivRealProdCLM.symm_apply_apply z)
  · intro z hz
    change stripMap (chordToFinalMap P h W) (L z) = f z
    rw [show W = chordFromFinalMap P h V from rfl,chordToFinalMap_fromFinal,hVr (L z) hz]
    exact congrArg f (Complex.equivRealProdCLM.symm_apply_apply z)
  · change (∫ q in openStrip, stripDensity P W q) = ∫ q in closedStrip, d q
    rw [show (∫ q in closedStrip,d q) = ∫ q in openStrip,d q from by
      rw [compactTail_strip_measure_restrict]]
    exact setIntegral_congr_fun hOpen.measurableSet hD

omit [I.Boundaryless] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- A realized profile with positive actual energy is nonstationary. -/
theorem compact_tail_nonstationary_of_energy_pos
    {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    (u : Strip P input output) (hpos : 0 < u.energy) : u.Nonstationary := by
  by_contra hn
  have hMap : u.map = (chordStationaryStrip P input).map := by
    apply compactStripMap_ext
    intro s t
    have hu := u.stripMap_eq_chord_of_not_nonstationary hn false (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change u.map (stripParameter s, chordParameter (t : ℝ)) =
      input.val (chordParameter (t : ℝ)) at hu
    change u.map (stripParameter s, t) = input.val t
    simpa only [ht] using hu
  have hzero : u.energy = 0 := by
    unfold Strip.energy
    rw [hMap]
    exact chordStationaryStrip_energy P input
  exact hpos.ne' hzero

/-- The area of the exact final-time readout is finite on the complex
closed strip and is exactly the original physical native energy. -/
theorem compact_tail_gauged_area_of_realized
    {P : StripData form} (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)
    {v : ℂ → M} (hv : ContMDiffOn IC I ∞ v complexStrip)
    (hRead : EqOn (chordFinalFrameStrip hω u).complexMap (compactTailFinalGauge P v) complexStrip) :
    IntegrableOn (boundaryAreaDensity form (compactTailFinalGauge P v) complexStrip) complexStrip ∧
    u.energy = ∫ z in complexStrip, boundaryAreaDensity form (compactTailFinalGauge P v) complexStrip z := by
  let f := compactTailFinalGauge P v
  let w := chordFinalFrameStrip hω u
  let a := boundaryAreaDensity form f complexStrip
  let g := Complex.measurableEquivRealProd.symm
  have hg : MeasurePreserving g := Complex.volume_preserving_equiv_real_prod.symm
  have hPre : g ⁻¹' complexStrip = closedStrip := rfl
  have hfSm := compactTailFinalGauge_smooth P hω hv
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hSub : openStrip ⊆ closedStrip := fun _ hq ↦ Ioo_subset_Icc_self hq
  have hReadR (q : R2) (hq : q ∈ closedStrip) : stripMap w.map q = realRead f q := by
    have he := hRead (show L (Complex.equivRealProdCLM.symm q) ∈ closedStrip by
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact hq)
    change stripMap w.map (L (Complex.equivRealProdCLM.symm q)) = f (Complex.equivRealProdCLM.symm q) at he
    rwa [Complex.equivRealProdCLM.apply_symm_apply] at he
  have hEq (q : R2) (hq : q ∈ openStrip) :
      stripDensity (chordFinalFrameData P hω) w.map q = a (g q) := by
    have hd : mfderiv IR I (stripMap w.map) q = mfderiv IR I (realRead f) q :=
      (eventuallyEq_of_mem (hOpen.mem_nhds hq) (fun y hy ↦ hReadR y (hSub hy))).mfderiv_eq
    let U : Set ℂ := Complex.im ⁻¹' Ioo (0 : ℝ) 1
    have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
    have hQS : complexStrip ∈ 𝓝 (Complex.equivRealProdCLM.symm q) :=
      mem_of_superset (hU.mem_nhds (show Complex.equivRealProdCLM.symm q ∈ U from hq))
        (fun _ hz ↦ Ioo_subset_Icc_self hz)
    change stripDensity (chordFinalFrameData P hω) w.map q =
      boundaryAreaDensity form f complexStrip (Complex.equivRealProdCLM.symm q)
    rw [stripDensity,chordFinalFrameData_timeDerivative,hd,hReadR q (hSub hq)]
    change form.eval₂ (f (Complex.equivRealProdCLM.symm q))
      (mfderiv IR I (f ∘ Complex.equivRealProdCLM.symm) q (1,0))
      (mfderiv IR I (f ∘ Complex.equivRealProdCLM.symm) q (0,1)) = _
    have hfSm' : ContMDiffOn IC I ∞ f complexStrip := hfSm
    rw [complexToStrip_mfderiv hfSm' hq,complexToStrip_mfderiv hfSm' hq,
      boundaryAreaDensity,mfderivWithin_of_mem_nhds hQS]
    rfl
  have hInt : IntegrableOn (a ∘ g) closedStrip := by
    rw [IntegrableOn,compactTail_strip_measure_restrict]
    exact w.finiteEnergy.congr_fun hEq hOpen.measurableSet
  refine ⟨(hg.integrableOn_comp_preimage g.measurableEmbedding).1 (hPre ▸ hInt),?_⟩
  rw [← chordFinalFrameStrip_energy hω u]
  change (∫ q in openStrip, stripDensity (chordFinalFrameData P hω) w.map q) = ∫ z in complexStrip, a z
  calc
    _ = ∫ q in openStrip, a (g q) := setIntegral_congr_fun hOpen.measurableSet hEq
    _ = ∫ q in closedStrip, a (g q) := by
      rw [compactTail_strip_measure_restrict]
    _ = _ := hPre ▸ hg.setIntegral_preimage_emb g.measurableEmbedding a complexStrip

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_hamiltonian_strip_of_unpunctured_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_hamiltonian_strip_of_unpunctured_limit

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_tail_nonstationary_of_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_tail_nonstationary_of_energy_pos

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_tail_gauged_area_of_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_tail_gauged_area_of_realized
