module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMass
import JainFirst.StripBubbleEnergy
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The sphere taken at the smaller or comparable scale is never replaced by an assigned energy: its whole original chart and trimmed test convergence are recorded. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Integrate exact locally uniform area convergence on a compact test.
No measure at the omitted puncture has been identified with the limit. -/
theorem compact_comparable_integrals_tendsto
    {S Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ S) {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict Q))
    (hg : ContinuousOn g S) (hConv : TendstoLocallyUniformlyOn f g atTop S) :
    Tendsto (fun n ↦ ∫ z in Q, f n z) atTop (𝓝 (∫ z in Q, g z)) := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1 (hConv.mono hQS)
  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn (hg.mono hQS)
  refine tendsto_integral_filter_of_norm_le_const hf ⟨C+1,?_⟩ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
    refine ae_restrict_of_forall_mem hQ.measurableSet fun z hz ↦ ?_
    have h := hn z hz
    rw [dist_comm,dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (f n z) (g z),hC z hz]
  · exact ae_restrict_of_forall_mem hQ.measurableSet fun z hz ↦ hConv.tendsto_at (hQS hz)

/-- The actual full affine sphere is stored with exact original κ,
literal shift and signed physical test areas off the collapsed zero.
There is no claim that the trimmed test captures any mass at zero. -/
theorem compact_comparable_sphere_trimmed_chart
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hd₀ : Tendsto d atTop (𝓝 0))
    {w : ℂ → R2 × X}
    (S : HolomorphicSphere (D'.complexStructure.freezeSmooth p))
    (hRead : ∀ z ∈ P, S.val (z : OnePoint ℂ) = (w z).2)
    (hNonconstant : ∃ z y, S.val z ≠ S.val y) (hPositive : 0 < S.area Ω)
    (hOut : Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (S.val OnePoint.infty)))
    (hDensity : TendstoLocallyUniformlyOn
      (fun n z ↦ (d n)^2 * selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z))
        (boundaryAreaDensity Ω (Prod.snd ∘ w) univ) atTop P) :
    ∃ C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ,
      C.center = (fun n ↦ (s n : ℂ) + c n) ∧ C.scale = d ∧ C.domain = univ ∧
      C.exceptional = {0} ∧ C.map = (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) ∧
      C.terminal.payload.attachmentValue = S.val OnePoint.infty ∧
      C.terminal.payload.area = S.area Ω := by
  let v := fun z : ℂ ↦ S.val (z : OnePoint ℂ)
  let Z : Finset ℂ := {0}
  let b : NativeFrozenBubblePayload D' p L₀ L₁ := .sphere S hNonconstant hPositive
  have hvArea : IntegrableOn (boundaryAreaDensity Ω v univ) univ :=
    (integrable_sphere_areaDensity (form := Ω) S).integrableOn
  have hMark : Tendsto v (cocompact ℂ) (𝓝 (S.val OnePoint.infty)) := by
    refine hOut.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (hRead z hz).symm
  let hTerminal : FrozenPayloadOnChart D' p L₀ L₁ univ v univ := {
    payload := b
    confined := fun _ ↦ mem_univ _
    domain := rfl
    readback := fun _ _ ↦ rfl
    area := by simp only [b,NativeFrozenBubblePayload.area,HolomorphicSphere.area,setIntegral_univ,v]
    mark := hMark }
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  have hAreaLocal (z : ℂ) (hz : z ∈ P) :
      boundaryAreaDensity Ω v univ z = boundaryAreaDensity Ω (Prod.snd ∘ w) univ z := by
    have hloc : v =ᶠ[𝓝 z] Prod.snd ∘ w :=
      eventually_of_mem (hP.mem_nhds hz) hRead
    let df (k : ℂ → X) := mfderiv IC I k z
    have hD : df v = df (Prod.snd ∘ w) := hloc.mfderiv_eq
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
    change (Ω).eval₂ (v z) (df v (1 : ℂ)) (df v Complex.I) =
      (Ω).eval₂ ((Prod.snd ∘ w) z) (df (Prod.snd ∘ w) (1 : ℂ)) (df (Prod.snd ∘ w) Complex.I)
    rw [hloc.eq_of_nhds,hD]
  have hvS : ContMDiff IC I 3 v := by
    have h : ContMDiff IC IC 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
      simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
        (show (3 : ℕ∞ω) ≤ ω from le_top)
    exact (S.property.1.of_le (by simp)).comp h
  have hvC : ContinuousOn (boundaryAreaDensity Ω v univ) P :=
    (StableExtraction.continuousOn_boundaryAreaDensity Ω uniqueDiffOn_univ (hvS.of_le (by norm_num)).contMDiffOn).mono
      (subset_univ _)
  let C₀ := fun n ↦ (s n : ℂ) + c n
  have hTests : NativeTrimmedFootprintReadback u σ C₀ d v univ Z := by
    intro Q hQ hQS
    have hQP : Q ⊆ P := by
      intro z hz
      change z ∉ ({0} : Set ℂ)
      simpa only [Z,Finset.coe_singleton] using (hQS hz).2
    have hO : OpenC ∈ 𝓝 (LInv p) := (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds (by
      change (L (LInv p)).2 ∈ Ioo (0 : ℝ) 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact hp)
    have hInside := compact_comparable_affine_eventually_maps hO hc hd hd₀ hQ
    have hStrip : ∀ᶠ n in atTop, physicalBubbleFootprint (C₀ n) (d n) Q ⊆ closedStrip := by
      filter_upwards [hInside] with n hn
      rintro _ ⟨q,⟨z,hz,rfl⟩,rfl⟩
      have hL : L (C₀ n + (d n : ℂ)*z) = L (aff (c n) (d n) z) + (s n,0) := by
        rw [show C₀ n + (d n : ℂ)*z = aff (c n) (d n) z + (s n : ℂ) by
          simp only [C₀,StableExtraction.planeRescale,Complex.real_smul]; abel,map_add]
        rfl
      rw [hL]
      change (L (aff (c n) (d n) z) + (s n,0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact Ioo_subset_Icc_self (hn hz)
    refine ⟨hStrip,?_⟩
    have hConv := hDensity.congr_right (fun z hz ↦ (hAreaLocal z hz).symm)
    have hAEM : ∀ᶠ n in atTop,
        AEStronglyMeasurable (fun z ↦ (d n)^2 *
          selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z)) (volume.restrict Q) :=
      Eventually.of_forall fun n ↦
        (aestronglyMeasurable_const.mul
          ((selected_shifted_bubble_density_control u σ s n).1.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_add_smul volume (c n) (hd n).ne'))).mono_ac
            Measure.restrict_le_self.absolutelyContinuous
    refine (compact_comparable_integrals_tendsto hQ hQP hAEM hvC hConv).congr' ?_
    exact hStrip.mono fun n hn ↦
      (integral_selected_native_affineFootprint u σ s n hQ.measurableSet (c n) (hd n).ne' hn).symm
  let C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ :=
    ⟨C₀,d,univ,Z,v,.inl rfl,Eventually.of_forall fun n ↦ (hd n).ne',hvArea,hTerminal,hTests⟩
  exact ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_integrals_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_integrals_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_sphere_trimmed_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_sphere_trimmed_chart
