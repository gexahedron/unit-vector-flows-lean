module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorPacking
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualSmall
import JainFirst.StripBubbleEnergy
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact compact chart storage of the actual interior sphere after filling all prior finite intrusions. Native area tests are preserved off the actual old finite set, not asserted through it. -/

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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The actual full affine sphere is stored with exact original κ,
literal shift and physical test areas on compact windows off every
actual finite old intrusion. The whole source remains the plane. -/
theorem compact_finite_comparable_sphere_trimmed_chart_of_source_fence
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2}
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hSource : ∀ T : Set ℂ, IsCompact T →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T OpenC)
    (F : Finset ℂ)
    (S : HolomorphicSphere (D'.complexStructure.freezeSmooth p))
    (hNonconstant : ∃ z y, S.val z ≠ S.val y) (hPositive : 0 < S.area Ω)
    (hOut : Tendsto (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) (cocompact ℂ) (𝓝 (S.val OnePoint.infty)))
    (hDensity : TendstoLocallyUniformlyOn
      (fun n z ↦ (d n)^2 * selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z))
        (boundaryAreaDensity Ω (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) univ) atTop (F : Set ℂ)ᶜ) :
    ∃ C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ,
      C.center = (fun n ↦ (s n : ℂ) + c n) ∧ C.scale = d ∧ C.domain = univ ∧
      C.exceptional = F ∧ C.map = (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) ∧
      C.terminal.payload.attachmentValue = S.val OnePoint.infty ∧
      C.terminal.payload.area = S.area Ω ∧
      NativeAffineSourceFence C.center C.scale C.domain := by
  let v := fun z : ℂ ↦ S.val (z : OnePoint ℂ)
  let b : NativeFrozenBubblePayload D' p L₀ L₁ := .sphere S hNonconstant hPositive
  have hvArea : IntegrableOn (boundaryAreaDensity Ω v univ) univ :=
    (integrable_sphere_areaDensity (form := Ω) S).integrableOn
  let hTerminal : FrozenPayloadOnChart D' p L₀ L₁ univ v univ := {
    payload := b
    confined := fun _ ↦ mem_univ _
    domain := rfl
    readback := fun _ _ ↦ rfl
    area := by simp only [b,NativeFrozenBubblePayload.area,HolomorphicSphere.area,setIntegral_univ,v]
    mark := hOut }
  have hvS : ContMDiff IC I 3 v := by
    have h : ContMDiff IC IC 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
      simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
        (show (3 : ℕ∞ω) ≤ ω from le_top)
    exact (S.property.1.of_le (by simp)).comp h
  have hvC : ContinuousOn (boundaryAreaDensity Ω v univ) (F : Set ℂ)ᶜ :=
    (StableExtraction.continuousOn_boundaryAreaDensity Ω uniqueDiffOn_univ (hvS.of_le (by norm_num)).contMDiffOn).mono
      (subset_univ _)
  let C₀ := fun n ↦ (s n : ℂ) + c n
  have hTests : NativeTrimmedFootprintReadback u σ C₀ d v univ F := by
    intro Q hQ hQS
    have hQP : Q ⊆ (F : Set ℂ)ᶜ := fun z hz ↦ (hQS hz).2
    have hInside := hSource Q hQ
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
    have hAEM : ∀ᶠ n in atTop,
        AEStronglyMeasurable (fun z ↦ (d n)^2 *
          selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z)) (volume.restrict Q) :=
      Eventually.of_forall fun n ↦
        (aestronglyMeasurable_const.mul
          ((selected_shifted_bubble_density_control u σ s n).1.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_add_smul volume (c n) (hd n).ne'))).mono_ac
            Measure.restrict_le_self.absolutelyContinuous
    refine (compact_comparable_integrals_tendsto hQ hQP hAEM hvC hDensity).congr' ?_
    exact hStrip.mono fun n hn ↦
      (integral_selected_native_affineFootprint u σ s n hQ.measurableSet (c n) (hd n).ne' hn).symm
  let C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ :=
    ⟨C₀,d,univ,F,v,.inl rfl,Eventually.of_forall fun n ↦ (hd n).ne',hvArea,hTerminal,hTests⟩
  exact ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ ↦ mem_univ _⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_finite_comparable_sphere_trimmed_chart_of_source_fence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_finite_comparable_sphere_trimmed_chart_of_source_fence
