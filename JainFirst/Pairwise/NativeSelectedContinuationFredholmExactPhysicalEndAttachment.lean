module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactLimitCoefficients
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactTimeReference
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFeatureJetSmooth
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmEndSymbolTransfer
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile

/-! Use the unchanged completed-section coefficient operator on each
end. The physical geometry solves the signed model for its frozen
literal tube readout, and closed-width identification transfers it to
the actual completed section, with the original selected rate and δ. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [ProperSpace (X × ((ℝ × ℝ) →L[ℝ] X))]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local notation "Jet" => X × (Point →L[ℝ] X)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem exactPhysicalEndAttachment
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (hω : form.IsNondegenerate) (positive : Bool) {r : ℝ} (hr : 0 < r)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) (normalize : A → M) {U : Set A}
    (hU : IsOpen U) (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point) (hClockSmooth : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ Sclosed)
    (hClock : ∀ z ∈ Sclosed, clock (χ z) = (continuationBoundedLength 1 z.1,z.2))
    (hRead : ∀ z ∈ Sclosed, ∀ x ∈ ball (0 : E) S.radius, q (χ z,x) = i (S.tube (z,x)))
    (hbg : ∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z))
    (χInf : ℝ → X) (hχInf : ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) Sclosed)
    (hRate : FullChordJet χ (fun z : Point ↦ χInf z.2) (tail positive) (fun s ↦ Real.exp (-r * |s|)))
    (hIn : ∀ t ∈ Width, Injective (vertical q (χInf t,(0 : E))))
    (hCentreU : ∀ t ∈ Width, q (χInf t,(0 : E)) ∈ U)
    (P₀ P₁ : Submodule ℝ E)
    (F : NormalizedEndAttachment δ P₀ P₁
      (fun t ↦ NativeSelectedContinuationSection.principal q clock (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
        (a₀, frozenFeatureJet χInf t,(0 : E)))
      (fun t ↦ fderiv ℝ (fun x : E ↦ NativeSelectedContinuationSection.zeroth q clock
        (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
        (selectedContinuationAmbientHamiltonian i normalize family) (a₀, frozenFeatureJet χInf t,x)) 0)) :
    let β := closedFrozenFeatureJet χInf
    ContDiffOn ℝ ∞ β Width ∧
      (∃ B ≥ 0, ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|)) ∧
      Nonempty (NormalizedEndAttachment δ P₀ P₁
        (fun t ↦ C.principal (a₀, β t,0)) (fun t ↦ fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β t,x)) 0)) := by
  let β := closedFrozenFeatureJet χInf
  have hβ : ContDiffOn ℝ ∞ β Width := closedFrozenFeatureJet_contDiffOn χInf hχInf
  obtain ⟨B,hB,hT⟩ := hRate.background_closed_eventually_norm_le (hχInf.differentiableOn (by simp))
    (fun z ↦ C.background z) hbg
  refine ⟨hβ,⟨B,hB.le,hT⟩,?_⟩
  have hR := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  have hJc := (C.exactTimeReference positive β hβ hR hB.le hT).1.continuousOn
  let Ja := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let Ha := selectedContinuationAmbientHamiltonian i normalize family
  have hHalf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      C.principal (a₀, β t,0) = NativeSelectedContinuationSection.principal q clock Ja (a₀, β t,(0 : E)) ∧
      fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β t,x)) 0 =
        fderiv ℝ (fun x : E ↦ NativeSelectedContinuationSection.zeroth q clock Ja Ha (a₀, β t,x)) 0 := by
    have ht' : t ∈ Width := Ioo_subset_Icc_self ht
    have hlim : Tendsto (fun s : ℝ ↦ C.background (s,t)) (tail positive) (𝓝 (β t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hBr := hR.const_mul B
      rw [mul_zero] at hBr
      exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hT.mono (fun _ h ↦ h t ht')) hBr
    have hOK : (β t,(0 : E)) ∈ NativeSelectedContinuationSection.domain q U :=
      ⟨hIn t ht', hCentreU t ht'⟩
    let _ : (tail positive).NeBot := by
      cases positive
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    exact C.limit_eq_exact_physicalReadout S family hω a₀ i hi normalize hU hN hiU hleft q hq clock
      hClockSmooth χ hχ hClock hRead hbg ht (β t) hlim hOK
  have hSmoothInf : ContDiffOn ℝ ∞ χInf Width :=
    hχInf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht ↦ (show (0,t) ∈ Sclosed from ht))
  have hI (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : β t = frozenFeatureJet χInf t :=
    closedFrozenFeatureJet_eq_interior χInf ht (((hSmoothInf.differentiableOn (by simp)) t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2))
  refine ⟨F.transferSymbols hJc ?_ ?_⟩
  · intro t ht
    have h := (hHalf t ht).1
    exact h.trans (congrArg (fun b ↦ NativeSelectedContinuationSection.principal q clock
      (continuationSpatialAmbientStructure i normalize D₀.complexStructure) (a₀,b,(0 : E))) (hI t ht))
  · intro t ht
    have h := (hHalf t ht).2
    exact h.trans (congrArg (fun b ↦ fderiv ℝ (fun x : E ↦ NativeSelectedContinuationSection.zeroth q clock
      (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
      (selectedContinuationAmbientHamiltonian i normalize family) (a₀,b,x)) 0) (hI t ht))

end ContinuationSectionCoefficients
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
