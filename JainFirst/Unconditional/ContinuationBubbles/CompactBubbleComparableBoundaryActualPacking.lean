module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryGeometry
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
import all JainFirst.StripBubble2Separation

/-! Fixed-brane compact signed comparable data. At every step the target and side come from the selected original compact continuation member. -/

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
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Turn a genuine frozen fixed-brane disc, with its exact trimmed
physical-density convergence, into the original native packing chart.
The whole disc area and the actual Cayley value at one are untouched. -/
theorem compact_comparable_boundary_finite_trimmed_payload
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω) (top : Bool) {p : R2}
    (hp : p.2 = if top then 1 else 0) {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hcR : ∀ n, (c n).im = 0) (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ) {v : ℂ → X} (T : HolomorphicDisc I (if top then L₁ else L₀) (D'.complexStructure.freezeSmooth p))
    (hN : T.val.Nonconstant) (hPos : 0 < T.val.area Ω)
    (hR : ∀ z ∈ HP, T.val ((z-Complex.I)/(z+Complex.I)) = v z)
    (hA : T.val.area Ω = ∫ z in HP,boundaryAreaDensity Ω v HP z)
    (hI : IntegrableOn (boundaryAreaDensity Ω v HP) HP)
    (hConv : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ HP \ (F : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in Q, (d n)^2 * selectedShiftedBubbleDensity u σ s n
        (LInv (boundarySourceAffine top p (aff (c n) (d n) z)))) atTop
        (𝓝 (∫ z in Q,boundaryAreaDensity Ω v HP z))) :
    ∃ C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ,
      C.center = (fun n ↦ (s n : ℂ) + LInv (boundarySourceAffine top p (c n))) ∧
      C.scale = (fun n ↦ if top then -d n else d n) ∧ C.domain = HP ∧ C.exceptional = F ∧
      C.map = v ∧ C.terminal.payload.attachmentValue = T.val 1 ∧
      C.terminal.payload.area = T.val.area Ω := by
  let C₀ (n : ℕ) := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
  let r (n : ℕ) := if top then -d n else d n
  let b : NativeFrozenBubblePayload D' p L₀ L₁ := .disc top hp T hN hPos
  let hTerminal : FrozenPayloadOnChart D' p L₀ L₁ univ v HP :=
    ⟨b,mapsTo_univ _ _,rfl,hR,hA,boundary_bubble_tendsto_infinity_mark T.val hR⟩
  have hScale (n : ℕ) : r n ≠ 0 := by cases top <;> simp [r,(hd n).ne']
  have hTests : NativeTrimmedFootprintReadback u σ C₀ r v HP F := by
    intro Q hQ hQS
    have hInside := compact_comparable_affine_eventually_maps (ball_mem_nhds 0 one_pos) hc hd hd₀ hQ
    have hS n (z : ℂ) (hz : z ∈ Q) : aff (c n) (d n) z ∈ HP := by
      change 0 ≤ (aff (c n) (d n) z).im
      simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,Complex.smul_im,smul_eq_mul]
        using mul_nonneg (hd n).le (hQS hz).1
    have hMaps : ∀ᶠ n in atTop,
        MapsTo (boundarySourceAffine top p) (aff (c n) (d n) '' Q) closedStrip := by
      filter_upwards [hInside] with n hn
      rintro _ ⟨z,hz,rfl⟩
      exact boundarySourceAffine_mem_strip top hp le_rfl ⟨hS n z hz,hn hz⟩
    refine ⟨hMaps.mono (fun n hn ↦ ?_),?_⟩
    · rw [← compact_boundary_comparable_signed_footprint top p (c n) (d n) (s n) Q]
      exact originalNeckProbeFootprint_subset (s n) hn
    · refine (hConv Q hQ hQS).congr' ?_
      filter_upwards [hMaps] with n hn
      have hEq := integral_original_neck_probe u σ s n (measurePreserving_boundarySourceAffine top p)
        (measurableEmbedding_boundarySourceAffine top p) hn
      rw [compact_boundary_comparable_signed_footprint] at hEq
      have hCh := StripCompactness.integral_affineFootprint hQ.measurableSet (c n) (hd n).ne'
        (fun z ↦ selectedShiftedBubbleDensity u σ s n (LInv (boundarySourceAffine top p z)))
      exact hCh.symm.trans hEq
  let C : NativeTrimmedPayloadChart u σ D' p L₀ L₁ univ :=
    ⟨C₀,r,HP,F,v,.inr rfl,Eventually.of_forall hScale,hI,hTerminal,hTests⟩
  exact ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_boundary_finite_trimmed_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_boundary_finite_trimmed_payload
