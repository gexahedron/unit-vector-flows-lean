module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldNativePotential

/-!
The Cartesian coefficients of one supplied native finite-neck chart.
The only bounded coordinate is the coefficient clock, at the exact cap
`T+1`. The held Hamiltonian is still evaluated as a function of both source
coordinates and of the displaced physical point. The same completed tube
reads the original strip with its two separately specified full chords.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E Ambient X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient] [FiniteDimensional ℝ Ambient]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Off-shell Cartesian readback on the entire original displacement ball.
The smooth ambient readout is supplied in the original physical gauge; no
continuation family in the held tag, chart, endpoint, or smaller radius is
chosen. The tag is only the existing Cartesian slot of the state operator. -/
theorem finiteH_fixedCartesianReadback
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus T c)
      lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (i : SmoothEmbedding I 𝓘(ℝ, Ambient) ∞ M Ambient)
    (normalize : Ambient → M) {U : Set Ambient} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize U)
    (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (q : X × E → Ambient) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hClock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength (T+1) z.1, z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z, x)))
    (tag : HilbertParameters) :
    let D := translatedData Kplus Kminus bplus bminus T c
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := form) i normalize
        D.hamiltonian (p.1.2, p.2)
    EqOn (fun z ↦ q (χ z, 0)) (fun z ↦ i (stripMap u.map z)) closedStrip ∧
      ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
        let p := (tag, (χ z, fderivWithin ℝ χ closedStrip z), x)
        JainFirst.Pairwise.NativeSelectedContinuationSection.principal q clock J p =
            S.continuationPrincipalInFrame D z x ∧
          JainFirst.Pairwise.NativeSelectedContinuationSection.zeroth q clock J V p =
            S.continuationZerothResidualInFrame D z x := by
  dsimp only
  constructor
  · intro z hz
    have h₀ : stripMap (S.map 0) z = S.tube (z, 0) := by
      change S.map 0 (stripParameter z.1, chordParameter z.2) = S.tube (z, 0)
      rw [S.map_zero, S.compactTube_pullback]
    change q (χ z, (0 : E)) = i (stripMap u.map z)
    rw [hRead z hz (0 : E) (mem_ball_self S.radius_pos), ← hMap, h₀]
  · intro z hz x hx
    let D := translatedData Kplus Kminus bplus bminus T c
    have hTails := translatedData_exact_tails Kplus Kminus bplus bminus hT c
    have hInset : -(T + 1) ≤ -T := neg_le_neg (le_add_of_nonneg_right zero_le_one)
    have hNeg : D.ExactOnStripData A (Iic (-(T+1))) :=
      ⟨fun s hs t y ↦ hTails.hamiltonian s
        (Or.inl ((show s ≤ -(T+1) from hs).trans hInset)) t y,
       fun s hs t y ↦ hTails.complexStructure s
        (Or.inl ((show s ≤ -(T+1) from hs).trans hInset)) t y⟩
    have hPos : D.ExactOnStripData A (Ici (T+1)) :=
      ⟨fun s hs t y ↦ hTails.hamiltonian s (Or.inr hs) t y,
       fun s hs t y ↦ hTails.complexStructure s (Or.inr hs) t y⟩
    have hCap := D.coefficients_at_boundedLength (add_nonneg hT zero_le_one) hNeg hPos
    have hI := originalTube_verticalReadout_injective S i q hq χ hRead
      (Ioo_subset_Icc_self hz) hx
    let held : HilbertParameters → ContinuationData form := fun _ ↦ D
    have hMatch := Coefficients.parameterCoefficients_match_native q clock S i normalize
      hU i.contMDiff hN hiU hleft held χ hχ hq (T+1) hClock hRead tag hCap hz hx hI
    exact hMatch

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCartesianReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedCartesianReadback

end JainFirst.Unconditional.ContinuationActualIndex
