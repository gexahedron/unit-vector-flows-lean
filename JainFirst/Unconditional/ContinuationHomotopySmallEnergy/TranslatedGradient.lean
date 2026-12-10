module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedActualReadings
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedFamilyApplication
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ExactCollars

/-!
# Uniform small energy for the original relative moving homotopy

One threshold and one constant are chosen before the neck, strip, endpoints,
source centre and radius. The four compact-family estimates are applied via
the exact readings of the original translated data and full moving lower
support. No limiting one-way datum replaces a finite-neck member.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeCylindricalSelectedComparison Unconditional.ContinuationData
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F

/-- The actual moving round trip, uniform over every nonnegative neck and
every closed-strip centre. The only geometric inputs are the original fixed
Lagrangian embeddings and the compact confinement carrier. -/
theorem exists_original_translated_gradient
    (P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))) (forward : Bool)
    (hf : (form).IsNondegenerate)
    {A : StripData form} {O Kaux : Set M}
    (Kfirst Ksecond : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O Kaux)
    (bfirst bsecond : Λ) (c : Λ × Λ)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hLo : hf.IsLagrangianEmbedding I₀ j₀) (hUp : hf.IsLagrangianEmbedding I₁ j₁)
    (hclLo : IsClosed (range j₀)) (hclUp : IsClosed (range j₁))
    (hRange : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ T ≥ 0,
      ∀ {input output : C(ChordInterval,M)}
        (u : ContinuationStrip (translatedData Kfirst Ksecond bfirst bsecond T c)
          (fun q ↦ cobordismFixedBoundaryLower (profile W forward T q) P)
          (fun _ ↦ range j₁) input output),
      MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1/4 →
      r^2 + ∫ q in ball z r ∩ closedStrip,
        continuationDensity (translatedData Kfirst Ksecond bfirst bsecond T c) u.map q < δ →
      r^2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖^2 ≤
        C * (r^2 + ∫ q in ball z r ∩ closedStrip,
          continuationDensity (translatedData Kfirst Ksecond bfirst bsecond T c) u.map q) := by
  let Dshort := translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c
  have hAffineLower (dir : Bool) (a : ℝ) (_ha : a ∈ Icc (0 : ℝ) 1)
      (q : R2) (hq : q.2 = 0) :
      affineLowerLabel W P dir q.1 =
        planarGaugeMotion W (affineClockExtended dir (a,q)) '' range j₀ := by
    rw [hRange,affineClockExtended_lower dir a hq]
    exact planarGaugeMotion_lower_image W _ P
  have hShortLower (k a : ℝ) (_ha : a ∈ Icc (0 : ℝ) 1)
      (q : R2) (hq : q.2 = 0) :
      roundTripLowerLabel W P forward a (q.1+k) =
        planarGaugeMotion W (translatedClockExtended forward k (a,q)) '' range j₀ := by
    rw [hRange,translatedClockExtended_lower forward k a hq]
    exact planarGaugeMotion_lower_image W _ P
  obtain ⟨δL,hδL,CL,hCL,hGL⟩ := exists_uniform_native_reading_gradient W
    (affineClockExtended forward) (affineClockExtended_smooth forward) hf
    (affineSmoothFamily Kfirst bfirst c.1) hLo hUp hclLo hclUp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hK
    (fun _ s ↦ affineLowerLabel W P forward s) (hAffineLower forward)
    (fun a _ q hq ↦ affineClockExtended_upper forward a hq)
  obtain ⟨δR,hδR,CR,hCR,hGR⟩ := exists_uniform_native_reading_gradient W
    (affineClockExtended (!forward)) (affineClockExtended_smooth (!forward)) hf
    (affineSmoothFamily Ksecond bsecond c.2) hLo hUp hclLo hclUp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hK
    (fun _ s ↦ affineLowerLabel W P (!forward) s) (hAffineLower (!forward))
    (fun a _ q hq ↦ affineClockExtended_upper (!forward) a hq)
  obtain ⟨δ₀,hδ₀,C₀,hC₀,hG₀⟩ := exists_uniform_native_reading_gradient W
    (translatedClockExtended forward 0) (translatedClockExtended_smooth forward 0) hf
    (sourceShiftSmoothFamily Dshort 0) hLo hUp hclLo hclUp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hK
    (fun a s ↦ roundTripLowerLabel W P forward a (s+0)) (hShortLower 0)
    (fun a _ q hq ↦ translatedClockExtended_upper forward 0 a hq)
  obtain ⟨δ₁,hδ₁,C₁,hC₁,hG₁⟩ := exists_uniform_native_reading_gradient W
    (translatedClockExtended forward 1) (translatedClockExtended_smooth forward 1) hf
    (sourceShiftSmoothFamily Dshort 1) hLo hUp hclLo hclUp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hK
    (fun a s ↦ roundTripLowerLabel W P forward a (s+1)) (hShortLower 1)
    (fun a _ q hq ↦ translatedClockExtended_upper forward 1 a hq)
  let δ := min (min δL δR) (min δ₀ δ₁)
  let C := CL+CR+C₀+C₁
  have hδ : 0 < δ := lt_min (lt_min hδL hδR) (lt_min hδ₀ hδ₁)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdL : δ ≤ δL := (min_le_left _ _).trans (min_le_left _ _)
  have hdR : δ ≤ δR := (min_le_left _ _).trans (min_le_right _ _)
  have hd₀ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,C,hC,?_⟩
  intro T hT input output u hConf z r hz hr hr4 hsmall
  have hm : 0 ≤ r^2 + ∫ q in ball z r ∩ closedStrip,
      continuationDensity (translatedData Kfirst Ksecond bfirst bsecond T c) u.map q :=
    add_nonneg (sq_nonneg _) (continuation_ball_mass_nonneg u z r)
  by_cases hshort : T ≤ 1
  · have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT,hshort⟩
    rcases original_short_neck_central_reading W P forward Kfirst Ksecond bfirst bsecond c
      hTI hr4 z with hzero | hone
    · obtain ⟨z',shift,hs,hread⟩ := hzero
      have h := hG₀ T hTI u hread hz hs hr hr4 hConf (hsmall.trans_le hd₀)
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)
    · obtain ⟨z',shift,hs,hread⟩ := hone
      have h := hG₁ T hTI u hread hz hs hr hr4 hConf (hsmall.trans_le hd₁)
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)
  · have hlong : 1 ≤ T := by linarith
    have hα := relativeScale_mem_parameterInterval hT
    rcases original_long_neck_central_reading W P forward Kfirst Ksecond bfirst bsecond c
      hlong hr4 z with hleft | hright
    · obtain ⟨z',shift,hs,hread⟩ := hleft
      have h := hGL (relativeScale T) hα u hread hz hs hr hr4 hConf (hsmall.trans_le hdL)
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)
    · obtain ⟨z',shift,hs,hread⟩ := hright
      have h := hGR (relativeScale T) hα u hread hz hs hr hr4 hConf (hsmall.trans_le hdR)
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
