module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyCentral

/-!
# Applying the proved compact-family estimate to an original native strip

Only exact coefficient and lower-label identities are required of a source
reading. The analytical estimate is obtained here from the compact-family
theorem. Its local mass and the ambient derivative are then read back to
the original continuation strip, including both boundary lines.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationChordEnds Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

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
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- Compact-family constants apply to every exact local reading of an
original native strip. No analytic estimate is supplied as a premise. -/
theorem exists_uniform_native_reading_gradient
    (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hf : (form).IsNondegenerate) (D : SmoothFamily form)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {A : Set ℝ} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (L : ℝ → ℝ → Set M)
    (hLower : ∀ a ∈ A, ∀ q : R2, q.2 = 0 →
      L a q.1 = planarGaugeMotion W (κ (a,q)) '' range j₀)
    (hUpper : ∀ a ∈ A, ∀ q : R2, q.2 = 1 → κ (a,q) = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ a ∈ A,
      ∀ {D₀ : ContinuationData form} {lower : ChordInterval → Set M}
        {input output : C(ChordInterval,M)}
        (u : ContinuationStrip D₀ lower (fun _ ↦ range j₁) input output)
        {z z' : R2} {shift r : ℝ},
      SourceReading D₀ (D.data a) (fun s ↦ lower (stripParameter s)) (L a) z z' shift r →
      z ∈ closedStrip → |z'.1| ≤ 5/4 → 0 < r → r ≤ 1/4 →
      MapsTo (stripMap u.map) closedStrip K →
      r^2 + ∫ q in ball z r ∩ closedStrip, continuationDensity D₀ u.map q < δ →
      r^2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖^2 ≤
        C * (r^2 + ∫ q in ball z r ∩ closedStrip, continuationDensity D₀ u.map q) := by
  let S : Set R2 := Icc (-(3/2) : ℝ) (5/2) ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,C,hC,hgrad⟩ := exists_uniform_family_central_gradient W κ hκ hf D
    hj₀ hj₁ hc₀ hc₁ hA hS hK
  refine ⟨δ,hδ,C,hC,?_⟩
  intro a ha D₀ lower input output u z z' shift r hread hz hsz hr hr4 hConf hsmall
  let w := stripMap (compactStripShift shift u.map)
  have hz' : z' ∈ closedStrip := hread.closedStrip hz
  have hw : ContMDiffOn Ib I 3 w closedStrip :=
    (u.compactStripShift_smooth shift).of_le (by simp)
  have hEq : ∀ q ∈ ball z' r, q ∈ openStrip →
      ContinuationEquationAt (D.data a) w q :=
    fun q hq hqo ↦ shifted_continuation_equation_of_agrees u shift hqo (hread.datum q hq)
  have hLo : ∀ q ∈ ball z' r, q.2 = 0 →
      w q ∈ planarGaugeMotion W (κ (a,q)) '' range j₀ := by
    intro q hq hq0
    have h0 : chordParameter 0 = chordStart := by apply Subtype.ext; simp [chordParameter]
    have hu : w q ∈ lower (stripParameter (q.1+shift)) := by
      simpa only [w,stripMap_compactStripShift,stripMap,hq0,h0] using
        u.atLower (stripParameter (q.1+shift))
    rw [hread.lower q hq,hLower a ha q hq0] at hu
    exact hu
  have hUp : ∀ q ∈ ball z' r, q.2 = 1 → w q ∈ range j₁ := by
    intro q _ hq1
    have h1 : chordParameter 1 = chordFinish := by apply Subtype.ext; simp [chordParameter]
    simpa only [w,stripMap_compactStripShift,stripMap,hq1,h1] using
      u.atUpper (stripParameter (q.1+shift))
  have hB : ball z' r ∩ closedStrip ⊆ S := by
    intro q hq
    have hs : z'.1 ∈ Icc (-(5/4) : ℝ) (9/4) :=
      ⟨(abs_le.1 hsz).1,by linarith [(abs_le.1 hsz).2]⟩
    exact ⟨short_neck_central_ball hr4 hs q hq.1,hq.2⟩
  have hwConf : MapsTo w (ball z' r ∩ closedStrip) K := by
    intro q hq
    rw [show w q = stripMap u.map (q+(shift,0)) by
      simp only [w,stripMap_compactStripShift]
      congr 1
      ext <;> simp]
    apply hConf
    simpa only [closedStrip,mem_ofPred_eq,Prod.snd_add,add_zero] using hq.2
  have hDensity : (fun q ↦ continuationRawDensity (D.data a) w q) =
      continuationDensity (D.data a) (compactStripShift shift u.map) :=
    funext fun q ↦ continuationRawDensity_native _ _ q
  have hInt : IntegrableOn (continuationRawDensity (D.data a) w)
      (ball z' r ∩ closedStrip) := by
    rw [hDensity]
    exact shifted_continuation_density_integrable_of_agrees u shift
      (isOpen_ball.measurableSet.inter
        (isClosed_Icc.preimage continuous_snd).measurableSet)
      inter_subset_right (fun q hq ↦ hread.datum q hq.1)
  have hMass := shifted_continuation_local_mass_of_agrees u shift z' r
    (fun q hq ↦ hread.datum q hq.1)
  rw [hread.centre] at hMass
  have h := hgrad a ha hz' hsz hr hr4 hw hEq hLo hUp
    (fun q _ hq1 ↦ hUpper a ha q hq1) hB hwConf hInt
    (by rw [hDensity,hMass]; exact hsmall)
  rw [hDensity,hMass] at h
  have hder := shifted_continuation_ambient_derivative u shift
    ((ι).contMDiff.of_le (by simp)) hz'
  rw [hread.centre] at hder
  simpa only [w,hder] using h

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
