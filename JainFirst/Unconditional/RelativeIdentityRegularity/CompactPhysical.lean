module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.FlowBound
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactBranes
import all JainFirst.NativeInterface.V2.Strips

/-!
# Stationary physical strips in a finite sphere product

Use the full Hamiltonian chord and its final-time spectral representative.
Conjugation moves the lower brane by the time-one flow and fixes the upper
brane. It preserves stationarity and the chosen weight.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise ContinuationWeight
  CylindricalEndData.ImageEnd.Transport CylindricalRegularity.Diagonal.Transport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 160000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]
  [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
  (hLow : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
  (hHigh : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
  {L₀ L₁ : Set (D → UnitSphere)} (hlow : low.support = L₀) (hhigh : high.support = L₁)
  {A : StripData (sphereProductForm D)} {input output : HamiltonianChord A L₀ L₁}
  {δ gap : ℝ}

include hLow hHigh hlow hhigh in
/-- Use the supplied brane structures on the two original supports. -/
theorem stationary_zero_hamiltonian
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hδ : 0 < δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization A low high (fun _ x ↦ x) input gap)
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    ActualStripStateRegular low high δ u := by
  let j₀ : SmoothEmbedding low.model I ∞ low.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ : SmoothEmbedding high.model I ∞ high.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using hlow
  have hr₁ : range ⇑j₁ = L₁ := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using hhigh
  have hl : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding low.model (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hh : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding high.model (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  clear hlow hhigh
  subst L₀ L₁
  have hSpec' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) input gap := by
    rw [hj₀,hj₁]
    exact hSpec
  have h := stationary_at_gap (i := cobordismFixedBoundary_sphereProductInclusion D) hω hZero hl hh
    (by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
      exact norm_mvfderiv_sphereProductInclusion D) hδ hg hSpec' u hu
  rw [hj₀,hj₁] at h
  exact h

include hLow hHigh hlow hhigh in
/-- Return to the physical Hamiltonian coordinates at exactly the same weight. -/
theorem stationary_physical
    (hδ : 0 < δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization (chordFinalFrameData A hω)
      (chordFinalLowerBrane A low) high (fun _ x ↦ x)
      (chordFinalFrameChord A hω input) gap)
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    ActualStripStateRegular low high δ u := by
  have hlo : (chordFinalLowerBrane A low).support = chordFinalLower A L₀ := by
    rw [chordFinalLowerBrane_support, hlow]
  have : (chordFinalLowerBrane A low).model.Boundaryless :=
    inferInstanceAs low.model.Boundaryless
  have : IsManifold (chordFinalLowerBrane A low).model ∞ (chordFinalLowerBrane A low).carrier :=
    inferInstanceAs (IsManifold low.model ∞ low.carrier)
  have hreg := stationary_zero_hamiltonian (chordFinalLowerBrane A low) high
    (ContinuationWeight.chordFlowForward_lagrangianEmbedding A hω (I₀ := low.model) (i₀ := low.embedding) hLow) hHigh
    hlo hhigh (fun _ _ ↦ rfl) hδ hg hSpec (chordFinalFrameStrip hω u)
    (fun h ↦ hu ((chordFinalFrameStrip_nonstationary_iff hω u).mp h))
  exact actualStripStateRegular_of_finalFrame_moved A hω low high
    (hLow.isImmersion.contMDiff.mdifferentiable (by simp)) hlow hhigh
    (chordFrameNormBound_of_sphereProduct A) u (chordFinalFrameStrip hω u) rfl hreg

end JainFirst.Unconditional.RelativeIdentityRegularity
