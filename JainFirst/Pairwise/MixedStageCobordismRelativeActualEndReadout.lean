module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import JainFirst.Native.GluingConstantStrip

/-!
# Actual fixed-side zero-H strips supply their own readout and frame hypotheses

A true transverse chord gives the full native closed-strip rate in every
physical readout. The actual compactified maps then determine the selected
product rotation frame, with its exact round readout and one constant
symplectic form in that same original fibre.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 170000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- The actual smooth zero-H strip with transverse physical ends produces
both the exponential end certificate and the exact fixed product frame
needed for its measured signed-index comparison. -/
theorem exists_mixedStageCobordismRelativeActualEndFrame {A : StripData (nativeForm D)}
    {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hω : (nativeForm D).IsSymplectic)
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ d : Bool, j₀ (p₀ d) = u.map (side d,mid)) (hp₁ : ∀ d : Bool, j₁ (p₁ d) = u.map (side d,mid))
    (ht : ∀ d, IsCompl (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range) :
    ∃ (r : ℝ) (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
      (e : (Rₘ D) ≃L[ℝ] (Fₘ D)),
      0 < r ∧
      (∀ d, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (u.map (side d,mid)) (!d) r) ∧
      (∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))) ∧
      mixedStageCobordismRelativeRoundReadout D F e ∧
      ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u.map q) (F.frame q x) (F.frame q y) =
        (nativeForm D).eval₂ (u.map (mid,mid)) x y := by
  subst L₀
  subst L₁
  let chord (d : Bool) := if !d then output else input
  have hFace (d : Bool) (t : ChordInterval) : u.map (side d,t) = (chord d).val chordStart := by
    cases d
    · exact (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
    · exact (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  have hChart (d : Bool) := exists_cobordismFixedBoundary_actualEndReadoutJets hω
    (stripData_freezeSmooth_compatible A 0) hL₀ hL₁ u hZero (!d) ((hp₀ d).trans (hFace d mid))
    ((hp₁ d).trans (hFace d mid)) (ht d)
  choose r hr hRead using hChart
  let R := min (r false) (r true)
  have hR : 0 < R := lt_min (hr false) (hr true)
  have he (d : Bool) : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (u.map (side d,mid)) (!d) R := by
    rw [hFace d mid]
    exact (hRead d).of_le (by cases d; exact min_le_left _ _; exact min_le_right _ _)
  obtain ⟨F,e,hF,hFR,hCommon⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D u.map u.smooth
    (fun d ↦ u.map (side d,mid)) (fun d t ↦ (hFace d t).trans (hFace d mid).symm) hR he
  exact ⟨R,F,e,hR,he,hF,hFR,hCommon⟩

end JainFirst.Pairwise
