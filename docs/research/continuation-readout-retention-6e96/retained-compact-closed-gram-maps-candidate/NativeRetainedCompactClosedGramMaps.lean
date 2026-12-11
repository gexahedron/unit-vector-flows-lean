module

public import JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
public import JainFirst.Pairwise.NativeRetainedCompactBoundaryGramTransport
import all JainFirst.Pairwise.NativeRetainedCompactReadoutUniform

/-!
# Closed-strip regularity and inverse identities for the original Gram maps

The original retained readout and the actual current framed section stay
fixed. Smoothness is proved on any specified subset of the closed strip
from the smooth recovered coordinates there. The proof differentiates
only the open fibre variable to identify the literal vertical maps;
it does not infer source-neighborhood smoothness at a strip boundary.

The inverse identities use the literal common physical point and the
original fibre-radius memberships. Boundary-plane transport and completed
weighted cutoff estimates are separate attachments.

Uncompiled research source.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 240000

local instance retainedClosedGramExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Feature" => CompactReadoutFeature D


section ClosedInverse

variable {δ : ℝ} {planes₀ planes₁ : Bool → ℝ → Submodule ℝ Fibre}

/-- At a closed-strip point representing the same physical point, the
literal Gram maps in both directions are inverse to one another. -/
theorem retainedCompactGramChange_inverse_closed
    (S₀ : SpatialStripTube I (M := Target) δ planes₀)
    (S₁ : SpatialStripTube I (M := Target) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) {z : Point}
    (hz : z ∈ Floer.closedStrip)
    (hx₀ : ξ₀ z ∈ ball (0 : Fibre) S₀.radius)
    (hx₁ : ξ₁ z ∈ ball (0 : Fibre) S₁.radius)
    (hPoint : S₀.tube (z + (shift₀, 0), ξ₀ z) =
      S₁.tube (z + (shift₁, 0), ξ₁ z)) (a : Fibre) :
    retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁ z
        (retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀ z a) = a ∧
      retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀ z
        (retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁ z a) = a := by
  constructor
  · rw [retainedCompactGramChange_apply_eq_native_closed S₀ S₁
      shift₀ shift₁ ξ₀ ξ₁ hz hx₀ hx₁ hPoint,
      retainedCompactGramChange_apply_eq_native_closed S₁ S₀
      shift₁ shift₀ ξ₁ ξ₀ hz hx₁ hx₀ hPoint.symm]
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  · rw [retainedCompactGramChange_apply_eq_native_closed S₁ S₀
      shift₁ shift₀ ξ₁ ξ₀ hz hx₁ hx₀ hPoint.symm,
      retainedCompactGramChange_apply_eq_native_closed S₀ S₁
      shift₀ shift₁ ξ₀ ξ₁ hz hx₀ hx₁ hPoint]
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

end ClosedInverse

section OriginalReadout

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
  {form : SmoothTwoForm I Target} {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, Target)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} (C : FixedSphereProductReadout j₀ j₁ v δ Rcut)
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData I Target}
  {input output : C(ChordInterval, Target)}


/-- Both actual original Gram maps are smooth on the specified closed-strip
region. The chosen recovery is an input and is never reselected. -/
theorem retainedCompactGramChanges_contDiffOn_closed
    (A : FixedCoefficients incl F)
    (centre : C(Square, Target))
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (ξ : Point → Fibre) (S : Set Point)
    (hS : S ⊆ Floer.closedStrip) (hξ : ContDiffOn ℝ ∞ ξ S)
    (hξBall : ∀ z ∈ S, ξ z ∈ ball (0 : Fibre) C.tube.radius) :
    ContDiffOn ℝ ∞
      (retainedCompactGramChange W.tube C.tube 0 shift (fun _ ↦ 0) ξ) S ∧
      ContDiffOn ℝ ∞
        (retainedCompactGramChange C.tube W.tube shift 0 ξ (fun _ ↦ 0)) S := by
  have hShift (z : Point) (hz : z ∈ Floer.closedStrip) :
      z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hCshift : ContDiffOn ℝ ∞
      (fun z : Point ↦ C.feature (z + (shift, 0))) S :=
    C.feature_smooth.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz ↦ hShift z (hS hz))
  let Vpre (z : Point) :=
    fiberDerivative A.readout (stripMap W.features z, (0 : Fibre))
  let Vcomp (z : Point) :=
    fiberDerivative C.readout (C.feature (z + (shift, 0)), ξ z)
  have hVpreAll : ContDiffOn ℝ ∞ (fiberDerivative A.readout) univ :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).contDiffOn
  have hVcompAll : ContDiffOn ℝ ∞ (fiberDerivative C.readout) univ :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative C.readout_smooth).contDiffOn
  have hVpre : ContDiffOn ℝ ∞ Vpre S :=
    hVpreAll.comp ((W.features_smooth.mono hS).prodMk contDiffOn_const)
      (fun _ _ ↦ mem_univ _)
  have hVcomp : ContDiffOn ℝ ∞ Vcomp S :=
    hVcompAll.comp (hCshift.prodMk hξ) (fun _ _ ↦ mem_univ _)
  have hPreInjective (z : Point) : Injective (Vpre z) :=
    A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2))
  have hCompInjective (z : Point) (hz : z ∈ S) : Injective (Vcomp z) := by
    have hDomain := C.coefficientDomain
      (show (C.background (z + (shift, 0)), ξ z) ∈
          C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius from
        ⟨C.background_mem (subset_closure (mem_range_self _)), hξBall z hz⟩)
    rw [C.background_jet _ (hShift z (hS hz))] at hDomain
    exact hDomain.1
  have hRpre : ContDiffOn ℝ ∞
      (fun z ↦ cobordismFixedBoundary_smoothLeftInverse (Vpre z)) S :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hVpre
      (fun z _ ↦ hPreInjective z)
  have hRcomp : ContDiffOn ℝ ∞
      (fun z ↦ cobordismFixedBoundary_smoothLeftInverse (Vcomp z)) S :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hVcomp hCompInjective
  have hMfinite : ContDiffOn ℝ ∞
      (fun z ↦ (cobordismFixedBoundary_smoothLeftInverse (Vpre z)).comp (Vcomp z)) S :=
    hRpre.clm_comp hVcomp
  have hNfinite : ContDiffOn ℝ ∞
      (fun z ↦ (cobordismFixedBoundary_smoothLeftInverse (Vcomp z)).comp (Vpre z)) S :=
    hRcomp.clm_comp hVpre
  have hWRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) W.tube.radius,
      A.readout (stripMap W.features z, x) = ι (W.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← retained_uniform_inclusion_eq]
    exact W.readout_tube z hz x (by rwa [← W.tube_radius])
  have hCRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
      C.readout (C.feature z, x) = ι (C.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← retained_uniform_inclusion_eq]
    exact C.readout_eq z hz x hx
  have hBoth (z : Point) (hz : z ∈ S) :
      retainedCompactGramChange W.tube C.tube 0 shift (fun _ ↦ 0) ξ z =
        (cobordismFixedBoundary_smoothLeftInverse (Vpre z)).comp (Vcomp z) ∧
      retainedCompactGramChange C.tube W.tube shift 0 ξ (fun _ ↦ 0) z =
        (cobordismFixedBoundary_smoothLeftInverse (Vcomp z)).comp (Vpre z) := by
    have hVP : vertical (W.tube.ambientShift ι 0) z (0 : Fibre) = Vpre z := by
      simpa only [zero_add, add_zero] using
        (retained_uniform_shifted_vertical_eq W.tube A.readout A.readout_smooth
          (stripMap W.features) hWRead 0 (hS hz) (mem_ball_self W.tube.radius_pos))
    have hVC : vertical (C.tube.ambientShift ι shift) z (ξ z) = Vcomp z :=
      retained_uniform_shifted_vertical_eq C.tube C.readout C.readout_smooth
        C.feature hCRead shift (hS hz) (hξBall z hz)
    constructor
    · change (cobordismFixedBoundary_smoothLeftInverse
        (vertical (W.tube.ambientShift ι 0) z 0)).comp
          (vertical (C.tube.ambientShift ι shift) z (ξ z)) = _
      rw [hVP, hVC]
    · change (cobordismFixedBoundary_smoothLeftInverse
        (vertical (C.tube.ambientShift ι shift) z (ξ z))).comp
          (vertical (W.tube.ambientShift ι 0) z 0) = _
      rw [hVP, hVC]
  exact ⟨hMfinite.congr (fun z hz ↦ (hBoth z hz).1),
    hNfinite.congr (fun z hz ↦ (hBoth z hz).2)⟩

end OriginalReadout

end JainFirst.Pairwise.NativeRelativeContinuationSection
