module

public import JainFirst.Unconditional.RelativeContinuationUniversal.Actual
public import TauCeti.Analysis.Fredholm.Stabilization
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic

/-!
# Universal surjectivity from the original geometric Fredholm predecessor

This module consumes the exact conclusion of the existing
continuation-analysis--parameter-fredholm action, on the same section at the
same original datum and weight. It does not construct that predecessor.

The finite neck direction can be removed from a Fredholm operator because
the state inclusion has finite codimension. This recovers the original state
Fredholm property and permits the existing actual-family surjectivity theorem
to be applied without adding a separate state-Fredholm premise.

The action's dependency on continuation-analysis--parameter-fredholm must be
explicit. This is a reduction to that predecessor, not a proof of its remaining
original-operator attachment.
No chart, coefficient witness, family, parameter, full chord or weight changes.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

section ReverseStabilization

variable {X Y Q : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Restricting a Fredholm coproduct to the original state domain preserves
Fredholmness when the omitted parameter domain is finite dimensional. -/
theorem isFredholm_of_coprod_finiteDimensional
    (L : X →L[ℝ] Y) (B : Q →L[ℝ] Y)
    (h : (L.coprod B).IsFredholm) : L.IsFredholm := by
  have hp : ((ContinuousLinearMap.id ℝ X).coprod (0 : Q →L[ℝ] X)).IsFredholm :=
    (ContinuousLinearMap.IsFredholm.id (𝕜 := ℝ) (E := X)).coprod_of_finiteDimensional
      (0 : Q →L[ℝ] X)
  have hi : (ContinuousLinearMap.inl ℝ X Q).IsFredholm := by
    apply hp.comp_iff_right.mp
    simpa only [ContinuousLinearMap.coprod_comp_inl] using
      (ContinuousLinearMap.IsFredholm.id (𝕜 := ℝ) (E := X))
  simpa only [ContinuousLinearMap.coprod_comp_inl] using h.comp hi

end ReverseStabilization

end JainFirst.Pairwise.NativeRelativeContinuationUniversal

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeRelativeContinuation NativeRelativeContinuationMoving NativeRelativeContinuationSection
  GraphTrace NativeCylindricalOriginalEnds CylindricalGraphBraneAttachment
  NativeCylindricalSelectedComparison NativeCylindricalReindex
  Unconditional.CylindricalEndData Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Λ" => HilbertParameters

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)


local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

-- Expand section-dependent notation in this grouped variable command so its
-- binders retain the original section variables without hygienic captures.
variable {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))}
  (S : SpatialStripTube
    (NativeCylindricalAdmissible.Model (NativeCylindricalReindex.RemainingDart edge))
    (M := CobordismFixedBoundaryAmbient
      (NativeCylindricalReindex.RemainingDart edge → UnitSphere)) δ planes)
  (p₀ : Parameter)
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kfirst.family Ksecond.family bfirst bsecond p₀.1 p₀.2)
    (lowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  (hMap : S.map 0 = u.map)
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (background : Point →ᵇ Z) (CoeffDomain : Set Z) (hDomain : IsOpen CoeffDomain)
  (Gcoef : Parameter × (Z ×
      ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) →
    ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²)) →L[ℝ]
      ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²)))
  (Fcoef : Parameter × (Z ×
      ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) →
    ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²)))
  (hGcoef : ContDiffOn ℝ ∞ Gcoef
    (univ ×ˢ (CoeffDomain ×ˢ ball
      (0 : ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) S.radius)))
  (hFcoef : ContDiffOn ℝ ∞ Fcoef
    (univ ×ˢ (CoeffDomain ×ˢ ball
      (0 : ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) S.radius)))
  (hBg : background ∈ boundedCompositionDomain CoeffDomain)
  (hGnative : ∀ q ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball
      (0 : ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) S.radius,
      Gcoef (q, background z, x) =
        (relativeMovingTube (NativeCylindricalAdmissible.bufferedWindow W) forward S p₀.1 q.1).continuationPrincipalInFrame
          (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2) z x)
  (hFnative : ∀ q ∈ movingNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball
      (0 : ((ℂ × (R² × R²)) × (NativeCylindricalReindex.RemainingDart edge → R²))) S.radius,
      Fcoef (q, background z, x) =
        (relativeMovingTube (NativeCylindricalAdmissible.bufferedWindow W) forward S p₀.1 q.1).continuationZerothResidualInFrame
          (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2) z x)

include u hMap hBg hGnative hFnative in
/-- The exact geometric Fredholm predecessor on the retained section
supplies the state Fredholm input internally. The conclusion concerns the
literal full state/neck/relative derivative at the unchanged native solution. -/
theorem retained_moving_section_surjective_of_geometricFredholm
    (hT : 0 < p₀.1)
    (hGeo :
      let Ψ : StripW1p δ planes 4 × Parameter → StripLp (E := Fibre) 4 :=
        S.spatialRelativeSection background CoeffDomain hDomain p₀ Gcoef Fcoef
          hGcoef hFcoef (|p₀.1| + 3)
      (fderiv ℝ (fun q : StripW1p δ planes 4 × ℝ ↦ Ψ (q.1, (q.2, p₀.2)))
        ((0 : StripW1p δ planes 4), p₀.1)).IsFredholm) :
    let Ψ : StripW1p δ planes 4 × Parameter → StripLp (E := Fibre) 4 :=
      S.spatialRelativeSection background CoeffDomain hDomain p₀ Gcoef Fcoef
        hGcoef hFcoef (|p₀.1| + 3)
    Surjective (fderiv ℝ Ψ ((0 : StripW1p δ planes 4), p₀)) := by
  let L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
    S.spatialLinearization background CoeffDomain hDomain
      (fun x ↦ Gcoef (p₀, x)) (fun x ↦ Fcoef (p₀, x))
      (contDiffOn_coeff_freeze p₀ hGcoef) (contDiffOn_coeff_freeze p₀ hFcoef)
  obtain ⟨Bparam, _hTotal, hGeometric, _hNeckReadout⟩ :=
    moving_geometric_hasFDerivAt WB forward Kfirst.family Ksecond.family
      bfirst bsecond S p₀ u hMap background CoeffDomain hDomain
      Gcoef Fcoef hGcoef hFcoef hBg hGnative hFnative
  have hL : L.IsFredholm := by
    apply isFredholm_of_coprod_finiteDimensional
      (X := StripW1p δ planes 4) (Y := StripLp (E := Fibre) 4) (Q := ℝ)
      L (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ (Λ × Λ)))
    rw [← hGeometric.fderiv]
    exact hGeo
  exact retained_moving_section_surjective_of_fredholm hQ W Kfirst Ksecond
    bfirst bsecond S p₀ u hMap background CoeffDomain hDomain
    Gcoef Fcoef hGcoef hFcoef hBg hGnative hFnative hT hL

end JainFirst.Pairwise.NativeRelativeContinuationUniversal


