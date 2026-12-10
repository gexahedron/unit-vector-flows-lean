module

public import JainFirst.Unconditional.RelativeContinuationUniversal.Section
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry

/-!
# The actual retained cylindrical round-trip application

The original planar free-region theorem supplies the local visit for every
round-trip solution. Both comparison families, their members, full chords,
physical tube, finite coefficients and weight remain unchanged. The actual
state Fredholm premise is explicit: its same-chart packet attachment is a
separate integration obligation, and is not asserted merely by existence.
-/

@[expose] public noncomputable section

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
/-- The literal original cylindrical homotopy derivative is onto at every
positive neck once its SAME state operator is Fredholm. The required local
free visit is proved for the original solution; it is not an added premise. -/
theorem retained_moving_section_surjective_of_fredholm
    (hT : 0 < p₀.1)
    (hFred : (S.spatialLinearization background CoeffDomain hDomain
      (fun x ↦ Gcoef (p₀, x)) (fun x ↦ Fcoef (p₀, x))
      (contDiffOn_coeff_freeze p₀ hGcoef) (contDiffOn_coeff_freeze p₀ hFcoef)).IsFredholm) :
    let Ψ : StripW1p δ planes 4 × Parameter → StripLp (E := Fibre) 4 :=
      S.spatialRelativeSection background CoeffDomain hDomain p₀ Gcoef Fcoef
        hGcoef hFcoef (|p₀.1| + 3)
    Surjective (fderiv ℝ Ψ ((0 : StripW1p δ planes 4), p₀)) := by
  obtain ⟨left, Visit, hOpen, hNe, hCore, hVisit⟩ :=
    translatedData_one_core_visit hQ W Kfirst Ksecond bfirst bsecond hT.le p₀.2 u
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  exact moving_section_surjective_of_fredholm WB forward Kfirst.family Ksecond.family
    bfirst bsecond S p₀ u hMap background CoeffDomain hDomain Gcoef Fcoef hGcoef hFcoef hBg
    hGnative hFnative hω hT left hOpen hNe (fun z hz ↦ hCore hz) hVisit hFred

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
