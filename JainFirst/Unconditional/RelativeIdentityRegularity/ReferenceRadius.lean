module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius

/-!
# Full-radius interface for the retained certified reference

The finite reference readout uses a positive neighborhood inside the
original certified tube.  The existing radius restriction packages that
neighborhood as a spatial tube with the same completed source, value
reader, physical tube and compact tube.  Its maps and frames agree with
the original certified ones everywhere in the restricted region.

This gives a full-radius readout interface for the moving-section
producer.  The restriction is defined from the supplied certificate and
the already constructed local radius; it introduces no independent
geometric selection and no change of the original weight.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {C : CobordismFixedBoundarySpatialSectionData A T δ planes}
  {R : ℝ} {O : Set W}

namespace CertifiedReferenceReadout

variable (Q : CertifiedReferenceReadout C R O)

/-- Restrict the original tube to the finite reference neighborhood. -/
def restrictedTube : SpatialStripTube I (M := M) δ planes :=
  C.S.shrink Q.radius Q.radius_pos Q.radius_le_original

@[simp] theorem restrictedTube_radius : Q.restrictedTube.radius = Q.radius := rfl

@[simp] theorem restrictedTube_value : Q.restrictedTube.value = C.S.value := rfl

@[simp] theorem restrictedTube_tube : Q.restrictedTube.tube = C.S.tube := rfl

@[simp] theorem restrictedTube_compactTube :
    Q.restrictedTube.compactTube = C.S.compactTube := rfl

theorem restrictedTube_region_subset : Q.restrictedTube.region ⊆ C.S.region :=
  C.S.shrink_region_subset Q.radius Q.radius_pos Q.radius_le_original

theorem restrictedTube_core_iff {b : StripW1p δ planes 4}
    (hb : b ∈ Q.restrictedTube.region) :
    b ∈ Q.restrictedTube.core ↔ b ∈ C.S.core :=
  C.S.shrink_core_iff Q.radius Q.radius_pos Q.radius_le_original hb

/-- Every complete compactified chart map is retained on the reference
neighborhood, not only its center or endpoints. -/
theorem restrictedTube_map {b : StripW1p δ planes 4}
    (hb : b ∈ Q.restrictedTube.region) :
    Q.restrictedTube.map b = C.S.map b :=
  C.S.shrink_map Q.radius Q.radius_pos Q.radius_le_original hb

@[simp] theorem restrictedTube_map_zero : Q.restrictedTube.map 0 = u₀ :=
  (C.S.shrink_map_zero Q.radius Q.radius_pos Q.radius_le_original).trans C.centre

/-- The inverse physical frame is the original certified frame throughout
the restricted region, at the same growing weight and trace planes. -/
theorem restrictedTube_frame {b : StripW1p δ planes 4}
    (hb : b ∈ Q.restrictedTube.region) {z : Point} (hz : z ∈ closedStrip) :
    (Q.restrictedTube.frame b z : E ≃L[ℝ] E) = C.S.frame b z :=
  C.S.shrink_frame Q.radius Q.radius_pos Q.radius_le_original hb hz

/-- The exact physical readout now covers the entire radius of the
restricted reference tube required by the moving coefficient producer. -/
theorem restrictedTube_readout_eq
    (z : Point) (hz : z ∈ closedStrip) (x : E)
    (hx : x ∈ ball 0 Q.restrictedTube.radius) :
    certifiedReferenceFiniteReadout T (stripMap Q.compactFeature z, x) =
      i (Q.restrictedTube.tube (z, x)) :=
  Q.readout_eq z hz x hx

/-- The constructed first-jet neighborhood covers that same full radius. -/
theorem restrictedTube_coefficientDomain :
    Q.backgroundDomain ×ˢ ball (0 : E) Q.restrictedTube.radius ⊆
      domain (certifiedReferenceFiniteReadout T) O :=
  Q.coefficientDomain

end CertifiedReferenceReadout
end JainFirst.Unconditional.RelativeIdentityRegularity
