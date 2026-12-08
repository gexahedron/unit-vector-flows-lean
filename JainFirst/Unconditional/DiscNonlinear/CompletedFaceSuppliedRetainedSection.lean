module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeakRegionReadback
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! The native completed section on a given physical tube, with a given
original offset and pointwise physical coefficients on that same tube.
This construction never changes the family, scale, radius or frames. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2 Pairwise.OrdinaryStagePreglue JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E Z H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M}

/-- Builds the exact native chart on the supplied S. The HEq accounts
only for the plane parameter of the record; S is the actual tube. -/
theorem exists_retained_native_disc_section_of_supplied_physical_data
    (A : StripData form) (x : HamiltonianChord A L₀ L₁)
    (lower upper : BraneData I M) (hL : lower.support = L₀) (hUpp : upper.support = L₁)
    (hδ : 0 < δ) (centre : C(Sq,M))
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = centre)
    (hEnds : ∀ b t, S.map b (chordStart,t) = x.val t ∧ S.map b (chordFinish,t) = x.val t)
    (hBoundary : ∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ),
      stripMap (S.map b) (s,if side then 1 else 0) ∈ (if side then upper else lower).support)
    (hLower : ∀ b ∈ S.core, ∀ s v,
      S.frame b (s,0) v ∈ planes false s ↔ lower.TangentAt (stripMap (S.map b) (s,0)) v)
    (hUpper : ∀ b ∈ S.core, ∀ s v,
      S.frame b (s,1) v ∈ planes true s ↔ upper.TangentAt (stripMap (S.map b) (s,1)) v)
    (hNorm : ∃ C > (0 : ℝ), ∀ b ∈ S.region, ∀ z ∈ closedStrip, ∀ v,
      ‖S.frame b z v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ≤ C * ‖S.frame b z v‖)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hBg : background ∈ boundedCompositionDomain U)
    (hCoe : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) S.radius,
      G (background z,v) = S.pairPrincipalInFrame A z v ∧
      F (background z,v) = S.pairZerothResidualInFrame A z v)
    (e : StripLp (E := E) 4)
    (he : (e : Point → E) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • F (background z,0)) :
    ∃ Q : RetainedNativeDiscSection A x lower upper centre δ,
      Q.chart.planes = planes ∧ HEq Q.tube S ∧ Q.tube.radius = S.radius ∧
        Q.tube.compactTube = S.compactTube := by
  let c : StripSectionChart (I := I) (M := M) A x x 4 δ :=
    spatialOffsetChart S background U hU G F hG hF A x x e
  have hPhys (b : StripW1p δ planes 4) (hb : b ∈ S.core) :
      (S.spatialOffsetSection background U hU G F hG hF e b : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z) :=
    spatialOffset_ae_physical S background U hU G F hG hF A hBg
      (fun z hz v hv ↦ (hCoe z hz v hv).1) (fun z hz v hv ↦ (hCoe z hz v hv).2) e he hb
  have hReal : c.SectionRealized A x x lower upper :=
    spatialOffsetChart_realized S background U hU G F hG hF A x x e
      lower upper hL hUpp hδ hBg hPhys hLower hUpper hNorm
  let Q : RetainedNativeDiscSection A x lower upper centre δ :=
    { chart := c
      tube := S
      region_eq := rfl
      core_eq := rfl
      map_eq := rfl
      frame_eq := fun _ _ _ ↦ rfl
      zero_core := S.zero_mem_core
      centre_eq := hMap
      ends := hEnds
      original_boundary := hBoundary
      realized := hReal
      weak_section := fun b hb ↦
        S.spatialOffsetSection_ae_original_pair_coefficients A background U hU G F hG hF hBg
          hCoe e he b hb
      linearization := S.spatialLinearization background U hU G F hG hF
      linearization_eq := S.spatialOffsetSection_hasFDerivAt_zero background U hU G F hG hF e hBg }
  exact ⟨Q,rfl,HEq.rfl,rfl,rfl⟩

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_native_disc_section_of_supplied_physical_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.exists_retained_native_disc_section_of_supplied_physical_data
