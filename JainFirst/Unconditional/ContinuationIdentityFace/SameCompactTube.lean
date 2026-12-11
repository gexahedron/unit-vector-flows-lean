module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-!
# Identity derivatives on the same retained compact geometry

The completed value reader is determined by its actual smooth-core readout.
Two tubes with the same compact geometry and weighted trace domain agree
after restriction to their common radius. This identifies the derivative
of an arbitrary supplied identity section without selecting a new packet
or assuming its index.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.ContinuationIdentityFace

open Floer JainFirst.Pairwise NativeInterface.V2
open JainFirst.Unconditional.RelativeIdentityRegularity
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section TubeGeometry

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Equality on smooth compact jets extends to the whole completion. -/
theorem spatialTube_value_eq
    (S T : SpatialStripTube I (M := M) δ planes) : S.value = T.value := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_stripCore_preimage δ planes 4))
  rintro b ⟨ξ, hξ, _, _, hjet⟩
  apply ZeroAtInftyContinuousMap.ext
  intro z
  exact (S.value_smooth ξ b hξ hjet z).trans (T.value_smooth ξ b hξ hjet z).symm

/-- Equal compact geometry gives literal equality of restricted tubes,
including their inverse fibre frames and completed value readers. -/
theorem spatialTubes_shrink_eq_of_compactTube_eq
    (S T : SpatialStripTube I (M := M) δ planes)
    (hTube : S.compactTube = T.compactTube)
    (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.radius) (hrT : r ≤ T.radius) :
    S.shrink r hr hrS = T.shrink r hr hrT := by
  apply spatialTube_eq_of_coordinates
  · exact spatialTube_value_eq S T
  · rfl
  · funext p
    rcases p with ⟨z, x⟩
    change S.tube (z, x) = T.tube (z, x)
    rw [← S.compactTube_pullback, ← T.compactTube_pullback, hTube]
  · exact hTube

end TubeGeometry

section IdentityDerivative

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4
local notation "Target" => StripLp (E := E) 4

/-- The physical identity readout of any continuous supplied section on
the retained compact tube determines its literal completed derivative.
Only a common radius is used; the given section and weight are unchanged. -/
theorem identity_fderiv_eq_certifiedLinearization_of_same_compactTube
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (S : SpatialStripTube I (M := M) δ planes)
    (hTube : S.compactTube = T.tube)
    (Ψ : State → Target) (hΨ : ContinuousOn Ψ S.region)
    (hIdentity : ∀ b ∈ S.core, (Ψ b : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z)) :
    fderiv ℝ Ψ 0 = C.linearization := by
  let r := min C.S.radius S.radius
  have hr : 0 < r := lt_min C.S.radius_pos S.radius_pos
  have hrC : r ≤ C.S.radius := min_le_left _ _
  have hrS : r ≤ S.radius := min_le_right _ _
  have hSame : C.S.shrink r hr hrC = S.shrink r hr hrS :=
    spatialTubes_shrink_eq_of_compactTube_eq C.S S
      (C.compactTube_eq.trans hTube.symm) r hr hrC hrS
  apply identitySlice_fderiv_eq_certifiedLinearization_on_shrink
    u T h₀ h₁ hZero C r hr hrC (fun p : State × Unit ↦ Ψ p.1) ()
  · apply hΨ.mono
    rw [hSame]
    exact S.shrink_region_subset r hr hrS
  · intro b hb
    have hb' : b ∈ (S.shrink r hr hrS).core := by rwa [← hSame]
    have hbRegion : b ∈ (S.shrink r hr hrS).region :=
      (S.shrink r hr hrS).core_subset_region hb'
    have hbS : b ∈ S.core := (S.shrink_core_iff r hr hrS hbRegion).1 hb'
    have hMap : (C.S.shrink r hr hrC).map b = S.map b := by
      rw [hSame]
      exact S.shrink_map r hr hrS hbRegion
    filter_upwards [hIdentity b hbS,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hId hz
    have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    have hFrame : ((C.S.shrink r hr hrC).frame b z : E ≃L[ℝ] E) = S.frame b z := by
      rw [hSame]
      exact S.shrink_frame r hr hrS hbRegion hzC
    have hResidual :
        (continuationNativeResidual (ContinuationData.ofStripData A)
          ((C.S.shrink r hr hrC).map b) z : E) =
        continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z :=
      congrArg (fun v : C(Square, M) ↦
        (continuationNativeResidual (ContinuationData.ofStripData A) v z : E)) hMap
    exact hId.trans (congrArg₂
      (fun (e : E ≃L[ℝ] E) (v : E) ↦ Real.exp (δ * |z.1|) • e v) hFrame hResidual).symm

/-- A supplied equality of the literal plane fields transports only the
auxiliary ordinary certificate.  The continuation section and its
completed state derivative are the originally supplied functions. -/
theorem identity_fderiv_eq_certifiedLinearization_of_same_compactTube_planes
    {P : Bool → ℝ → Submodule ℝ E}
    (hPlanes : P = planes)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ P)
    (S : SpatialStripTube I (M := M) δ P)
    (hTube : S.compactTube = T.tube)
    (Ψ : StripW1p δ P 4 → StripLp (E := E) 4) (hΨ : ContinuousOn Ψ S.region)
    (hIdentity : ∀ b ∈ S.core, (Ψ b : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z)) :
    fderiv ℝ Ψ 0 = C.linearization := by
  subst P
  exact identity_fderiv_eq_certifiedLinearization_of_same_compactTube
    u T h₀ h₁ hZero C S hTube Ψ hΨ hIdentity

end IdentityDerivative

end JainFirst.Unconditional.ContinuationIdentityFace
