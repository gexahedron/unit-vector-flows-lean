module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer
public import JainFirst.Unconditional.RelativeIdentityRegularity.SameTube
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius

/-!
# The identity slice has the original certified state derivative

For an arbitrary fixed parameter of a joint section on the exact supplied
cylindrical tube, its off-shell identity residual determines the completed
state derivative.  The proof intersects its open domain with an original
value ball, uses the physical residual of the certified ordinary section,
and extends equality from the dense smooth core.  The target needs no
Fredholm, differentiability, index or surjectivity premise.

These comparisons retain the original certified section and weighted state
coordinates.  The concrete moving-section and selected-packet consumers
supply the actual readout and use the original cylindrical surjectivity.
The unused stage-wrapper variants are preserved with their original source
under `docs/research/relative-identity-aa86/uncompiled/realized-wrappers-926a/`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CertifiedSection

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := E) 4

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Any fixed identity slice on the exact supplied weighted tube has the
literal certified derivative.  Only continuity and the physical readout of
that slice on its own open neighborhood are required. -/
theorem identitySlice_fderiv_eq_certifiedLinearization
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    {Λ : Type} (Ψ : State × Λ → Range) (c : Λ)
    {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hΨ : ContinuousOn (fun b ↦ Ψ (b,c)) U)
    (hIdentity : ∀ b ∈ C.S.core ∩ U, (Ψ (b,c) : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • C.S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (C.S.map b) z)) :
    fderiv ℝ (fun b ↦ Ψ (b,c)) 0 = C.linearization := by
  let ρ := min C.S.radius T.radius
  let V : Set State := U ∩ (C.S.fullBoundedValue ⁻¹' ball 0 ρ)
  have hρ : 0 < ρ := lt_min C.S.radius_pos T.radius_pos
  have hV : IsOpen V := hU.inter (isOpen_ball.preimage C.S.fullBoundedValue.continuous)
  have hV0 : (0 : State) ∈ V := by
    refine ⟨h0,?_⟩
    change C.S.fullBoundedValue 0 ∈ ball 0 ρ
    rw [map_zero]
    exact mem_ball_self hρ
  have hVS : V ⊆ C.S.region := by
    intro b hb
    rw [C.S.region_eq_fullBoundedValue_preimage]
    exact ball_subset_ball (min_le_left _ _) hb.2
  have hOrdinary : ∀ b ∈ C.S.core ∩ V,
      (C.sectionMap b : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • C.S.frame b z (stripResidual A (C.S.map b) z) := by
    intro b hb
    exact certifiedSection_residual_on_valueBall u T h₀ h₁ hZero C
      (min_le_left _ _) (min_le_right _ _) b ⟨hb.1,hb.2.2⟩
  exact (fderiv_eq_of_identity_readout A C.S C.sectionMap (fun b ↦ Ψ (b,c))
    hV hV0 hVS (C.section_smooth.continuousOn.mono hVS)
    (hΨ.mono inter_subset_left) hOrdinary
    (fun b hb ↦ hIdentity b ⟨hb.1,hb.2.1⟩)).trans C.section_hasFDerivAt_zero.fderiv

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The certified ordinary regularity supplies surjectivity of the actual
identity state slice, with no regularity assumption on the target. -/
theorem identitySlice_surjective_of_certifiedLinearization
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hOnto : Surjective C.linearization)
    {Λ : Type} (Ψ : State × Λ → Range) (c : Λ)
    {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hΨ : ContinuousOn (fun b ↦ Ψ (b,c)) U)
    (hIdentity : ∀ b ∈ C.S.core ∩ U, (Ψ (b,c) : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • C.S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (C.S.map b) z)) :
    Surjective (fderiv ℝ (fun b ↦ Ψ (b,c)) 0) := by
  rw [identitySlice_fderiv_eq_certifiedLinearization u T h₀ h₁ hZero C Ψ c hU h0 hΨ hIdentity]
  exact hOnto

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Restricting the local radius for the continuation coefficient
construction keeps the original completed state space. Its explicit map
and frame equalities recover the same certified derivative at zero. -/
theorem identitySlice_fderiv_eq_certifiedLinearization_on_shrink
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (ρ : ℝ) (hρ : 0 < ρ) (hρS : ρ ≤ C.S.radius)
    {Λ : Type} (Ψ : State × Λ → Range) (c : Λ)
    (hΨ : ContinuousOn (fun b ↦ Ψ (b,c)) (C.S.shrink ρ hρ hρS).region)
    (hIdentity : ∀ b ∈ (C.S.shrink ρ hρ hρS).core,
      (Ψ (b,c) : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • (C.S.shrink ρ hρ hρS).frame b z
          (continuationNativeResidual (ContinuationData.ofStripData A)
            ((C.S.shrink ρ hρ hρS).map b) z)) :
    fderiv ℝ (fun b ↦ Ψ (b,c)) 0 = C.linearization := by
  apply identitySlice_fderiv_eq_certifiedLinearization u T h₀ h₁ hZero C Ψ c
    (C.S.shrink ρ hρ hρS).region_isOpen (C.S.shrink ρ hρ hρS).zero_mem_region hΨ
  intro b hb
  have hCore := (C.S.shrink_core_iff ρ hρ hρS hb.2).2 hb.1
  filter_upwards [hIdentity b hCore,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hId hz
  have hClosed : z ∈ closedStrip := ⟨hz.1.le,hz.2.le⟩
  have hMap : (C.S.shrink ρ hρ hρS).map b = C.S.map b :=
    C.S.shrink_map ρ hρ hρS hb.2
  have hResidual :
      (continuationNativeResidual (ContinuationData.ofStripData A)
        ((C.S.shrink ρ hρ hρS).map b) z : E) =
      continuationNativeResidual (ContinuationData.ofStripData A) (C.S.map b) z :=
    congrArg (fun v : C(ChordInterval × ChordInterval, M) ↦
      (continuationNativeResidual (ContinuationData.ofStripData A) v z : E)) hMap
  exact hId.trans (congrArg₂
    (fun (e : E ≃L[ℝ] E) (v : E) ↦ Real.exp (δ * |z.1|) • e v)
    (C.S.shrink_frame ρ hρ hρS hb.2 hClosed) hResidual)

/-- The universal transfer conclusion for one retained original section:
every joint identity slice with its actual local readout has the same
derivative and is onto.  All state coordinates are those of this C. -/
def CertifiedIdentitySliceRegular
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) : Prop :=
  ∀ (Λ : Type) (Ψ : State × Λ → Range) (c : Λ) (U : Set State),
    IsOpen U → (0 : State) ∈ U → ContinuousOn (fun b ↦ Ψ (b,c)) U →
    (∀ b ∈ C.S.core ∩ U, (Ψ (b,c) : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • C.S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (C.S.map b) z)) →
    fderiv ℝ (fun b ↦ Ψ (b,c)) 0 = C.linearization ∧
      Surjective (fderiv ℝ (fun b ↦ Ψ (b,c)) 0)

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Construct the identity-slice transfer from the original ordinary
operator and its known surjectivity. -/
theorem certifiedIdentitySliceRegular_of_surjective
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hOnto : Surjective C.linearization) :
    CertifiedIdentitySliceRegular u T h₀ h₁ C := by
  intro Λ Ψ c U hU h0 hΨ hIdentity
  have hDerivative :=
    identitySlice_fderiv_eq_certifiedLinearization u T h₀ h₁ hZero C Ψ c hU h0 hΨ hIdentity
  exact ⟨hDerivative,hDerivative.symm ▸ hOnto⟩

end CertifiedSection

end JainFirst.Unconditional.RelativeIdentityRegularity
