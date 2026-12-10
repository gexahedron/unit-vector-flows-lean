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

The final consumers retain the original weight certificate and the same
selected cylindrical datum, sections and packet tuple.  Actual attachment of
the moving joint section's off-shell readout is supplied separately.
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
  simpa only [C.S.shrink_map ρ hρ hρS hb.2,
    C.S.shrink_frame ρ hρ hρS hb.2 hClosed] using hId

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

section CrossBlock

variable (D : Type) [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "form" => JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₀
    (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₁
    (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData
    (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))}
  {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- The original certified witness, weight certificate and onto derivative,
with the identity-slice transfer for precisely that same witness. -/
def LevelIdentitySliceRegular (δ : ℝ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) : Prop :=
  ∃ C : CobordismFixedBoundarySpatialSectionData A
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)),
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference C ∧
    Surjective C.linearization ∧
    (∃ ρ > (0 : ℝ), ρ ≤ C.S.radius ∧
      ρ ≤ (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube.radius ∧
      let chart := (C.S.spatialSectionChart C.background C.U C.U_open
        C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
          ).withRelativeSection input output (C.S.fullBoundedValue ⁻¹' ball 0 ρ) C.sectionMap
      chart.SectionRealized A input output
          (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) ∧
        0 ∈ chart.core ∧ chart.map 0 = u.map ∧ chart.sectionMap 0 = 0 ∧
        fderiv ℝ chart.sectionMap 0 = C.linearization) ∧
    CertifiedIdentitySliceRegular u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u) C

/-- All-strip cylindrical regularity applies to every actual identity
slice on the same supplied certified tube. -/
theorem levelIdentitySliceRegular_of_levelRegular
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) {δ : ℝ} (hδ : 0 < δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hReg : CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) :
    LevelIdentitySliceRegular D j₀ j₁ hRange₀ hRange₁ selection δ u := by
  obtain ⟨C,hCertificate,hOnto⟩ := hReg
  exact ⟨C,hCertificate,hOnto,
    realizedRestriction_of_certifiedSection u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      hRange₀ hRange₁ (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D)
      hδ hZero C,
    certifiedIdentitySliceRegular_of_surjective u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u) hZero C hOnto⟩

end CrossBlock

end JainFirst.Unconditional.RelativeIdentityRegularity
