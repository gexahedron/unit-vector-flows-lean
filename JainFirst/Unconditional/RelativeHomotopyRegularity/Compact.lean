module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Index
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSeparable
import JainFirst.Analysis.SeparableHilbertParameters
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.ContinuationCore

/-!
# Selection on the original compact fixed-boundary relative family

The family is literally selectedCompactRelativeData Qfirst Qsecond
bfirst bsecond. Both selected comparison members, the original sphere
product, both fixed embedded boundary branes, the full original chords,
and the retained weight occur in every native carrier below. The
relative perturbation parameter is the original single HilbertParameters,
not the pair used by the moving comparison family.

Every completed section is the original spatialRelativeSection of its
physical tube. Joint smoothness and the zero equation are derived from
compact_section_realizes. The countable native cover, actual Fredholm
derivatives, total surjectivity and identity state regularity remain
explicit compact-family predecessors. No moving-only predecessor is
silently instantiated to this different family.

Sard--Smale is applied only to represented genuine native solutions, and
the represented core retains smooth weighted jets rather than compact
support. Second countability follows from the established topology of
the exact finite-fibre weighted state and the original Hilbert parameter.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {Edge : Type} [Fintype Edge]

local notation "Target" => (Dart Edge → UnitSphere)
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => (Dart Edge → EuclideanSpace ℝ (Fin 2))
local notation "LpTarget" => StripLp (E := Fibre) 4
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × Λ
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private local instance compactTargetManifold :
    IsManifold Model ∞ Target :=
  TauCeti.instIsManifoldPi
    (I := fun _ : Dart Edge ↦ 𝓡 2) (M := fun _ : Dart Edge ↦ UnitSphere)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qfirst : CompactContinuationFamily (E := Edge) A B)
  (Qsecond : CompactContinuationFamily (E := Edge) B A)
  (bfirst bsecond : Λ)
  (j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere))
  (j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere))
  (δ : ℝ)
  (input output : HamiltonianChord A (range j₀) (range j₁))

private local instance compactStateNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

private local instance compactStateParameterNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ ((StripW1p δ planes 4) × Parameter) :=
  Prod.normedSpace

private local instance compactStateComplete
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    CompleteSpace (StripW1p δ planes 4) :=
  Submodule.topologicalClosure.completeSpace _

private local instance compactStateSecondCountable
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SecondCountableTopology (StripW1p δ planes 4) := by
  let : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact JainFirst.Pairwise.cobordismFixedBoundary_finiteJointStripW1p_secondCountable
    δ planes 4

private local instance compactHilbertSecondCountable :
    SecondCountableTopology HilbertParameters :=
  JainFirst.Analysis.secondCountableTopology_hilbertParameters

/-- An original fixed-boundary physical chart with the same full chords,
trace planes and native coefficients throughout its finite neck neighborhood. -/
structure OriginalCompactChart (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] where
  centreParameter : Parameter
  planes : Bool → ℝ → Submodule ℝ Fibre
  tube : SpatialStripTube Model (M := Target) δ planes
  centre : (ContinuationStrip
      (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond centreParameter.1 centreParameter.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))
  centre_map : tube.map 0 = centre.map
  full_ends : ∀ x t,
    tube.map x (chordStart, t) = output.val t ∧
      tube.map x (chordFinish, t) = input.val t
  full_sides : ∀ x ∈ tube.region, ∀ z,
    tube.map x (stripParameter z, chordStart) ∈ range j₀ ∧
      tube.map x (stripParameter z, chordFinish) ∈ range j₁
  lower_tangent : ∀ x ∈ tube.core, ∀ z v,
    tube.frame x (z, 0) v ∈ planes false z ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
        (stripMap (tube.map x) (z, 0)) v
  upper_tangent : ∀ x ∈ tube.core, ∀ z v,
    tube.frame x (z, 1) v ∈ planes true z ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
        (stripMap (tube.map x) (z, 1)) v
  background : Point →ᵇ Z
  coefficientDomain : Set Z
  coefficientDomain_open : IsOpen coefficientDomain
  principal : Parameter × (Z × Fibre) → Fibre →L[ℝ] Fibre
  zeroth : Parameter × (Z × Fibre) → Fibre
  principal_smooth : ContDiffOn ℝ ∞ principal
    (univ ×ˢ (coefficientDomain ×ˢ ball (0 : Fibre) tube.radius))
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth
    (univ ×ˢ (coefficientDomain ×ˢ ball (0 : Fibre) tube.radius))
  background_mem : background ∈ boundedCompositionDomain coefficientDomain
  principal_native : ∀ q ∈ compactNeckNeighborhood centreParameter.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
      principal (q, background z, x) =
        tube.continuationPrincipalInFrame
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond q.1 q.2) z x
  zeroth_native : ∀ q ∈ compactNeckNeighborhood centreParameter.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
      zeroth (q, background z, x) =
        tube.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond q.1 q.2) z x

local notation "Chart" =>
  OriginalCompactChart Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output

namespace OriginalCompactChart

variable {Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (C : Chart Z)

/-- The literal original completed section, with the original finite-neck cut. -/
def sectionMap : StripW1p δ C.planes 4 × Parameter → LpTarget :=
  C.tube.spatialRelativeSection C.background C.coefficientDomain
    C.coefficientDomain_open C.centreParameter C.principal C.zeroth
    C.principal_smooth C.zeroth_smooth (|C.centreParameter.1| + 2)

/-- The literal physical map in the original fixed-boundary tube. -/
def physicalMap (x : StripW1p δ C.planes 4) :=
  C.tube.map x

/-- Smoothness is obtained from the existing physical realization, rather
than required as a second independent property of an abstract equation. -/
theorem section_contDiffAt {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.region)
    (q : Parameter) : ContDiffAt ℝ ∞ C.sectionMap (x, q) := by
  have h := (compact_section_realizes Qfirst Qsecond
    bfirst bsecond C.tube C.centreParameter C.centre C.centre_map C.background
    C.coefficientDomain C.coefficientDomain_open C.principal C.zeroth
    C.principal_smooth C.zeroth_smooth C.background_mem
    C.principal_native C.zeroth_native).1
  exact h.contDiffAt
    ((C.tube.region_isOpen.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)

/-- The section reads the original full compact-family residual at every
represented smooth-core state in its original finite-neck neighborhood. -/
theorem physical_residual {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.core)
    {q : Parameter} (hq : q ∈ compactNeckNeighborhood C.centreParameter.1) :
    C.sectionMap (x, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      C.tube.frame x z
        (continuationNativeResidual
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond q.1 q.2)
          (C.physicalMap x) z) := by
  obtain ⟨_, _, hCore, _, _⟩ :=
    compact_section_realizes Qfirst Qsecond
      bfirst bsecond C.tube C.centreParameter C.centre C.centre_map C.background
      C.coefficientDomain C.coefficientDomain_open C.principal C.zeroth
      C.principal_smooth C.zeroth_smooth C.background_mem
      C.principal_native C.zeroth_native
  exact (hCore x hx q hq).2

/-- Representation of an original native strip proves the original
completed zero equation; that equation is not a cover hypothesis. -/
theorem zero_of_native {τ : ℝ} {c : Λ}
    {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.core)
    (hq : (τ, c) ∈ compactNeckNeighborhood C.centreParameter.1)
    (u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))) (hMap : C.physicalMap x = u.map) :
    C.sectionMap (x, (τ, c)) = 0 := by
  apply Lp.ext
  filter_upwards [C.physical_residual hx hq, Lp.coeFn_zero Fibre 4 ν,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hFormula hZero hz
  rw [hFormula, hZero, hMap, u.equation z hz, _root_.map_zero, smul_zero]

/-- The designated coordinates are precisely original smooth-core maps
which represent native strips at their literal neck and relative parameter.
No openness or completion-to-native recovery assertion is needed. -/
def nativeDomain : Set ((StripW1p δ C.planes 4 × ℝ) × Λ) :=
  {z | z.1.1 ∈ C.tube.core ∧
    (z.1.2, z.2) ∈ compactNeckNeighborhood C.centreParameter.1 ∧
    ∃ u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond z.1.2 z.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)), C.physicalMap z.1.1 = u.map}

end OriginalCompactChart

section NativeFamily

variable {J : Type} (Z : J → Type)
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
  [∀ j, ProperSpace (Z j)]
  (charts : ∀ j, Chart (Z j))

/-- The original native regularity convention: retain the exact original
physical chart and smooth-core coordinate witnessing onto-ness of its
literal state-plus-neck derivative. -/
def OriginalCompactNativeRegularAt (τ : ℝ) (c : Λ)
    (u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))) : Prop :=
  ∃ (j : J) (x : StripW1p δ (charts j).planes 4),
    x ∈ (charts j).tube.core ∧
    (τ, c) ∈ compactNeckNeighborhood (charts j).centreParameter.1 ∧
    (charts j).physicalMap x = u.map ∧
    (charts j).sectionMap (x, (τ, c)) = 0 ∧
    Surjective (fderiv ℝ (fun q : StripW1p δ (charts j).planes 4 × ℝ ↦
      (charts j).sectionMap (q.1, (q.2, c))) (x, τ))

/-- The separate identity predecessor concerns only the original state
operator. Its charts need not belong to the positive-neck countable cover. -/
def OriginalCompactIdentityStateRegular (c : Λ)
    (u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond 0 c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))) : Prop :=
  ∃ (j : J) (x : StripW1p δ (charts j).planes 4),
    x ∈ (charts j).tube.core ∧
    (0, c) ∈ compactNeckNeighborhood (charts j).centreParameter.1 ∧
    (charts j).physicalMap x = u.map ∧
    Surjective (fderiv ℝ
      (fun y : StripW1p δ (charts j).planes 4 ↦ (charts j).sectionMap (y, (0, c))) x)

variable {Z charts}

/-- The identity state predecessor gives actual geometric regularity at
zero neck without using any relative perturbation direction. -/
theorem originalCompact_identity_regular {c : Λ} (u : (ContinuationStrip
    (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)))
    (hIdentity : OriginalCompactIdentityStateRegular
      Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts c u) :
    OriginalCompactNativeRegularAt
      Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts 0 c u := by
  obtain ⟨j, x, hx, hp, hm, hState⟩ := hIdentity
  have hd := ((charts j).section_contDiffAt
    ((charts j).tube.core_subset_region hx) (0, c)).differentiableAt (by simp)
  have hJoint := differentiableAt_fixedRelativeParameter hd
  refine ⟨j, x, hx, hp, hm, (charts j).zero_of_native hx hp u hm, ?_⟩
  exact identity_state_surjective_joint
    (reassociateSection (charts j).sectionMap) x c hJoint hState

end NativeFamily

section PositiveCountableSelection

variable {J I : Type} [Countable I]
  (Z : J → Type)
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
  [∀ j, ProperSpace (Z j)]
  (charts : ∀ j, Chart (Z j)) (selectedChart : I → J)
  (hFredholm : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap x = u.map →
    (fderiv ℝ (fun q : StripW1p δ (charts (selectedChart i)).planes 4 × ℝ ↦
      (charts (selectedChart i)).sectionMap (q.1, (q.2, c))) (x, τ)).IsFredholm)
  (hTotalOnto : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap x = u.map →
    Surjective (fderiv ℝ (charts (selectedChart i)).sectionMap (x, (τ, c))))
  (hCover : ∀ τ, 0 < τ → ∀ c (u : (ContinuationStrip
      (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))),
    ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
      x ∈ (charts (selectedChart i)).tube.core ∧
      (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
      (charts (selectedChart i)).physicalMap x = u.map)

include hFredholm hTotalOnto hCover in
/-- Residual regularity for every actual positive-neck strip of the same
selected compact family, with its exact full chord paths and original weight. -/
theorem originalCompact_residual_positive_regular :
    ∀ᶠ c in residual Λ, ∀ τ, 0 < τ →
      ∀ u : (ContinuationStrip
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
          (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)), OriginalCompactNativeRegularAt
        Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts τ c u := by
  let F := fun i : I ↦ reassociateSection (charts (selectedChart i)).sectionMap
  let U := fun i : I ↦ (charts (selectedChart i)).nativeDomain
  have hSmooth : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
      ContDiffAt ℝ ∞ (F i) z := by
    intro i z hz _ _
    exact reassociateSection_contDiffAt
      ((charts (selectedChart i)).section_contDiffAt
        ((charts (selectedChart i)).tube.core_subset_region hz.1) (z.1.2, z.2))
  have hFred : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
      ((fderiv ℝ (F i) z).comp
        (ContinuousLinearMap.inl ℝ
          (StripW1p δ (charts (selectedChart i)).planes 4 × ℝ) Λ)).IsFredholm := by
    intro i z hz ht hz0
    obtain ⟨u, hm⟩ := hz.2.2
    have hd := (hSmooth i z hz ht hz0).differentiableAt (by simp)
    rw [← JainFirst.fderiv_fixedParameter hd]
    exact hFredholm i z.1.2 z.2 z.1.1 hz.1 hz.2.1 ht u hm
  have hOnto : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
      Surjective (fderiv ℝ (F i) z) := by
    intro i z hz ht _
    obtain ⟨u, hm⟩ := hz.2.2
    exact reassociateSection_surjective_fderiv
      (((charts (selectedChart i)).section_contDiffAt
        ((charts (selectedChart i)).tube.core_subset_region hz.1)
        (z.1.2, z.2)).differentiableAt (by simp))
      (hTotalOnto i z.1.2 z.2 z.1.1 hz.1 hz.2.1 ht u hm)
  filter_upwards
    [residual_positiveRegularParameters F U hSmooth hFred hOnto] with c hc
  intro τ hτ u
  obtain ⟨i, x, hx, hp, hm⟩ := hCover τ hτ c u
  have hzero := (charts (selectedChart i)).zero_of_native hx hp u hm
  refine ⟨selectedChart i, x, hx, hp, hm, hzero, ?_⟩
  exact hc i (x, τ) ⟨hx, hp, u, hm⟩ hzero hτ

variable
  (hIdentity : ∀ c (u : (ContinuationStrip
      (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))), OriginalCompactIdentityStateRegular
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts c u)

include hFredholm hTotalOnto hCover hIdentity in
/-- One residual set handles the actual identity face and every positive
finite neck. The original chosen comparisons and all tracks remain fixed. -/
theorem originalCompact_residual_regular :
    ∀ᶠ c in residual Λ, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
          (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)), OriginalCompactNativeRegularAt
        Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts τ c u := by
  filter_upwards [originalCompact_residual_positive_regular
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts selectedChart
    hFredholm hTotalOnto hCover] with c hc
  intro τ hτ u
  rcases eq_or_lt_of_le hτ with ht | ht
  · subst τ
    exact originalCompact_identity_regular
      Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output u (hIdentity c u)
  · exact hc τ ht u

include hFredholm hTotalOnto hCover hIdentity in
/-- Choose the single relative parameter inside a ball fixed before
selection. Its literal native operators are regular at every required
nonnegative neck for these original full endpoints. -/
theorem originalCompact_exists_regularParameter_mem_ball
    (c₀ : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
          (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)), OriginalCompactNativeRegularAt
        Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts τ c u := by
  have hResidual := originalCompact_residual_regular
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts selectedChart
    hFredholm hTotalOnto hCover hIdentity
  obtain ⟨c, hc, hball⟩ :=
    (dense_of_mem_residual hResidual).exists_mem_open Metric.isOpen_ball
      ⟨c₀, Metric.mem_ball_self hr⟩
  exact ⟨c, hball, hc⟩

end PositiveCountableSelection

end JainFirst.Unconditional.RelativeHomotopyRegularity

