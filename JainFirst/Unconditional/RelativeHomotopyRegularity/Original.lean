module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Index
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSeparable
import JainFirst.Analysis.SeparableHilbertParameters
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.ContinuationCore

/-!
# Selection on the original retained moving relative family

Every chart below is a tube of the original full-product datum
translatedData Kfirst.family Ksecond.family bfirst bsecond, at the same
retained weight. Its section is defined by the original completed
spatialRelativeSection, and its physical map is the original
relativeMovingTube. The selected cylindrical member, the two selected
comparison members, the actual moving lower track, the fixed upper
brane and both complete original chords occur in the types.

The positive-neck countable cover is a supplied geometric predecessor.
Sard--Smale is applied only to coordinates representing genuine native
solutions. It therefore assumes neither recovery of arbitrary completed
zeros nor surjectivity away from native solutions. The section's
smoothness and its zero equation are derived from the existing physical
coefficient realization. Only the original Fredholm and universal-onto
inputs remain. Identity charts need not form a countable subfamily.
Second countability follows from the actual weighted-jet topology and the
original Hilbert parameter; it is not an additional chart assumption.

Regularity retains an exact original chart and its smooth-core state,
following NativeSelectedContinuationRegularity.NativeRegularAt. No
derivative is transported through a merely topological zero chart, and
no second chart, datum, weight or parameter selection is hidden.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V Edge : Type} [Fintype V] [Fintype Edge] [DecidableEq Edge]
  {G : Graph V Edge} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : Edge}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {hRef : (sphereProductForm (Dart Edge)).Compatible Jref}
  {upper : Finset Edge × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart Edge)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart Edge → Vec3} {Uend : Set (Dart Edge → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uend}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uend Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset Edge} {p b : HilbertParameters}

local notation "RD" => JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => JainFirst.Pairwise.NativeCylindricalAdmissible.Model RD
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "LpTarget" => StripLp (E := Fibre) 4
local notation "Λ" => HilbertParameters
local notation "RelativeParameter" => Λ × Λ
local notation "Parameter" => ℝ × RelativeParameter
local notation "Point" => ℝ × ℝ
local notation "Window" => JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR Window s a
    (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR Window s a
    (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)
  (δ : ℝ)
  (input output : HamiltonianChord (retainedData hQ W p s b)
    (movingLowerTrack G edge hRef upper hUpper Window a forward chordStart)
    (upperBrane edge hR s).support)

private local instance originalStateNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

private local instance originalStateParameterNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ ((StripW1p δ planes 4) × Parameter) :=
  Prod.normedSpace

private local instance originalStateComplete
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    CompleteSpace (StripW1p δ planes 4) :=
  Submodule.topologicalClosure.completeSpace _

private local instance originalStateSecondCountable
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SecondCountableTopology (StripW1p δ planes 4) := by
  let : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact JainFirst.Pairwise.cobordismFixedBoundary_finiteJointStripW1p_secondCountable
    δ planes 4

private local instance originalHilbertSecondCountable :
    SecondCountableTopology HilbertParameters :=
  JainFirst.Analysis.secondCountableTopology_hilbertParameters

/-- An original physical chart supplied by the section construction. The
feature space may vary across charts; no completed equation or operator
is supplied independently of the original tube and its coefficients. -/
structure OriginalMovingChart (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] where
  centreParameter : Parameter
  planes : Bool → ℝ → Submodule ℝ Fibre
  tube : SpatialStripTube Model (M := Target) δ planes
  centre : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond centreParameter.1 centreParameter.2)
      (lowerTrack G edge hRef upper hUpper Window a forward centreParameter.1)
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))
  centre_map : tube.map 0 = centre.map
  full_ends : ∀ x t,
    tube.map x (chordStart, t) = output.val t ∧
      tube.map x (chordFinish, t) = input.val t
  full_sides : ∀ x ∈ tube.region,
    ∀ q ∈ movingNeckNeighborhood centreParameter.1, ∀ z,
      (relativeMovingTube Window forward tube centreParameter.1 q.1).map x
          (stripParameter z, chordStart) ∈
        lowerTrack G edge hRef upper hUpper Window a forward q.1 (stripParameter z) ∧
      (relativeMovingTube Window forward tube centreParameter.1 q.1).map x
          (stripParameter z, chordFinish) ∈ (upperBrane edge hR s).support
  lower_tangent : ∀ x ∈ tube.core,
    ∀ q ∈ movingNeckNeighborhood centreParameter.1, ∀ z v,
      (relativeMovingTube Window forward tube centreParameter.1 q.1).frame x (z, 0) v ∈
          planes false z ↔
        (lowerSlice G φ edge hRef upper hUpper Window a forward q.1 (stripParameter z)).
          TangentAt (stripMap
            ((relativeMovingTube Window forward tube centreParameter.1 q.1).map x) (z, 0)) v
  upper_tangent : ∀ x ∈ tube.core,
    ∀ q ∈ movingNeckNeighborhood centreParameter.1, ∀ z v,
      (relativeMovingTube Window forward tube centreParameter.1 q.1).frame x (z, 1) v ∈
          planes true z ↔
        (upperBrane edge hR s).TangentAt (stripMap
          ((relativeMovingTube Window forward tube centreParameter.1 q.1).map x) (z, 1)) v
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
  principal_native : ∀ q ∈ movingNeckNeighborhood centreParameter.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
      principal (q, background z, x) =
        (relativeMovingTube Window forward tube centreParameter.1 q.1).
          continuationPrincipalInFrame
            (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2) z x
  zeroth_native : ∀ q ∈ movingNeckNeighborhood centreParameter.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
      zeroth (q, background z, x) =
        (relativeMovingTube Window forward tube centreParameter.1 q.1).
          continuationZerothResidualInFrame
            (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2) z x

local notation "Chart" =>
  OriginalMovingChart hQ W Kfirst Ksecond bfirst bsecond δ input output

namespace OriginalMovingChart

variable {hQ W Kfirst Ksecond bfirst bsecond δ input output}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (C : Chart Z)

/-- The literal original completed section, with the original finite-neck cut. -/
def sectionMap : StripW1p δ C.planes 4 × Parameter → LpTarget :=
  C.tube.spatialRelativeSection C.background C.coefficientDomain
    C.coefficientDomain_open C.centreParameter C.principal C.zeroth
    C.principal_smooth C.zeroth_smooth (|C.centreParameter.1| + 3)

/-- The literal physical map in the original parameter-relative tube. -/
def physicalMap (τ : ℝ) (x : StripW1p δ C.planes 4) :=
  (relativeMovingTube Window forward C.tube C.centreParameter.1 τ).map x

/-- Smoothness is obtained from the existing physical realization, rather
than required as a second independent property of an abstract equation. -/
theorem section_contDiffAt {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.region)
    (q : Parameter) : ContDiffAt ℝ ∞ C.sectionMap (x, q) := by
  change ContDiffAt ℝ ∞
    (C.tube.spatialRelativeSection C.background C.coefficientDomain
      C.coefficientDomain_open C.centreParameter C.principal C.zeroth
      C.principal_smooth C.zeroth_smooth (|C.centreParameter.1| + 3)) (x, q)
  apply ContDiffOn.contDiffAt
    (s := C.tube.region ×ˢ (univ : Set Parameter))
  · exact C.tube.spatialRelativeSection_contDiffOn C.background
      C.coefficientDomain C.coefficientDomain_open C.centreParameter
      C.principal C.zeroth C.principal_smooth C.zeroth_smooth
      (|C.centreParameter.1| + 3) C.background_mem
  · exact (C.tube.region_isOpen.prod isOpen_univ).mem_nhds
      ⟨hx, mem_univ q⟩

/-- The section reads the original full moving-family residual at every
represented smooth-core state in its original finite-neck neighborhood. -/
theorem physical_residual {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.core)
    {q : Parameter} (hq : q ∈ movingNeckNeighborhood C.centreParameter.1) :
    C.sectionMap (x, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (relativeMovingTube Window forward C.tube C.centreParameter.1 q.1).frame x z
        (continuationNativeResidual
          (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2)
          (C.physicalMap q.1 x) z) := by
  obtain ⟨ξ, hξ, hjet⟩ := C.tube.core_realized hx
  have hx' := C.tube.core_subset_region hx
  have hξball (z : Point) (hz : z ∈ Floer.openStrip) :
      ξ z ∈ ball 0 C.tube.radius :=
    C.tube.value_smooth ξ x hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
      C.tube.value_ball hx' ⟨z, Ioo_subset_Icc_self hz⟩
  have hp₀ : C.centreParameter ∈ movingNeckNeighborhood C.centreParameter.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds C.centreParameter)
  have hzero : ∀ z ∈ Floer.closedStrip,
      C.zeroth (C.centreParameter, C.background z, 0) = 0 := by
    have hOpen : EqOn
        (fun z ↦ C.zeroth (C.centreParameter, C.background z, 0))
        (fun _ ↦ 0) Floer.openStrip := by
      intro z hz
      have hres : continuationNativeResidual
          (translatedData Kfirst.family Ksecond.family bfirst bsecond
            C.centreParameter.1 C.centreParameter.2)
          ((relativeMovingTube Window forward C.tube
            C.centreParameter.1 C.centreParameter.1).map 0) z = 0 := by
        rw [relativeMovingTube_map_reference, C.centre_map]
        exact C.centre.equation z hz
      rw [C.zeroth_native C.centreParameter hp₀ z hz 0
          (mem_ball_self C.tube.radius_pos),
        (relativeMovingTube Window forward C.tube
          C.centreParameter.1 C.centreParameter.1).
          continuationZerothResidualInFrame_eq_framed_origin _ hz,
        hres, _root_.map_zero]
    have hc : ContinuousOn
        (fun z ↦ C.zeroth (C.centreParameter, C.background z, 0))
        Floer.closedStrip :=
      C.zeroth_smooth.continuousOn.comp
        (continuousOn_const.prodMk
          (C.background.continuous.continuousOn.prodMk continuousOn_const))
        (fun z _ ↦ ⟨mem_univ _,
          C.background_mem (subset_closure (mem_range_self z)),
          mem_ball_self C.tube.radius_pos⟩)
    have hclosed : Floer.closedStrip ⊆ closure Floer.openStrip := by
      have hstrip : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
        ext z
        simp only [Floer.openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
      rw [hstrip, closure_prod_eq, closure_univ,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact fun _ hz ↦ ⟨mem_univ _, hz⟩
    exact hOpen.of_subset_closure hc continuousOn_const
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hclosed
  have hAE := C.tube.spatialRelativeSection_smoothCore C.background
    C.coefficientDomain C.coefficientDomain_open C.centreParameter
    C.principal C.zeroth C.principal_smooth C.zeroth_smooth
    (|C.centreParameter.1| + 3) C.background_mem hzero ξ x hx' q hξ hjet
    (fun z hz hfar ↦ moving_coefficient_freeze Window forward
      Kfirst.family Ksecond.family bfirst bsecond C.tube C.centreParameter
      C.background C.zeroth C.zeroth_native q hq z hz hfar (ξ z) (hξball z hz))
  filter_upwards [hAE,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hFormula hz
  have hNative := (relativeMovingTube Window forward C.tube
      C.centreParameter.1 q.1).frame_continuationResidual_eq_coefficients
    (translatedData Kfirst.family Ksecond.family bfirst bsecond q.1 q.2)
    hx ξ hξ hjet hz
  rw [C.principal_native q hq z hz (ξ z) (hξball z hz),
    C.zeroth_native q hq z hz (ξ z) (hξball z hz)] at hFormula
  exact hFormula.trans (congrArg (Real.exp (δ * |z.1|) • ·) hNative.symm)

/-- Representation of an original native strip proves the original
completed zero equation; that equation is not a cover hypothesis. -/
theorem zero_of_native {τ : ℝ} {c : RelativeParameter}
    {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.core)
    (hq : (τ, c) ∈ movingNeckNeighborhood C.centreParameter.1)
    (u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
        (lowerTrack G edge hRef upper hUpper Window a forward τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output))) (hMap : C.physicalMap τ x = u.map) :
    C.sectionMap (x, (τ, c)) = 0 := by
  apply Lp.ext
  filter_upwards [C.physical_residual hx hq, Lp.coeFn_zero Fibre 4 ν,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hFormula hZero hz
  rw [hFormula, hZero, hMap, u.equation z hz, _root_.map_zero, smul_zero]

/-- The designated coordinates are precisely original smooth-core maps
which represent native strips at their literal neck and relative parameter.
No openness or completion-to-native recovery assertion is needed. -/
def nativeDomain : Set ((StripW1p δ C.planes 4 × ℝ) × RelativeParameter) :=
  {z | z.1.1 ∈ C.tube.core ∧
    (z.1.2, z.2) ∈ movingNeckNeighborhood C.centreParameter.1 ∧
    ∃ u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond z.1.2 z.2)
        (lowerTrack G edge hRef upper hUpper Window a forward z.1.2)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output)), C.physicalMap z.1.2 z.1.1 = u.map}

end OriginalMovingChart

section NativeFamily

variable {J : Type} (Z : J → Type)
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
  [∀ j, ProperSpace (Z j)]
  (charts : ∀ j, Chart (Z j))

/-- The original native regularity convention: retain the exact original
physical chart and smooth-core coordinate witnessing onto-ness of its
literal state-plus-neck derivative. -/
def OriginalMovingNativeRegularAt (τ : ℝ) (c : RelativeParameter)
    (u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
        (lowerTrack G edge hRef upper hUpper Window a forward τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output))) : Prop :=
  ∃ (j : J) (x : StripW1p δ (charts j).planes 4),
    x ∈ (charts j).tube.core ∧
    (τ, c) ∈ movingNeckNeighborhood (charts j).centreParameter.1 ∧
    (charts j).physicalMap τ x = u.map ∧
    (charts j).sectionMap (x, (τ, c)) = 0 ∧
    Surjective (fderiv ℝ (fun q : StripW1p δ (charts j).planes 4 × ℝ ↦
      (charts j).sectionMap (q.1, (q.2, c))) (x, τ))

/-- The separate identity predecessor concerns only the original state
operator. Its charts need not belong to the positive-neck countable cover. -/
def OriginalMovingIdentityStateRegular (c : RelativeParameter)
    (u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond 0 c)
        (lowerTrack G edge hRef upper hUpper Window a forward 0)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output))) : Prop :=
  ∃ (j : J) (x : StripW1p δ (charts j).planes 4),
    x ∈ (charts j).tube.core ∧
    (0, c) ∈ movingNeckNeighborhood (charts j).centreParameter.1 ∧
    (charts j).physicalMap 0 x = u.map ∧
    Surjective (fderiv ℝ
      (fun y : StripW1p δ (charts j).planes 4 ↦ (charts j).sectionMap (y, (0, c))) x)

variable {Z charts}

/-- The identity state predecessor gives actual geometric regularity at
zero neck without using any relative perturbation direction. -/
theorem originalMoving_identity_regular {c : RelativeParameter} (u : (ContinuationStrip
    (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond 0 c)
    (lowerTrack G edge hRef upper hUpper Window a forward 0)
    (fun _ ↦ BraneData.support (upperBrane edge hR s))
    (Subtype.val input) (Subtype.val output)))
    (hIdentity : OriginalMovingIdentityStateRegular
      hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts c u) :
    OriginalMovingNativeRegularAt
      hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts 0 c u := by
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
    (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
        (lowerTrack G edge hRef upper hUpper Window a forward τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap τ x = u.map →
    (fderiv ℝ (fun q : StripW1p δ (charts (selectedChart i)).planes 4 × ℝ ↦
      (charts (selectedChart i)).sectionMap (q.1, (q.2, c))) (x, τ)).IsFredholm)
  (hTotalOnto : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
        (lowerTrack G edge hRef upper hUpper Window a forward τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap τ x = u.map →
    Surjective (fderiv ℝ (charts (selectedChart i)).sectionMap (x, (τ, c))))
  (hCover : ∀ τ, 0 < τ → ∀ c (u : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
      (lowerTrack G edge hRef upper hUpper Window a forward τ)
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))),
    ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
      x ∈ (charts (selectedChart i)).tube.core ∧
      (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
      (charts (selectedChart i)).physicalMap τ x = u.map)

include hFredholm hTotalOnto hCover in
/-- Residual regularity for every actual positive-neck strip of the same
selected graph family, with its exact full chord paths and original weight. -/
theorem originalMoving_residual_positive_regular :
    ∀ᶠ c in residual RelativeParameter, ∀ τ, 0 < τ →
      ∀ u : (ContinuationStrip
          (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
          (lowerTrack G edge hRef upper hUpper Window a forward τ)
          (fun _ ↦ BraneData.support (upperBrane edge hR s))
          (Subtype.val input) (Subtype.val output)), OriginalMovingNativeRegularAt
        hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts τ c u := by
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
          (StripW1p δ (charts (selectedChart i)).planes 4 × ℝ) RelativeParameter)).IsFredholm := by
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
      (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond 0 c)
      (lowerTrack G edge hRef upper hUpper Window a forward 0)
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))), OriginalMovingIdentityStateRegular
    hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts c u)

include hFredholm hTotalOnto hCover hIdentity in
/-- One residual set handles the actual identity face and every positive
finite neck. The original chosen comparisons and all tracks remain fixed. -/
theorem originalMoving_residual_regular :
    ∀ᶠ c in residual RelativeParameter, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
          (lowerTrack G edge hRef upper hUpper Window a forward τ)
          (fun _ ↦ BraneData.support (upperBrane edge hR s))
          (Subtype.val input) (Subtype.val output)), OriginalMovingNativeRegularAt
        hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts τ c u := by
  filter_upwards [originalMoving_residual_positive_regular
    hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts selectedChart
    hFredholm hTotalOnto hCover] with c hc
  intro τ hτ u
  rcases eq_or_lt_of_le hτ with ht | ht
  · subst τ
    exact originalMoving_identity_regular
      hQ W Kfirst Ksecond bfirst bsecond δ input output u (hIdentity c u)
  · exact hc τ ht u

include hFredholm hTotalOnto hCover hIdentity in
/-- Choose the single relative parameter inside a ball fixed before
selection. Its literal native operators are regular at every required
nonnegative neck for these original full endpoints. -/
theorem originalMoving_exists_regularParameter_mem_ball
    (c₀ : RelativeParameter) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (translatedData (Family.family Kfirst) (Family.family Ksecond) bfirst bsecond τ c)
          (lowerTrack G edge hRef upper hUpper Window a forward τ)
          (fun _ ↦ BraneData.support (upperBrane edge hR s))
          (Subtype.val input) (Subtype.val output)), OriginalMovingNativeRegularAt
        hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts τ c u := by
  have hResidual := originalMoving_residual_regular
    hQ W Kfirst Ksecond bfirst bsecond δ input output Z charts selectedChart
    hFredholm hTotalOnto hCover hIdentity
  obtain ⟨c, hc, hball⟩ :=
    (dense_of_mem_residual hResidual).exists_mem_open Metric.isOpen_ball
      ⟨c₀, Metric.mem_ball_self hr⟩
  exact ⟨c, hball, hc⟩

end PositiveCountableSelection

end JainFirst.Unconditional.RelativeHomotopyRegularity

