module

public import JainFirst.Pairwise.TrineHeightGluingCorrectedFamily
public import JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
import Mathlib.Data.Finset.Max

/-!
# Simultaneous weak gluing of all original broken pairs

The original intermediate chord and both original isolated orbits are
retained. Finiteness of their entire carrier gives one neck threshold,
one positive source radius, and common error and inverse bounds. The
corrections solve the same physical equation at the original weight.
Choosing these corrections does not assert continuity in neck length.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 256

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The complete original two-level carrier, including both exterior
chords. No energy cutoff or chosen finite subcarrier enters this type. -/
abbrev TrineHeightBrokenConfigurations (D : StripData trineProductForm) :=
  Σ input : HamiltonianChord D globalTrine globalEquators,
    Σ output : HamiltonianChord D globalTrine globalEquators,
      TrineBrokenIsolatedPair input output

/-- Entire original isolated fibres give finiteness of the entire
two-level carrier, rather than only a selected collection of ends. -/
theorem trineHeightBrokenConfigurations_finite
    {D : StripData trineProductForm}
    [Finite (HamiltonianChord D globalTrine globalEquators)]
    (hFinite : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Finite (IsolatedStrip input output)) :
    Finite (TrineHeightBrokenConfigurations D) := by
  let (input output : HamiltonianChord D globalTrine globalEquators) :
      Finite (TrineBrokenIsolatedPair input output) :=
    trineBrokenIsolatedPair_finite_of_isolated_finite hFinite input output
  dsimp only [TrineHeightBrokenConfigurations]
  infer_instance

/-- Change only the numerical upper bounds on an actual correction.
The equation, tube, inverse, state and original weight stay literal. -/
def TrineHeightGluingCorrectionData.withBounds
    {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
    {ψ : PartialDiffeomorph
      (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞}
    {B : Bool → Submodule ℝ TrineArcFibre}
    {I : TrineHeightGluingInverseFamily L R ψ B}
    {rate K ρ ℓ K' ρ' : ℝ}
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ)
    (hK : K ≤ K') (hρ : ρ' ≤ ρ) (hx : ‖C.correction‖ ≤ ρ') :
    TrineHeightGluingCorrectionData L R ψ B I rate K' ρ' ℓ where
  tube_data := C.tube_data
  right_inverse := C.right_inverse
  inverse_eq := C.inverse_eq
  inverse_norm := C.inverse_norm
  offset := C.offset
  offset_eq := C.offset_eq
  offset_norm := C.offset_norm.trans
    (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  correction := C.correction
  correction_mem := mem_closedBall_zero_iff.mpr hx
  correction_region := C.correction_region
  correction_range := C.correction_range
  equation_zero := C.equation_zero
  norm_by_offset := C.norm_by_offset
  correction_norm := C.correction_norm.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (mul_nonneg (by norm_num) I.inverse_bound_pos.le))
      (Real.exp_pos _).le)
  unique_in_range := fun y hy ↦ C.unique_in_range y
    (closedBall_subset_closedBall hρ hy)
  weak_equation := C.weak_equation

/-- Actual original pair data and its already constructed weak
corrections. The branch data and numerical bounds precede the neck;
individual correction packets are chosen at each later neck. -/
structure TrineHeightGluingBranchData {D : StripData trineProductForm}
    (δ rate : ℝ) (b : TrineHeightBrokenConfigurations D) where
  left : TrineHeightIsolatedGluingData b.2.2.2.1 δ
  right : TrineHeightIsolatedGluingData b.2.2.2.2 δ
  splice : TrineHeightIsolatedPairSplice left right
  inverse : TrineHeightGluingInverseFamily left right splice.chart splice.planes
  left_radius_eq : left.directional_radius = δ
  right_radius_eq : right.directional_radius = δ
  error_constant : ℝ
  error_pos : 0 < error_constant
  source_radius : ℝ
  source_pos : 0 < source_radius
  eventual_corrections : ∀ᶠ ℓ : ℝ in atTop,
    Nonempty (TrineHeightGluingCorrectionData left right splice.chart splice.planes
      inverse rate error_constant source_radius ℓ)

/-- One simultaneous construction on the complete original carrier.
Its source radius, error bound, inverse bound and neck threshold are
independent of the original broken configuration. -/
structure TrineHeightGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) where
  branches : ∀ b : TrineHeightBrokenConfigurations D, TrineHeightGluingBranchData δ rate b
  source_radius : ℝ
  source_pos : 0 < source_radius
  error_constant : ℝ
  error_pos : 0 < error_constant
  inverse_bound : ℝ
  inverse_pos : 0 < inverse_bound
  neck : ℝ
  neck_pos : 0 < neck
  source_radius_le : ∀ b, source_radius ≤ (branches b).source_radius
  error_constant_ge : ∀ b, (branches b).error_constant ≤ error_constant
  inverse_bound_ge : ∀ b, (branches b).inverse.inverse_bound ≤ inverse_bound
  corrections : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    TrineHeightGluingCorrectionData (branches b).left (branches b).right
      (branches b).splice.chart (branches b).splice.planes (branches b).inverse
      rate error_constant source_radius ℓ

/-- Finiteness turns the separately constructed original branches into
one uniform long-neck family. The construction also covers the empty
carrier and retains all original equations and boundary conditions. -/
theorem exists_trineHeightGluingFiniteFamilyData
    {D : StripData trineProductForm} {δ rate : ℝ} (hrate : 0 < rate)
    [Finite (TrineHeightBrokenConfigurations D)]
    (branches : ∀ b : TrineHeightBrokenConfigurations D, TrineHeightGluingBranchData δ rate b) :
    Nonempty (TrineHeightGluingFiniteFamilyData D δ rate) := by
  classical
  let := Fintype.ofFinite (TrineHeightBrokenConfigurations D)
  let radii := insert (1 : ℝ) (Finset.univ.image fun b ↦ (branches b).source_radius)
  let errors := insert (1 : ℝ) (Finset.univ.image fun b ↦ (branches b).error_constant)
  let bounds := insert (1 : ℝ) (Finset.univ.image fun b ↦ (branches b).inverse.inverse_bound)
  have hradii : radii.Nonempty := Finset.insert_nonempty _ _
  have herrors : errors.Nonempty := Finset.insert_nonempty _ _
  have hbounds : bounds.Nonempty := Finset.insert_nonempty _ _
  let ρ := radii.min' hradii
  let K := errors.max' herrors
  let M := bounds.max' hbounds
  have hρ : 0 < ρ := by
    apply (Finset.lt_min'_iff _ _).2
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact (branches b).source_pos
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one
    (Finset.le_max' errors 1 (Finset.mem_insert_self _ _))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one
    (Finset.le_max' bounds 1 (Finset.mem_insert_self _ _))
  have hρb (b) : ρ ≤ (branches b).source_radius :=
    Finset.min'_le radii _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hKb (b) : (branches b).error_constant ≤ K :=
    Finset.le_max' errors _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hMb (b) : (branches b).inverse.inverse_bound ≤ M :=
    Finset.le_max' bounds _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hExp : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(rate*ℓ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hEach (b) : ∀ᶠ ℓ : ℝ in atTop,
      Nonempty (TrineHeightGluingCorrectionData (branches b).left (branches b).right
        (branches b).splice.chart (branches b).splice.planes (branches b).inverse rate K ρ ℓ) := by
    have hSmall : ∀ᶠ ℓ : ℝ in atTop,
        (2*(branches b).inverse.inverse_bound*(branches b).error_constant)*
          Real.exp (-(rate*ℓ)) < ρ := by
      have h := hExp.const_mul
        (2*(branches b).inverse.inverse_bound*(branches b).error_constant)
      have hLimit : Tendsto (fun ℓ : ℝ ↦
          (2*(branches b).inverse.inverse_bound*(branches b).error_constant)*
            Real.exp (-(rate*ℓ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h
      exact hLimit.eventually (gt_mem_nhds hρ)
    filter_upwards [(branches b).eventual_corrections,hSmall] with ℓ hC hSmallℓ
    obtain ⟨C⟩ := hC
    exact ⟨C.withBounds (hKb b) (hρb b) (C.correction_norm.trans hSmallℓ.le)⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  refine ⟨{
    branches := branches
    source_radius := ρ
    source_pos := hρ
    error_constant := K
    error_pos := hK
    inverse_bound := M
    inverse_pos := hM
    neck := max 1 T
    neck_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    source_radius_le := hρb
    error_constant_ge := hKb
    inverse_bound_ge := hMb
    corrections := fun b ℓ hℓ ↦ Classical.choice (hT ℓ ((le_max_right _ _).trans hℓ) b) }⟩

/-- Every chosen correction has the same exponential majorant, for
every exterior chord and every original broken pair at once. -/
theorem TrineHeightGluingFiniteFamilyData.correction_norm
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    ‖(A.corrections b ℓ hℓ).correction‖ ≤
      (2*A.inverse_bound*A.error_constant)*Real.exp (-(rate*ℓ)) := by
  apply (A.corrections b ℓ hℓ).correction_norm.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (A.inverse_bound_ge b) (by norm_num)) A.error_pos.le)
    (Real.exp_pos _).le

end JainFirst.Pairwise.TrineAmbient
