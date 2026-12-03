module

public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily
public import JainFirst.Pairwise.TrineHeightGluingRegular
public import JainFirst.Pairwise.TrineHeightGluingConvergence

/-!
# Uniform corrected-state regularity on the whole finite carrier

A single enlargement of the neck threshold makes every chosen actual
correction regular. The completed physical derivative has an explicit
right inverse bounded by the same constant for all original broken
pairs. The physical maps converge after the two prescribed translations,
uniformly over this whole finite carrier and every closed-strip window.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Target" => StripLp (E := TrineArcFibre) 4

/-- Restrict an already constructed family to a later neck interval.
Every branch, tube, state and numerical bound is retained. -/
@[expose] def TrineHeightGluingFiniteFamilyData.raiseNeck
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightGluingFiniteFamilyData D δ rate) (T : ℝ) :
    TrineHeightGluingFiniteFamilyData D δ rate :=
  { A with
    neck := max A.neck T
    neck_pos := A.neck_pos.trans_le (le_max_left _ _)
    corrections := fun b ℓ hℓ ↦ A.corrections b ℓ ((le_max_left _ _).trans hℓ) }

/-- Regularity is certified for the actual restored completed equation
at every chosen corrected zero on the whole common neck interval. -/
structure TrineHeightRegularGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) extends TrineHeightGluingFiniteFamilyData D δ rate where
  corrected_inverse : ∀ b ℓ (hℓ : neck ≤ ℓ),
    (corrections b ℓ hℓ).correctedLinearization.comp
      (corrections b ℓ hℓ).correctedRightInverse = ContinuousLinearMap.id ℝ Target
  corrected_inverse_norm : ∀ b ℓ (hℓ : neck ≤ ℓ),
    ‖(corrections b ℓ hℓ).correctedRightInverse‖ ≤ 2*inverse_bound
  corrected_inverse_range : ∀ b ℓ (hℓ : neck ≤ ℓ),
    (corrections b ℓ hℓ).correctedRightInverse.range = (corrections b ℓ hℓ).right_inverse.range

/-- Actual exponential corrections become regular at one common neck
threshold, with no supplied regularity premise at their nonlinear zeros. -/
theorem exists_trineHeightRegularGluingFiniteFamilyData
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ) (hrate : 0 < rate) :
    Nonempty (TrineHeightRegularGluingFiniteFamilyData D δ rate) := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    TrineHeightGluingInverseFamily.eventually_regularCorrections
      (A.branches b).left (A.branches b).right
      (A.branches b).splice.chart (A.branches b).splice.planes (A.branches b).inverse
      hδ rate hrate A.error_constant A.source_radius
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  let Z := A.raiseNeck T
  refine ⟨{
    toTrineHeightGluingFiniteFamilyData := Z
    corrected_inverse := ?_
    corrected_inverse_norm := ?_
    corrected_inverse_range := ?_ }⟩
  · intro b ℓ hℓ
    exact (hT ℓ ((le_max_right A.neck T).trans hℓ) b (Z.corrections b ℓ hℓ)).1
  · intro b ℓ hℓ
    exact (hT ℓ ((le_max_right A.neck T).trans hℓ) b (Z.corrections b ℓ hℓ)).2.1.trans
      (mul_le_mul_of_nonneg_left (A.inverse_bound_ge b) (by norm_num))
  · intro b ℓ hℓ
    exact (hT ℓ ((le_max_right A.neck T).trans hℓ) b (Z.corrections b ℓ hℓ)).2.2.1

/-- Surjectivity concerns the genuine derivative of the same completed
physical equation, with the original weight and trace planes. -/
theorem TrineHeightRegularGluingFiniteFamilyData.corrected_surjective
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightRegularGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    Surjective (A.corrections b ℓ hℓ).correctedLinearization := by
  intro y
  exact ⟨(A.corrections b ℓ hℓ).correctedRightInverse y,
    DFunLike.congr_fun (A.corrected_inverse b ℓ hℓ) y⟩

/-- Shifted convergence is uniform both on each closed-strip window
and over the entire original finite two-level carrier. Boundary edges
are included. The two limiting representatives are those retained by
the actual original branches. -/
theorem TrineHeightGluingFiniteFamilyData.eventually_shifted_physical_displacement
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ) (hrate : 0 < rate) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ b : TrineHeightBrokenConfigurations D,
      ∀ hℓ : A.neck ≤ ℓ, ∀ z ∈ Floer.closedStrip, |z.1| ≤ a →
        dist (stripMap (A.corrections b ℓ hℓ).physicalMap (z - (ℓ,0)))
          (stripMap (A.branches b).left.representative.map z) < ε ∧
        dist (stripMap (A.corrections b ℓ hℓ).physicalMap (z + (ℓ,0)))
          (stripMap (A.branches b).right.representative.map z) < ε := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    TrineHeightGluingInverseFamily.eventually_shifted_physical_displacement
      (A.branches b).inverse hδ (K := A.error_constant) (ρ := A.source_radius) hrate hε a
  filter_upwards [eventually_all.2 hEach] with ℓ hAll
  intro b hℓ
  exact hAll b (A.corrections b ℓ hℓ)

end JainFirst.Pairwise.TrineAmbient
