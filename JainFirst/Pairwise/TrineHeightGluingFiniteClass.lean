module

public import JainFirst.Pairwise.TrineHeightGluingFiniteRegular
public import JainFirst.Pairwise.TrineHeightGluingClass
public import JainFirst.Pairwise.TrineHeightGluingClassNative

/-!
# Uniform integral class and coefficient identities for all broken pairs

A single later neck threshold retains the actual regular corrections and
makes every corrected integral class equal to the sum of its two original
component classes. Every unit-valued character therefore multiplies on
the same physical maps. No class-conservation identity is a premise.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option synthInstance.maxSize 256

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Labels" => stripLabels globalTrine globalEquators
local notation "Class" => PolygonClass (TopCat.of TrineProduct) Labels

/-- Restrict the regular family without changing any chosen map,
inverse, equation, source radius or numerical bound. -/
@[expose] def TrineHeightRegularGluingFiniteFamilyData.raiseNeck
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightRegularGluingFiniteFamilyData D δ rate) (T : ℝ) :
    TrineHeightRegularGluingFiniteFamilyData D δ rate where
  toTrineHeightGluingFiniteFamilyData := A.toTrineHeightGluingFiniteFamilyData.raiseNeck T
  corrected_inverse := fun b ℓ hℓ ↦
    A.corrected_inverse b ℓ ((le_max_left _ _).trans hℓ)
  corrected_inverse_norm := fun b ℓ hℓ ↦
    A.corrected_inverse_norm b ℓ ((le_max_left _ _).trans hℓ)
  corrected_inverse_range := fun b ℓ hℓ ↦
    A.corrected_inverse_range b ℓ ((le_max_left _ _).trans hℓ)

/-- Every chosen physical map in the common long-neck family has its
actual signed integral class, computed from the two original strips. -/
structure TrineHeightClassGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) extends TrineHeightRegularGluingFiniteFamilyData D δ rate where
  weight_nonneg : 0 ≤ δ
  class_add : ∀ b ℓ (hℓ : neck ≤ ℓ),
    signedSquareClass Labels false true (corrections b ℓ hℓ).physicalMap
      ((corrections b ℓ hℓ).physicalMap_boundary weight_nonneg false)
      ((corrections b ℓ hℓ).physicalMap_boundary weight_nonneg true) =
      (branches b).left.representative.polygonClass +
        (branches b).right.representative.polygonClass

/-- The derived geometric class identity holds on one common neck
interval for the entire original finite carrier. Regularity and every
previous numerical bound are retained when enlarging the threshold. -/
theorem exists_trineHeightClassGluingFiniteFamilyData
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightRegularGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) :
    Nonempty (TrineHeightClassGluingFiniteFamilyData D δ rate) := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).splice.eventually_physicalClass_eq_add (A.branches b).inverse
      hδ rate A.error_constant A.source_radius
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  let Z := A.raiseNeck T
  refine ⟨{
    toTrineHeightRegularGluingFiniteFamilyData := Z
    weight_nonneg := hδ
    class_add := ?_ }⟩
  intro b ℓ hℓ
  exact hT ℓ ((le_max_right A.neck T).trans hℓ) b (Z.corrections b ℓ hℓ)

/-- Any character of the actual integral relative class multiplies on
the original components and their chosen physical correction. -/
theorem TrineHeightClassGluingFiniteFamilyData.characterValue_eq_mul
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate)
    {𝕜 : Type*} [CommRing 𝕜] (w : Class →+ Additive 𝕜ˣ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    characterValue w (signedSquareClass Labels false true (A.corrections b ℓ hℓ).physicalMap
      ((A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg false)
      ((A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg true)) =
      characterValue w (A.branches b).left.representative.polygonClass *
        characterValue w (A.branches b).right.representative.polygonClass := by
  rw [A.class_add]
  simp only [characterValue, map_add]
  rfl

/-- An eventual native recovery with exactly this physical map has the
class sum already computed for that map. No native recovery is presumed
in the construction of the weak family itself. -/
theorem TrineHeightClassGluingFiniteFamilyData.polygonClass_eq_add_of_map_eq
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ)
    (g : Strip D b.1 b.2.1) (hg : g.map = (A.corrections b ℓ hℓ).physicalMap) :
    g.polygonClass = (A.branches b).left.representative.polygonClass +
      (A.branches b).right.representative.polygonClass := by
  rw [g.polygonClass_eq_signedSquareClass]
  simpa only [hg] using A.class_add b ℓ hℓ

/-- The already constructed native coefficient is multiplicative for
all original quotient pairs at the same common neck threshold. -/
theorem TrineHeightClassGluingFiniteFamilyData.nativeWeight_eq_mul
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    NativeTorusWeights.nativePolygonWeight lambda
      (signedSquareClass NativeTorusWeights.nativeLabels false true
        (A.corrections b ℓ hℓ).physicalMap
        (fun s ↦ by
          rw [← globalTrine_eq_nativeLabels]
          exact (A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg false s)
        (fun s ↦ by
          rw [← globalEquators_eq_nativeLabels]
          exact (A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg true s)) =
      trineModuliWeight lambda b.2.2.2.1.val * trineModuliWeight lambda b.2.2.2.2.val := by
  rw [← trineGluingNativeClassMap_signedSquareClass (A.corrections b ℓ hℓ).physicalMap
    ((A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg false)
    ((A.corrections b ℓ hℓ).physicalMap_boundary A.weight_nonneg true), A.class_add,
    map_add, NativeTorusWeights.nativePolygonWeight_add,
    trineGluingNativeClassMap_polygonClass, trineGluingNativeClassMap_polygonClass,
    (A.branches b).left.trineModuliWeight_eq_representative lambda,
    (A.branches b).right.trineModuliWeight_eq_representative lambda]
  rfl

end JainFirst.Pairwise.TrineAmbient
