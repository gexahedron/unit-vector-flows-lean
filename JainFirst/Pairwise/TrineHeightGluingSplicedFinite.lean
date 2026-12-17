module

public import JainFirst.Pairwise.TrineHeightGluingSplicedSource
public import JainFirst.Pairwise.TrineHeightGluingSmoothOffset
public import JainFirst.Pairwise.TrineHeightGluingNativeCurve

/-!
# Source identifications and smooth offsets on the retained finite family

One further neck threshold makes the continuous source identifications
and smooth original weighted offsets available for every original broken
configuration. The native curve family, its selected weight, and all its
correction packets are retained literally.
-/

public noncomputable section

open Filter Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The retained finite family, with a common neck threshold for source
gauges and smooth offsets. This does not assert a continuous choice of
the previously selected nonlinear correction packets. -/
structure TrineHeightSourceGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) extends TrineHeightNativeCurveGluingFiniteFamilyData D δ rate where
  source_data : ∀ b, TrineHeightGluingSplicedSourceData (branches b).inverse
  parameter_neck : ℝ
  parameter_neck_ge : neck ≤ parameter_neck
  source_neck_le : ∀ b, (source_data b).neck ≤ parameter_neck
  offset_smooth : ∀ b,
    ContDiffOn ℝ ∞
      ((branches b).inverse.parameterOffset (branches b).left (branches b).right
        (branches b).splice.chart (branches b).splice.planes) (Ioi parameter_neck)

/-- All new parameter conclusions are attached to the exact supplied
native family. Only a separate common parameter threshold is selected. -/
theorem TrineHeightNativeCurveGluingFiniteFamilyData.exists_sourceData
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightNativeCurveGluingFiniteFamilyData D δ rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ S : TrineHeightSourceGluingFiniteFamilyData D δ rate,
      S.toTrineHeightNativeCurveGluingFiniteFamilyData = A := by
  classical
  let source (b : TrineHeightBrokenConfigurations D) :=
    Classical.choice ((A.branches b).inverse.exists_splicedSourceData ε hε hπ hH hRound)
  have hOffset (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.exists_contDiff_parameterOffset_ray (A.branches b).left
      (A.branches b).right (A.branches b).splice.chart (A.branches b).splice.planes
  choose t ht using hOffset
  have hEach (b : TrineHeightBrokenConfigurations D) :
      ∀ᶠ ℓ : ℝ in atTop, (source b).neck ≤ ℓ ∧ t b ≤ ℓ :=
    (eventually_ge_atTop (source b).neck).and (eventually_ge_atTop (t b))
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  let ℓ₀ := max A.neck T
  have hBounds (b : TrineHeightBrokenConfigurations D) :
      (source b).neck ≤ ℓ₀ ∧ t b ≤ ℓ₀ := hT ℓ₀ (le_max_right _ _) b
  exact ⟨{
    toTrineHeightNativeCurveGluingFiniteFamilyData := A
    source_data := source
    parameter_neck := ℓ₀
    parameter_neck_ge := le_max_left _ _
    source_neck_le := fun b ↦ (hBounds b).1
    offset_smooth := fun b ↦ (ht b).mono (fun ℓ hℓ ↦ lt_of_le_of_lt (hBounds b).2 hℓ) },rfl⟩

end JainFirst.Pairwise.TrineAmbient
