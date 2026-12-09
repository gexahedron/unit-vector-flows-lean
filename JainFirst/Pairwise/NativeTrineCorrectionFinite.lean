module

public import JainFirst.Pairwise.NativeTrineCorrectionInvariants
public import JainFirst.Pairwise.TrineHeightGluingSplicedFinite

/-!
# Actual native strips on the unchanged finite gluing family

Recovery is performed on each already retained correction. It changes no
branch, radius, numerical bound, neck threshold or packet. The complete
original broken-pair carrier is retained. The existing native phase, quotient,
curve, class, energy and compact-escape conclusions now apply to these
constructed strips rather than to hypothetical exact recoveries.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- Recover exactly the packet already selected on the original common
neck interval. No new correction choice or later threshold is made. -/
@[expose] def TrineHeightGluingFiniteFamilyData.recoveredStrip
    (A : TrineHeightGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    Strip D b.1 b.2.1 :=
  (A.corrections b ℓ hℓ).nativeStrip hδ

/-- Exact full compactified-map readback for the whole retained family. -/
@[simp] theorem TrineHeightGluingFiniteFamilyData.recoveredStrip_map
    (A : TrineHeightGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    (A.recoveredStrip hδ b ℓ hℓ).map = (A.corrections b ℓ hℓ).physicalMap := rfl

/-- Original integral classes add on every constructed native strip in
the already class-certified finite family. -/
theorem TrineHeightClassGluingFiniteFamilyData.recoveredStrip_class
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ).polygonClass =
      (A.branches b).left.representative.polygonClass +
        (A.branches b).right.representative.polygonClass :=
  A.polygonClass_eq_add_of_map_eq b ℓ hℓ
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) rfl

/-- The actual native coefficient of each recovered strip is the
product of the two original quotient coefficients. -/
theorem TrineHeightClassGluingFiniteFamilyData.recoveredStrip_weight
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    nativeStripWeight lambda (nativeLabelStrip
      (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ)) =
      trineModuliWeight lambda b.2.2.2.1.val * trineModuliWeight lambda b.2.2.2.2.val := by
  let g := A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ
  change nativeStripWeight lambda (nativeLabelStrip g) = _
  unfold nativeStripWeight
  rw [← trineGluingNativeClassMap_polygonClass, A.recoveredStrip_class hδ,
    map_add, nativePolygonWeight_add,
    trineGluingNativeClassMap_polygonClass, trineGluingNativeClassMap_polygonClass,
    (A.branches b).left.trineModuliWeight_eq_representative lambda,
    (A.branches b).right.trineModuliWeight_eq_representative lambda]
  rfl

/-- Every retained native family now has actual index-two phase and
quotient charts and exact physical energy addition at every chosen neck. -/
theorem TrineHeightNativeGluingFiniteFamilyData.recoveredStrip_native
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    Nonempty (TrineSpatialGluingNativePhaseData
      (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) δ) ∧
    Nonempty (TrineSpatialGluingNativeQuotientData
      (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) δ) ∧
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ).energy =
      b.2.2.2.1.val.energy + b.2.2.2.2.val.energy :=
  A.native_recovery b ℓ hℓ
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) rfl

/-- The constructed strips are nonstationary on the original native
family's full retained neck interval. -/
theorem TrineHeightNativeGluingFiniteFamilyData.recoveredStrip_nonstationary
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ).Nonstationary := by
  obtain ⟨Q⟩ := (A.recoveredStrip_native hδ b ℓ hℓ).2.1
  exact Q.native.nonstationary

/-- The original quotient at each actual recovered strip has the
already constructed real-coordinate neighbourhood and smooth slice lift. -/
theorem TrineHeightNativeCurveGluingFiniteFamilyData.recoveredStrip_curve
    (A : TrineHeightNativeCurveGluingFiniteFamilyData D δ rate) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    Nonempty (TrineSpatialGluingNativeCurveData
      (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) δ) :=
  A.curve_recovery b ℓ hℓ
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ) rfl

/-- Compact escape for the actual native recovery family, with one
common threshold for all exterior ends and all original broken pairs. -/
theorem TrineHeightNativeGluingFiniteFamilyData.exists_neck_recoveredStrip_outside_compacts
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate)
    (hδ : 0 < δ) (hRate : 0 < rate)
    (K : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : A.neck ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations D,
        stripPoint D b.1 b.2.1
          ⟨A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ (hT.trans hℓ),
            A.recoveredStrip_nonstationary hδ b ℓ (hT.trans hℓ)⟩ ∉ K b.1 b.2.1 := by
  obtain ⟨T, hT, hEscape⟩ := A.exists_neck_outside_compacts hRate K hK
  refine ⟨T, hT, fun ℓ hℓ b ↦ ?_⟩
  obtain ⟨hn, hOut⟩ := hEscape ℓ hℓ b
    (A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ (hT.trans hℓ)) rfl
  exact hOut

end JainFirst.Pairwise.TrineAmbient
