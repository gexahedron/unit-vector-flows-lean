module

public import JainFirst.Pairwise.TrineHeightGluingClass
public import JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripTopologyCore

/-!
# The original native coefficient of the actual correction

Restoring the original native boundary labels is induced by the identity
map on the ambient product and on the two labels. The actual corrected
square therefore has the product of the already constructed native
coefficients of the two original quotient points. The left-to-right
signed class convention is unchanged.
-/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeInterface.V2 NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "P" => TrineProduct
local notation "Square" => ChordInterval × ChordInterval
local notation "Labels" => stripLabels globalTrine globalEquators
local notation "Class" => PolygonClass (TopCat.of P) Labels
local notation "NativeClass" => PolygonClass (TopCat.of P) nativeLabels
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal identity on the ambient product, with the original
native names for the same two boundary subsets. -/
@[expose]
def trineGluingNativeClassMap : Class ⟶ NativeClass :=
  PolygonClass.map (X := TopCat.of P) (Y := TopCat.of P)
    (ι := Bool) (κ := Bool) Labels nativeLabels (TopCat.ofHom (ContinuousMap.id P)) id
    (fun b p hp ↦ by
      cases b
      · change p ∈ nativeLabels false
        rwa [← globalTrine_eq_nativeLabels]
      · change p ∈ nativeLabels true
        rwa [← globalEquators_eq_nativeLabels])

/-- Relabelling the actual square leaves its map, orientation and two
side parameters unchanged. -/
theorem trineGluingNativeClassMap_signedSquareClass (m : C(Square,P))
    (hLower : ∀ s, m (s,0) ∈ globalTrine)
    (hUpper : ∀ s, m (s,1) ∈ globalEquators) :
    trineGluingNativeClassMap (signedSquareClass Labels false true m hLower hUpper) =
      signedSquareClass nativeLabels false true m
        (fun s ↦ by rw [← globalTrine_eq_nativeLabels]; exact hLower s)
        (fun s ↦ by rw [← globalEquators_eq_nativeLabels]; exact hUpper s) := by
  exact signedSquareClass_map Labels nativeLabels false true m hLower hUpper
    (TopCat.ofHom (ContinuousMap.id P)) id _

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}

/-- The native-labelled representative has the image of the original
signed polygon class under the identity relabelling. -/
theorem trineGluingNativeClassMap_polygonClass (u : Strip D input output) :
    trineGluingNativeClassMap u.polygonClass = (nativeLabelStrip u).polygonClass := by
  rw [u.polygonClass_eq_signedSquareClass,
    (nativeLabelStrip u).polygonClass_eq_signedSquareClass]
  exact trineGluingNativeClassMap_signedSquareClass u.map u.atLower u.atUpper

/-- The coefficient of the original quotient point equals the coefficient
of its retained literal representative. -/
theorem TrineHeightIsolatedGluingData.trineModuliWeight_eq_representative
    {q : IsolatedStrip input output} {δ : ℝ}
    (L : TrineHeightIsolatedGluingData q δ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    trineModuliWeight lambda q.val =
      nativeStripWeight lambda (nativeLabelStrip L.representative) := by
  rw [← L.point]
  exact trineModuliWeight_mk lambda ⟨L.representative,L.nonstationary⟩

variable {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  (S : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S.chart S.planes)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ

/-- The native coefficient of the literal completed physical square is
the product of the existing coefficients of the original two quotient
points. No new character or class-conservation premise is supplied. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeWeight_eq_mul
    (hδ : 0 ≤ δ) (rate K ρ : ℝ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      nativePolygonWeight lambda
        (signedSquareClass nativeLabels false true C.physicalMap
          (fun s ↦ by rw [← globalTrine_eq_nativeLabels]; exact C.physicalMap_boundary hδ false s)
          (fun s ↦ by rw [← globalEquators_eq_nativeLabels]; exact C.physicalMap_boundary hδ true s)) =
        trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [S.eventually_physicalClass_eq_add I hδ rate K ρ] with ℓ hℓ C
  rw [← trineGluingNativeClassMap_signedSquareClass C.physicalMap
    (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true), hℓ C,
    map_add, nativePolygonWeight_add,
    trineGluingNativeClassMap_polygonClass, trineGluingNativeClassMap_polygonClass,
    L.trineModuliWeight_eq_representative lambda, R.trineModuliWeight_eq_representative lambda]
  rfl

/-- Every smooth-strip recovery of the same corrected map inherits the
product of the original native quotient coefficients. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeStripWeight_eq_mul_of_map_eq
    (hδ : 0 ≤ δ) (rate K ρ : ℝ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ g : Strip D input output, g.map = C.physicalMap →
        nativeStripWeight lambda (nativeLabelStrip g) =
          trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [S.eventually_polygonClass_eq_add_of_map_eq I hδ rate K ρ]
    with ℓ hℓ C g hg
  unfold nativeStripWeight
  rw [← trineGluingNativeClassMap_polygonClass, hℓ C g hg,
    map_add, nativePolygonWeight_add,
    trineGluingNativeClassMap_polygonClass, trineGluingNativeClassMap_polygonClass,
    L.trineModuliWeight_eq_representative lambda, R.trineModuliWeight_eq_representative lambda]
  rfl

end JainFirst.Pairwise.TrineAmbient
