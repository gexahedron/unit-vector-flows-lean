module

public import JainFirst.Pairwise.TrineSpatialGluingClass
public import JainFirst.Pairwise.TrineHeightGluingHomotopy
import all JainFirst.Floer.SplitProductCounts

/-!
# Actual correction classes and multiplicative coefficients

The original isolated-pair splice supplies the centered chart used in
the geometric class comparison. Its literal preglue has the sum of the
two original signed classes. The radial tube homotopy transfers this
identity to the actual completed correction, and every unit-valued
character therefore gives the product of the original coefficients.
The order is the original left strip followed by the original right strip.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Labels" => stripLabels globalTrine globalEquators
local notation "Class" => PolygonClass (TopCat.of P) Labels
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  (S : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S.chart S.planes)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ

/-- For every sufficiently long neck, the literal zero-state map of
every actual correction packet has the sum of the original component
classes. The chart and all required homotopy data come from the actual
isolated-pair splice. -/
theorem TrineHeightIsolatedPairSplice.eventually_preglueClass_eq_add
    (hδ : 0 ≤ δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      signedSquareClass Labels false true C.preglueMap
        (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true) =
        L.representative.polygonClass+R.representative.polygonClass := by
  filter_upwards [eventually_trinePreglue_signedSquareClass_eq_add
    L.representative R.representative S.chart S.center_mem S.centered]
    with ℓ hℓ C
  exact hℓ C.preglueMap C.preglueMap_literal
    (C.tubeMap_at_output 0) (C.tubeMap_at_input 0)
    (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true)

/-- The actual completed physical correction has exactly the sum of
the two original signed integral classes. This uses the constructed
geometric concatenation comparison and the actual radial tube homotopy. -/
theorem TrineHeightIsolatedPairSplice.eventually_physicalClass_eq_add
    (hδ : 0 ≤ δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      signedSquareClass Labels false true C.physicalMap
        (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true) =
        L.representative.polygonClass+R.representative.polygonClass := by
  filter_upwards [S.eventually_preglueClass_eq_add I hδ rate K ρ] with ℓ hℓ C
  exact (C.signedSquareClass_physicalMap_eq_preglueMap hδ).trans (hℓ C)

/-- The same signed class character is used on the actual correction
and both original components, with no reversal or inverse of a weight. -/
theorem TrineHeightIsolatedPairSplice.eventually_characterValue_eq_mul
    (hδ : 0 ≤ δ) (rate K ρ : ℝ)
    {𝕜 : Type*} [CommRing 𝕜] (w : Class →+ Additive 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      characterValue w (signedSquareClass Labels false true C.physicalMap
        (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true)) =
        characterValue w L.representative.polygonClass *
          characterValue w R.representative.polygonClass := by
  filter_upwards [S.eventually_physicalClass_eq_add I hδ rate K ρ] with ℓ hℓ C
  rw [hℓ C]
  simp [characterValue]

/-- Any smooth-strip recovery of this exact corrected physical map has
the class sum already proved for the completed correction. -/
theorem TrineHeightIsolatedPairSplice.eventually_polygonClass_eq_add_of_map_eq
    (hδ : 0 ≤ δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ g : Strip D input output, g.map = C.physicalMap →
        g.polygonClass = L.representative.polygonClass+R.representative.polygonClass := by
  filter_upwards [S.eventually_physicalClass_eq_add I hδ rate K ρ] with ℓ hℓ C g hg
  rw [g.polygonClass_eq_signedSquareClass]
  simpa only [hg] using hℓ C

end JainFirst.Pairwise.TrineAmbient
