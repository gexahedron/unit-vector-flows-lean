module

public import JainFirst.Pairwise.TrineHeightGluingClassNative
public import JainFirst.Pairwise.TrineHeightGluingNonstationary
public import JainFirst.Pairwise.TrineHeightGluingFiniteClass
import all JainFirst.Floer.StripTopologyCore

/-!
# The native quotient coefficient after exact strip recovery

Convergence to the original nonstationary component proves that an exact
strip recovery is nonstationary. Its original translation-quotient point
therefore exists and has the product of the original native coefficients.
No assertion of isolation or of a Fredholm index is needed here.
-/

public noncomputable section

open Filter TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeInterface.V2 NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  (S : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S.chart S.planes)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ

/-- Every exact strip recovery is proved nonstationary, and its actual
translation-quotient coefficient is the product of the original two
quotient coefficients. Both facts hold for every correction packet after
one common neck threshold. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeModuliWeight_eq_mul_of_map_eq
    (hδ : 0 ≤ δ) {rate : ℝ} (hRate : 0 < rate) (K ρ : ℝ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ g : Strip D input output, g.map = C.physicalMap →
        ∃ hNonstationary : g.Nonstationary,
          trineModuliWeight lambda (stripPoint D input output ⟨g,hNonstationary⟩) =
            trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [I.eventually_recovery_nonstationary hδ hRate,
    S.eventually_nativeStripWeight_eq_mul_of_map_eq I hδ rate K ρ lambda]
    with ℓ hNonstationary hWeight C g hg
  refine ⟨hNonstationary C g hg,?_⟩
  exact (trineModuliWeight_mk lambda ⟨g,hNonstationary C g hg⟩).trans (hWeight C g hg)

/-- One common later neck interval works for every original broken pair
in the finite family. The correction packets are the literal packets
already retained by that family. -/
theorem TrineHeightClassGluingFiniteFamilyData.eventually_nativeModuliWeight_eq_mul_of_map_eq
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate) (hRate : 0 < rate)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ hℓ : A.neck ≤ ℓ,
      ∀ (b : TrineHeightBrokenConfigurations D) (g : Strip D b.1 b.2.1),
        g.map = (A.corrections b ℓ hℓ).physicalMap →
          ∃ hNonstationary : g.Nonstationary,
            trineModuliWeight lambda (stripPoint D b.1 b.2.1 ⟨g,hNonstationary⟩) =
              trineModuliWeight lambda b.2.2.2.1.val *
                trineModuliWeight lambda b.2.2.2.2.val := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_recovery_nonstationary
      (K := A.error_constant) (ρ := A.source_radius) A.weight_nonneg hRate
  filter_upwards [eventually_all.2 hEach, eventually_ge_atTop A.neck] with ℓ hℓ hNeck
  refine ⟨hNeck,?_⟩
  intro b g hg
  have hNonstationary := hℓ b (A.corrections b ℓ hNeck) g hg
  refine ⟨hNonstationary,?_⟩
  apply (trineModuliWeight_mk lambda ⟨g,hNonstationary⟩).trans
  unfold nativeStripWeight
  rw [(nativeLabelStrip g).polygonClass_eq_signedSquareClass]
  change nativePolygonWeight lambda
    (signedSquareClass nativeLabels false true g.map
      (nativeLabelStrip g).atLower (nativeLabelStrip g).atUpper) = _
  simpa only [hg] using A.nativeWeight_eq_mul lambda b ℓ hNeck

end JainFirst.Pairwise.TrineAmbient
