module

public import JainFirst.Pairwise.NativeRestoredTrineBackground
public import JainFirst.Pairwise.NativeRestoredTrinePhysical
public import JainFirst.Pairwise.TrineHeightGluingCorrection
import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.NativeInterface.V2.Strips

/-!
# Physical smoothness of the same restored-offset gluing correction

The retained packet's weak equation already includes its generally nonzero
physical centre offset. The whole original tube radius and exact moving
traces supply the checked interior and both checked physical boundary
bootstraps. The literal map is the representative. No coordinate inverse,
finite-energy field, native representative, new packet or smaller radius
is an assumption or conclusion of this smoothness action.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredGluing

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.Analysis JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

private theorem correction_support (hδ : 0 < δ) {rate K ρ ℓ : ℝ}
    (c : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) (side : Bool) (s : ℝ) :
    stripMap (c.tube_data.tube.map c.correction) (s, if side then 1 else 0) ∈
      range (boundaryEmbedding side) := by
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hp := c.tube_data.tube.value_mem_movingPlane_of_region hδ.le c.correction_region side s hw
  have hx := c.tube_data.tube.value_ball c.correction_region ⟨w, hw⟩
  rw [boundaryEmbedding_range]
  rw [c.tube_data.tube.stripMap_eq_tube c.correction_region hw]
  exact c.tube_data.traces side s _ (by simpa only [← c.tube_data.radius_eq] using hx) hp

private theorem coefficient_product_smooth (ℓ : ℝ) {r : ℝ} :
    ContDiffOn ℝ ∞
      (fun q : Point × Fibre ↦
        (trineSpatialGluingWholeBackground L.representative R.representative
          L.transport R.transport L.component.background R.component.background ℓ q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := by
  have hbg := retainedBackground_smooth L.representative R.representative L.transport R.transport
    L.component R.component ℓ
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Point × Fibre → Point)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Point × Fibre → Fibre)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := contDiff_snd.contDiffOn
  exact (hbg.comp hfst (fun _ hq ↦ hq.1)).prodMk hsnd

/-- The same retained correction has its literal smooth physical map on
both original strip edges and the whole strip interior. The generally
nonzero restored offset, datum, packet, inverse family and weight stay fixed. -/
theorem correction_smooth (hδ : 0 < δ) {rate K ρ ℓ : ℝ}
    (c : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    ContMDiffOn 𝓘(ℝ, Point) I₃ ∞
      (stripMap (c.tube_data.tube.map c.correction)) Floer.closedStrip := by
  let background := trineSpatialGluingWholeBackground L.representative R.representative
    L.transport R.transport L.component.background R.component.background ℓ
  let principal := trineSpatialGluingWholePrincipal
    L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
  let lower := trineSpatialGluingWholeResidual
    L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
  have hfeatures : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ (background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) c.tube_data.tube.radius) :=
    coefficient_product_smooth L R ℓ
  have hmaps : MapsTo (fun q : Point × Fibre ↦ (background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) c.tube_data.tube.radius)
      (I.whole_data.domain ×ˢ ball (0 : Fibre) c.tube_data.tube.radius) :=
    fun q hq ↦ ⟨c.tube_data.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩
  exact physical_weak_bootstrap c.tube_data.tube
    (fun w x ↦ principal (background w, x)) (fun w x ↦ lower (background w, x))
    (c.tube_data.principal_smooth.comp hfeatures hmaps)
    (c.tube_data.residual_smooth.comp hfeatures hmaps) c.tube_data.coefficients_exact
    c.correction c.correction_region c.weak_equation (correction_support L R ψ B I hδ c)

end JainFirst.Pairwise.NativeRestoredGluing
