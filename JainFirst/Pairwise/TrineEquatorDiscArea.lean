module

public import JainFirst.Pairwise.TrineNativeAreaRestrictions
public import JainFirst.DiscAreaClass
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.Floer.Cards.UniformDiscEnergyGap
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineNativeAreaRestrictions

/-!
# The sharp area threshold for actual native equator discs

The source integral of every smooth disc on the literal global equator support
is its native relative area. The existing relative period theorem therefore
gives an integral multiple of `2π` for the actual area. Tameness makes that
multiple positive for a nonconstant disc, giving the same sharp threshold for
every tame frozen structure, without a prescribed area or product structure.
-/

public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual smooth-disc area equals the native relative pairing on the same
literal equator support and the same integral relative class. -/
theorem globalEquatorDisc_area_eq_nativeRelativeArea
    (u : Disc triangleModel globalEquators) :
    u.area trineProductForm = nativeEquatorRelativeArea u.relClass := by
  let := globalEquatorCharts
  let := globalEquatorCharts_isManifold
  let : CompactSpace globalEquators := isCompact_iff_compactSpace.mp isCompact_globalEquators
  change u.area trineProductForm =
    relativeArea globalEquator_val_isSmoothEmbedding.contMDiff Topology.IsEmbedding.subtypeVal
      trineProductForm ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
      globalEquator_val_mpullback_eq_zero u.relClass
  exact DiscAreaComparison.area_eq_relativeArea globalEquator_val_isSmoothEmbedding
    trineProductForm ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    globalEquator_val_mpullback_eq_zero u

/-- Every actual smooth equator disc has area in `2πℤ`, with no equation hypothesis. -/
theorem globalEquatorDisc_area_mem_two_pi (u : Disc triangleModel globalEquators) :
    ∃ k : ℤ, u.area trineProductForm = (2 * Real.pi) * (k : ℝ) := by
  obtain ⟨k, hk⟩ := nativeEquatorRelativeArea_period u.relClass
  exact ⟨k, (globalEquatorDisc_area_eq_nativeRelativeArea u).trans hk⟩

/-- Every nonconstant actual equator disc for any tame frozen structure costs
at least `2π` of its actual symplectic area. -/
theorem globalEquatorTame_two_pi_le_disc_area
    {Q : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hQ : trineProductForm.Tames Q)
    (u : HolomorphicDisc triangleModel globalEquators Q) (hu : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area trineProductForm := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap hQ globalTorusParam_lagrangian
  rw [range_globalTorusParam] at hgap
  have hpos : 0 < u.val.area trineProductForm :=
    hε.trans_le (u.le_area_of_gap hgap hu)
  obtain ⟨k, hk⟩ := globalEquatorDisc_area_mem_two_pi u.val
  rw [hk] at hpos ⊢
  have hkpos : 0 < k := by
    have h : 0 < (k : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi)

end JainFirst.Pairwise.TrineAmbient
