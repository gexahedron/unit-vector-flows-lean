module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockFWeights
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockFEnds
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SphereProduct
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# V2 spectral realization at every actual block chord

The actual embedding tangents, the chart-derivative frame and the identity flow
realize the V2 end operator. A single spectral bound and growing weight work at
all four chords. This is the full endpoint spectral predicate, not a claim that
the two-dimensional completed strip operator has an inverse.
-/

public noncomputable section

open Function MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

/-- The V2 lower tangent predicate is the actual lower defining-map tangent. -/
theorem lowerBrane_tangentAt_iff {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) (v : TangentSpace vertexModel p.val) :
    (lowerBrane t).TangentAt p.val v ↔ v ∈ lowerTangent t p.val := by
  constructor
  · rintro ⟨y, hy, hv⟩
    have hy' : lowerParam t y = p.val := hy
    have hr := lowerParam_range_eq_tangent ht0 ht y (hy'.symm ▸ p.property.2)
    change v ∈ ((mfderiv LowerModel vertexModel (lowerParam t) y).range).map
      (tangentSpaceCast vertexModel (lowerParam t y) p.val).toLinearMap at hv
    rw [hr] at hv
    rw [hy'] at hv
    change v ∈ (lowerTangent t p.val).map LinearMap.id at hv
    simpa only [Submodule.map_id] using hv
  · intro hv
    obtain ⟨y, hy⟩ := (range_lowerParam t).symm ▸ p.property.1
    refine ⟨y, hy, ?_⟩
    have hr := lowerParam_range_eq_tangent ht0 ht y (hy.symm ▸ p.property.2)
    change v ∈ ((mfderiv LowerModel vertexModel (lowerParam t) y).range).map
      (tangentSpaceCast vertexModel (lowerParam t y) p.val).toLinearMap
    rw [hr, hy]
    change v ∈ (lowerTangent t p.val).map LinearMap.id
    simpa only [Submodule.map_id] using hv

/-- The V2 upper tangent predicate is the actual trine defining-map tangent. -/
theorem upperBrane_tangentAt_iff {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) (v : TangentSpace vertexModel p.val) :
    upperBrane.TangentAt p.val v ↔ v ∈ upperTangent p.val := by
  constructor
  · rintro ⟨y, hy, hv⟩
    have hy' : upperParam y = p.val := hy
    have hr := upperParam_range_eq_tangent ht0 ht y (hy'.symm ▸ p.property.1)
    change v ∈ ((mfderiv UpperModel vertexModel upperParam y).range).map
      (tangentSpaceCast vertexModel (upperParam y) p.val).toLinearMap at hv
    rw [hr] at hv
    rw [hy'] at hv
    change v ∈ (upperTangent p.val).map LinearMap.id at hv
    simpa only [Submodule.map_id] using hv
  · intro hv
    obtain ⟨y, hy⟩ := range_upperParam.symm ▸ p.property.2
    refine ⟨y, hy, ?_⟩
    have hr := upperParam_range_eq_tangent ht0 ht y (hy.symm ▸ p.property.1)
    change v ∈ ((mfderiv UpperModel vertexModel upperParam y).range).map
      (tangentSpaceCast vertexModel (upperParam y) p.val).toLinearMap
    rw [hr, hy]
    change v ∈ (upperTangent p.val).map LinearMap.id
    simpa only [Submodule.map_id] using hv

/-- The corner frame realizes the exact V2 end spectral predicate whenever the
displayed coercive estimate holds. There is no inverse or regularity premise. -/
theorem corner_endSpectralRealization {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {gap : ℝ} (hgap : 0 < gap)
    (hbound : ∀ v : ℝ → CornerCoordinates, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
      gap ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
        ∫ r in Icc (0 : ℝ) 1,
          ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r‖ ^ 2) :
    EndSpectralRealization stripData (lowerBrane t) upperBrane
      (fun _ x ↦ x) (cornerChord p) gap := by
  refine ⟨fun _ _ ↦ rfl, (fun _ ↦ cornerFrame p), (fun _ ↦ cornerStructure p),
    lowerCornerPlane p, upperCornerPlane p, ?_, ?_, ?_, ?_, hgap, hbound⟩
  · intro r _ v
    change cornerFrame p ((tangentSpaceCast vertexModel p.val p.val)
      (mfderiv vertexModel vertexModel id p.val v)) =
      cornerFrame p ((tangentSpaceCast vertexModel p.val p.val) v)
    rw [mfderiv_id]
    rfl
  · intro r _ v
    change TangentSpace vertexModel p.val at v
    change cornerStructure p (cornerFrame p v) = cornerFrame p
      (stripData.complexStructure.tangentEndomorphism (r, p.val) v)
    rw [stripData_complexStructure]
    change cornerFrame p
      ((potentialProductStructure (Fin 3)).almostComplexStructureAt p.val
        ((cornerFrame p).symm (cornerFrame p v))) =
      cornerFrame p (potentialProductStructure (Fin 3) p.val v)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · intro v
    change TangentSpace vertexModel p.val at v
    change cornerFrame p v ∈ lowerCornerPlane p ↔ (lowerBrane t).TangentAt p.val v
    rw [lowerBrane_tangentAt_iff ht0 ht p]
    change cornerFrame p v ∈ (lowerTangent t p.val).map
      (cornerFrame p).toLinearEquiv.toLinearMap ↔ _
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact (cornerFrame p).injective hwv ▸ hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  · intro v
    change TangentSpace vertexModel p.val at v
    change cornerFrame p v ∈ upperCornerPlane p ↔ upperBrane.TangentAt p.val v
    rw [upperBrane_tangentAt_iff ht0 ht p]
    change cornerFrame p v ∈ (upperTangent p.val).map
      (cornerFrame p).toLinearEquiv.toLinearMap ↔ _
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact (cornerFrame p).injective hwv ▸ hw
    · intro hv
      exact ⟨v, hv, rfl⟩

/-- One actual common weight and spectral bound satisfy V2 at every block chord. -/
theorem exists_block_endSpectralRealization {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧ ∀ x : Chord t,
      EndSpectralRealization stripData (lowerBrane t) upperBrane (fun _ p ↦ p) x gap := by
  obtain ⟨gap, δ, hadm, hbound⟩ := exists_admissible_corner_weight ht0 ht
  refine ⟨gap, δ, hadm, fun x ↦ ?_⟩
  let p := (cornerChordEquiv t).symm x
  have hx : cornerChord p = x := (cornerChordEquiv t).apply_symm_apply x
  rw [← hx]
  apply corner_endSpectralRealization ht0 ht p (hadm.1.trans hadm.2)
  intro v hv hv₀ hv₁
  simpa only [zero_smul, sub_zero] using
    hbound p 0 (by simpa only [abs_zero] using hadm.1.le) v hv hv₀ hv₁

/-- The actual chosen tilt has V2 spectral realization with no hypotheses. -/
theorem unitTilt_endSpectralRealization :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧ ∀ x : Chord 1,
      EndSpectralRealization stripData (lowerBrane 1) upperBrane (fun _ p ↦ p) x gap :=
  exists_block_endSpectralRealization (by norm_num) (by norm_num)

/-- The native exponent used by the growing completion satisfies frozen admissibility. -/
theorem block_admissibleExponent_four : NativeInterface.AdmissibleExponent (4 : ℝ≥0∞) := by
  norm_num [NativeInterface.AdmissibleExponent]

/-- At the chosen tilt, V2 smooth nondegeneracy of the actual branes has no premises. -/
theorem unitTilt_nondegeneratePair_v2 :
    NondegeneratePair stripData blockNondegenerate
      (I₀ := LowerModel) (I₁ := UpperModel) (lowerParam 1) upperParam
      (fun _ p ↦ p) :=
  block_nondegeneratePair_v2 (by norm_num) (by norm_num)

end JainFirst.Native.Slice.Block
