module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalCompatibility
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalCompatibility
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# The actual compatible principal family on the compactified strip

The compact family includes both chord ends. It is the original physical
complex structure transported by the same centre frame, and its matrix
is the existing finite-feature principal formula. This gives compact
control for the compatible principal homotopy without extending the
strip or assuming a uniform bound for a new family.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Ω" => StripProductTransport.modelSymplecticForm
  (heightGraphStripStraightenedMap G X Y φ u)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι
local notation "F" => roundGraphSpatialAmbient G φ u
local notation "χ" => roundGraphSpatialFeatures G φ u T
local notation "e" q => roundGraphSpatialCentreFrame G φ u T q
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)

/-- The actual complex structure in the original frame, including the
two compactified chord ends. -/
def roundGraphSpatialCompactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    AlmostComplexStructure Fibre :=
  (A.complexStructure.almostComplexStructureAt ((q.2 : ℝ), u.map q)).transport
    (e q).symm.toLinearEquiv

theorem roundGraphSpatialCompactCentreComplex_apply
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) (v : Fibre) :
    roundGraphSpatialCompactCentreComplex G φ u T A q v =
      (e q).symm (A.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q) ((e q) v)) := by
  rw [roundGraphSpatialCompactCentreComplex, AlmostComplexStructure.transport_apply]
  rfl

theorem roundGraphSpatialCompactCentreComplex_compatible
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    (Ω).Compatible (roundGraphSpatialCompactCentreComplex G φ u T A q) := by
  let B := roundGraphSpatialCompactCentreComplex G φ u T A q
  let C := A.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q)
  have h (v : Fibre) : (e q) (B v) = C ((e q) v) := by
    change (e q) ((e q).symm (C ((e q) v))) = C ((e q) v)
    exact (e q).apply_symm_apply _
  apply SymplecticForm.Compatible.of_tames
  · apply ((Ω).invariant_iff B).2
    intro v w
    rw [← roundGraphSpatialCentreFrame_eval₂ G φ u T q (B v) (B w),
      ← roundGraphSpatialCentreFrame_eval₂ G φ u T q v w, h, h]
    exact A.invariant _ _ _ _
  · intro v hv
    change 0 < (Ω) v (B v)
    rw [← roundGraphSpatialCentreFrame_eval₂ G φ u T q v (B v), h]
    apply A.tame
    intro hz
    apply hv
    exact (e q).injective (hz.trans (map_zero _).symm)

theorem roundGraphSpatialPrincipal_eq_compactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    roundGraphSpatialPrincipal G φ u A.complexStructure ((χ q, (0, 0)), 0) =
      (roundGraphSpatialCompactCentreComplex G φ u T A q).toLinearMap.toContinuousLinearMap := by
  let y := u.map q
  let a := (χ q, (0 : Fibre))
  let L := fiberDerivative F a
  let R := roundGraphSpatialRead G φ u a
  let M := roundGraphSpatialComplex G φ u A.complexStructure a
  let C := A.complexStructure.tangentEndomorphism ((q.2 : ℝ), y)
  have hA : F a = ι y := by
    have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) 0
    simpa only [Function.comp_apply, roundGraphSpatialCompactTube_zero] using h
  have hdom : a ∈ roundGraphSpatialCoefficientDomain G φ u :=
    ⟨roundGraphSpatialFiberDerivative_center_injective G φ u T q,
      hA.symm ▸ sphereProductInclusion_mem_ambientOpen D y⟩
  have hL (v : Fibre) : L v = dι y ((e q) v) :=
    roundGraphSpatialVertical_eq_centreFrame G φ u T q v
  have hE (v : TangentSpace Iₛ y) : R (dι y v) = (e q).symm v := by
    have hv := hL ((e q).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [← hv]
    exact roundGraphSpatialRead_apply G φ u a hdom _
  have hM (v : TangentSpace Iₛ y) : M (dι y v) = dι y (C v) := by
    change roundGraphSpatialComplex G φ u A.complexStructure (χ q, 0) (dι y v) = _
    unfold roundGraphSpatialComplex
    change roundSpatialAmbientStructure D A.complexStructure ((q.2 : ℝ), F a) (dι y v) = _
    rw [hA]
    exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure (q.2 : ℝ) y v
  apply ContinuousLinearMap.ext
  intro v
  change R (M (L v)) = roundGraphSpatialCompactCentreComplex G φ u T A q v
  rw [hL, hM, hE, roundGraphSpatialCompactCentreComplex_apply]

theorem continuous_roundGraphSpatialCompactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) :
    Continuous (roundGraphSpatialCompactCentreComplex G φ u T A) := by
  rw [AlmostComplexStructure.continuous_iff]
  let j : Square → RoundGraphSpatialJetFeatures E × Fibre :=
    fun q ↦ ((χ q, (0, 0)), 0)
  have hj : Continuous j := (((χ).continuous.prodMk continuous_const).prodMk continuous_const)
  obtain ⟨K, r, _, hr, hK, hProd⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hmap : MapsTo j univ
      (roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u) :=
    fun q _ ↦ hProd ⟨hK (mem_range_self q), mem_ball_self hr⟩
  have hc : Continuous (roundGraphSpatialPrincipal G φ u A.complexStructure ∘ j) :=
    continuousOn_univ.1 ((contDiffOn_roundGraphSpatialPrincipal G φ u A.complexStructure).continuousOn.comp
      hj.continuousOn hmap)
  exact hc.congr (fun q ↦ roundGraphSpatialPrincipal_eq_compactCentreComplex G φ u T A q)

/-- The compact principal family has exactly the original finite-strip
coefficient on the closed strip. -/
theorem roundGraphSpatialCompactCentreComplex_pullback
    (A : StripData (I := Iₛ) (sphereProductForm D)) (z : Point) (hz : z ∈ closedStrip) :
    roundGraphSpatialCompactCentreComplex G φ u T A (Q z) =
      roundGraphSpatialCentreComplex G φ u T A z := by
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  exact congrArg (fun t : ℝ ↦
    (A.complexStructure.almostComplexStructureAt (t, u.map (Q z))).transport
      (e (Q z)).symm.toLinearEquiv) ht

end JainFirst.Floer.V4
