module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.NativeInterface.Data
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The genuine compatible principal field in the graph strip frame

The actual complex structure is conjugated by the centre derivative of
the spatial tube. It has the same exact principal matrix as the nonlinear
finite-feature section.
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Z" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "Ω" => StripProductTransport.modelSymplecticForm U
local notation "Q" w => (stripParameter (w : Point).1, chordParameter (w : Point).2)
local notation "ι" => sphereProductInclusion D
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) ι)
local notation "f" => roundGraphSpatialAmbient G φ u
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "e" w => roundGraphSpatialCentreFrame G φ u T (Q w)

include T in
/-- The actual time-dependent structure in the centre rotation frame. -/
def roundGraphSpatialCentreComplex (A : Floer.StripData (I := Iₛ) σ) (w : Point) : AlmostComplexStructure Fibre := by
  let y : P := u.map (Q w)
  let e₀ : Fibre ≃L[ℝ] TangentSpace Iₛ y := e w
  let J₀ : AlmostComplexStructure (TangentSpace Iₛ y) :=
    A.complexStructure.almostComplexStructureAt (w.2, y)
  exact J₀.transport e₀.symm.toLinearEquiv

theorem roundGraphSpatialCentreComplex_apply (A : Floer.StripData (I := Iₛ) σ) (w : Point) (v : Fibre) :
    roundGraphSpatialCentreComplex G φ u T A w v =
      (e w).symm (A.complexStructure.tangentEndomorphism (w.2, u.map (Q w)) ((e w) v)) := by
  rw [roundGraphSpatialCentreComplex, AlmostComplexStructure.transport_apply]
  rfl

/-- Actual principal compatibility with the one exact fixed form of the
global moving frame, for any compatible smooth time-dependent family. -/
theorem roundGraphSpatialCentreComplex_compatible (A : Floer.StripData (I := Iₛ) σ) (w : Point) :
    (Ω).Compatible (roundGraphSpatialCentreComplex G φ u T A w) := by
  let B := roundGraphSpatialCentreComplex G φ u T A w
  let C := A.complexStructure.tangentEndomorphism (w.2, u.map (Q w))
  have h (v : Fibre) : (e w) (B v) = C ((e w) v) := by
    rw [show B v = (e w).symm (C ((e w) v)) from roundGraphSpatialCentreComplex_apply G φ u T A w v,
      ContinuousLinearEquiv.apply_symm_apply]
  apply SymplecticForm.Compatible.of_tames
  · apply ((Ω).invariant_iff B).2
    intro v x
    rw [← roundGraphSpatialCentreFrame_eval₂ G φ u T (Q w) (B v) (B x),
      ← roundGraphSpatialCentreFrame_eval₂ G φ u T (Q w) v x, h, h]
    exact A.invariant _ _ _ _
  · intro v hv
    change 0 < (Ω) v (B v)
    rw [← roundGraphSpatialCentreFrame_eval₂ G φ u T (Q w) v (B v), h]
    apply A.tame
    intro hz
    apply hv
    exact (e w).injective (hz.trans (map_zero _).symm)

private theorem roundGraphSpatialCentreAmbient_eq (w : Point) :
    f (χ w, 0) = ι (u.map (Q w)) := by
  have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T (Q w)) 0
  simpa only [roundGraphSpatialFeatureMap, Function.comp_apply, roundGraphSpatialCompactTube_zero] using h

/-- The actual finite nonlinear coefficient is precisely the compatible
centre connection principal matrix at zero displacement. -/
theorem roundGraphSpatialPrincipal_eq_centreComplex (A : Floer.StripData (I := Iₛ) σ) (w : Point) (hw : w ∈ closedStrip) (b c : Z) :
    roundGraphSpatialPrincipal G φ u A.complexStructure ((χ w, (b, c)), 0) =
      (roundGraphSpatialCentreComplex G φ u T A w).toLinearMap.toContinuousLinearMap := by
  let y := u.map (Q w)
  let a := (χ w, (0 : Fibre))
  let L := fiberDerivative f a
  let R := roundGraphSpatialRead G φ u a
  let M := roundGraphSpatialComplex G φ u A.complexStructure a
  let C := A.complexStructure.tangentEndomorphism (w.2, y)
  have hA : f a = ι y := roundGraphSpatialCentreAmbient_eq G φ u T w
  have hdom : a ∈ roundGraphSpatialCoefficientDomain G φ u :=
    ⟨roundGraphSpatialFiberDerivative_center_injective G φ u T (Q w),
      hA.symm ▸ sphereProductInclusion_mem_ambientOpen D y⟩
  have hL (v : Fibre) : L v = dι y ((e w) v) :=
    roundGraphSpatialVertical_eq_centreFrame G φ u T (Q w) v
  have hE (v : TangentSpace Iₛ y) : R (dι y v) = (e w).symm v := by
    have hv := hL ((e w).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [← hv]
    exact roundGraphSpatialRead_apply G φ u a hdom _
  have hM (v : TangentSpace Iₛ y) : M (dι y v) = dι y (C v) := by
    change roundGraphSpatialComplex G φ u A.complexStructure (χ w, 0) (dι y v) = _
    unfold roundGraphSpatialComplex
    change roundSpatialAmbientStructure D A.complexStructure ((χ w).1, f a) (dι y v) = _
    rw [roundGraphSpatialFeatureMap_time G φ u T hw, hA]
    exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure w.2 y v
  apply ContinuousLinearMap.ext
  intro v
  change R (M (L v)) = roundGraphSpatialCentreComplex G φ u T A w v
  rw [hL, hM, hE, roundGraphSpatialCentreComplex_apply]

/-- The true compatible principal field is smooth on the actual closed strip. -/
theorem contDiffOn_roundGraphSpatialCentrePrincipal (A : Floer.StripData (I := Iₛ) σ) :
    ContDiffOn ℝ ∞
      (fun w : Point ↦ (roundGraphSpatialCentreComplex G φ u T A w).toLinearMap.toContinuousLinearMap)
      closedStrip := by
  let j : Point → RoundGraphSpatialJetFeatures E × Fibre := fun w ↦ ((χ w, (0, 0)), 0)
  have hj : ContDiffOn ℝ ∞ j closedStrip :=
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).prodMk contDiffOn_const).prodMk contDiffOn_const
  obtain ⟨K, r, _, hr, hK, hProd⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hmap : MapsTo j closedStrip
      (roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u) :=
    fun w _ ↦ hProd ⟨hK (mem_range_self (Q w)), mem_ball_self hr⟩
  refine ((contDiffOn_roundGraphSpatialPrincipal G φ u A.complexStructure).comp hj hmap).congr ?_
  intro w hw
  exact (roundGraphSpatialPrincipal_eq_centreComplex G φ u T A w hw 0 0).symm

/-- A single matrix bound holds on the whole strip, from the actual compact
feature image. -/
theorem exists_roundGraphSpatialCentrePrincipal_bound (A : Floer.StripData (I := Iₛ) σ) :
    ∃ C ≥ (0 : ℝ), ∀ w ∈ closedStrip,
      ContinuousLinearMap.opNorm
        (roundGraphSpatialCentreComplex G φ u T A w).toLinearMap.toContinuousLinearMap ≤ C := by
  let j : Square → RoundGraphSpatialJetFeatures E × Fibre :=
    fun q ↦ ((roundGraphSpatialFeatures G φ u T q, (0, 0)), 0)
  have hj : Continuous j :=
    (((roundGraphSpatialFeatures G φ u T).continuous).prodMk continuous_const).prodMk continuous_const
  obtain ⟨K, r, _, hr, hK, hProd⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hmap : MapsTo j univ
      (roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u) :=
    fun q _ ↦ hProd ⟨hK (mem_range_self q), mem_ball_self hr⟩
  have hcont : Continuous (roundGraphSpatialPrincipal G φ u A.complexStructure ∘ j) :=
    continuousOn_univ.1 ((contDiffOn_roundGraphSpatialPrincipal G φ u A.complexStructure).continuousOn.comp
      hj.continuousOn hmap)
  obtain ⟨C, hC⟩ := (isCompact_range hcont).isBounded.exists_norm_le
  refine ⟨max 0 C, le_max_left _ _, fun w hw ↦ ?_⟩
  rw [← roundGraphSpatialPrincipal_eq_centreComplex G φ u T A w hw 0 0]
  exact (hC _ (mem_range_self (Q w))).trans (le_max_right _ _)

end JainFirst.Floer.V4
