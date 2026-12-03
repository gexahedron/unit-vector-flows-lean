module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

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

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Ω" => StripProductTransport.modelSymplecticForm
  (u.straightened axes)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "χ" => mixedStageCompatibleCoreSpatialFeatures G axes u T
local notation "e" q => mixedStageCompatibleCoreSpatialCentreFrame G axes u T q
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)

/-- The actual complex structure in the original frame, including the
two compactified chord ends. -/
def mixedStageCompatibleCoreSpatialCompactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    AlmostComplexStructure Fibre :=
  (A.complexStructure.almostComplexStructureAt ((q.2 : ℝ), u.map q)).transport
    (e q).symm.toLinearEquiv

theorem mixedStageCompatibleCoreSpatialCompactCentreComplex_apply
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) (v : Fibre) :
    mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q v =
      (e q).symm (A.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q) ((e q) v)) := by
  rw [mixedStageCompatibleCoreSpatialCompactCentreComplex, AlmostComplexStructure.transport_apply]
  rfl

theorem mixedStageCompatibleCoreSpatialCompactCentreComplex_compatible
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    (Ω).Compatible (mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q) := by
  let B := mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q
  let C := A.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q)
  have h (v : Fibre) : (e q) (B v) = C ((e q) v) := by
    change (e q) ((e q).symm (C ((e q) v))) = C ((e q) v)
    exact (e q).apply_symm_apply _
  apply SymplecticForm.Compatible.of_tames
  · apply ((Ω).invariant_iff B).2
    intro v w
    rw [← mixedStageCompatibleCoreSpatialCentreFrame_eval₂ G axes u T q (B v) (B w),
      ← mixedStageCompatibleCoreSpatialCentreFrame_eval₂ G axes u T q v w, h, h]
    exact A.invariant _ _ _ _
  · intro v hv
    change 0 < (Ω) v (B v)
    rw [← mixedStageCompatibleCoreSpatialCentreFrame_eval₂ G axes u T q v (B v), h]
    apply A.tame
    intro hz
    apply hv
    exact (e q).injective (hz.trans (map_zero _).symm)

theorem mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) :
    mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure ((χ q, (0, 0)), 0) =
      (mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q).toLinearMap.toContinuousLinearMap := by
  let y := u.map q
  let a := (χ q, (0 : Fibre))
  let L := fiberDerivative F a
  let R := mixedStageCompatibleCoreSpatialRead G φ axes u a
  let M := mixedStageCompatibleCoreSpatialComplex G φ axes u A.complexStructure a
  let C := A.complexStructure.tangentEndomorphism ((q.2 : ℝ), y)
  have hA : F a = ι y := by
    have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes u T q) 0
    simpa only [Function.comp_apply, mixedStageCompatibleCoreSpatialCompactTube_zero] using h
  have hdom : a ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u :=
    ⟨mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ axes u T q,
      hA.symm ▸ sphereProductInclusion_mem_ambientOpen D y⟩
  have hL (v : Fibre) : L v = dι y ((e q) v) :=
    mixedStageCompatibleCoreSpatialVertical_eq_centreFrame G φ axes u T q v
  have hE (v : TangentSpace Iₛ y) : R (dι y v) = (e q).symm v := by
    have hv := hL ((e q).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [← hv]
    exact mixedStageCompatibleCoreSpatialRead_apply G φ axes u a hdom _
  have hM (v : TangentSpace Iₛ y) : M (dι y v) = dι y (C v) := by
    change mixedStageCompatibleCoreSpatialComplex G φ axes u A.complexStructure (χ q, 0) (dι y v) = _
    unfold mixedStageCompatibleCoreSpatialComplex
    change roundSpatialAmbientStructure D A.complexStructure ((q.2 : ℝ), F a) (dι y v) = _
    rw [hA]
    exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure (q.2 : ℝ) y v
  apply ContinuousLinearMap.ext
  intro v
  change R (M (L v)) = mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q v
  rw [hL, hM, hE, mixedStageCompatibleCoreSpatialCompactCentreComplex_apply]

theorem mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square)
    (l r : RoundGraphSpatialFeature E) :
    mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure ((χ q, (l, r)), 0) =
      (mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q).toLinearMap.toContinuousLinearMap :=
  mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex G φ axes u T A q

include φ in
theorem continuous_mixedStageCompatibleCoreSpatialCompactCentreComplex
    (A : StripData (I := Iₛ) (sphereProductForm D)) :
    Continuous (mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A) := by
  rw [AlmostComplexStructure.continuous_iff]
  let j : Square → RoundGraphSpatialJetFeatures E × Fibre :=
    fun q ↦ ((χ q, (0, 0)), 0)
  have hj : Continuous j := (((χ).continuous.prodMk continuous_const).prodMk continuous_const)
  obtain ⟨K, r, _, hr, hK, hProd⟩ := exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u T
  have hmap : MapsTo j univ
      (roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :=
    fun q _ ↦ hProd ⟨hK (mem_range_self q), mem_ball_self hr⟩
  have hc : Continuous (mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure ∘ j) :=
    continuousOn_univ.1 ((contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure).continuousOn.comp
      hj.continuousOn hmap)
  exact hc.congr (fun q ↦ mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex G φ axes u T A q)


local notation "J₀" => potentialProductStructure D
local notation "base" => (u.straightened axes) (stripTransportMidpoint, stripTransportMidpoint)

/-- The reference is the round structure in the very same finite model. -/
def mixedStageCompatibleCoreSpatialReferenceComplex : AlmostComplexStructure Fibre :=
  ((J₀).almostComplexStructureAt base).transport (tangentSpaceCastModel Iₛ base).toLinearEquiv

theorem mixedStageCompatibleCoreSpatialReferenceComplex_compatible :
    (Ω).Compatible (mixedStageCompatibleCoreSpatialReferenceComplex G axes u) :=
  ((Native.Slice.Block.productStructure_compatible D).compatibleAt base).transport
    (tangentSpaceCastModel Iₛ base).toLinearEquiv

theorem mixedStageCompatibleCoreSpatialReferenceComplex_matrix :
    (mixedStageCompatibleCoreSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap =
      StripProductTransport.modelStructure (u := u.straightened axes) := by
  apply ContinuousLinearMap.ext
  intro v
  change mixedStageCompatibleCoreSpatialReferenceComplex G axes u v =
    StripProductTransport.modelStructure (u := u.straightened axes) v
  rw [mixedStageCompatibleCoreSpatialReferenceComplex, AlmostComplexStructure.transport_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rfl

/-- At every point where the actual datum equals the round structure, the
true principal in the original nonlinear section coordinates is round. -/
theorem mixedStageCompatibleCoreSpatialCompactCentreComplex_of_round
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square)
    (hRound : A.complexStructure.tangentEndomorphism ((q.2 : ℝ), u.map q) =
      (J₀).toEndomorphism (u.map q)) :
    mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q =
      mixedStageCompatibleCoreSpatialReferenceComplex G axes u := by
  apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
  apply ContinuousLinearMap.ext
  intro v
  change mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q v =
    (mixedStageCompatibleCoreSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap v
  rw [mixedStageCompatibleCoreSpatialCompactCentreComplex_apply, hRound,
    mixedStageCompatibleCoreSpatialReferenceComplex_matrix]
  rw [← mixedStageCompatibleCoreSpatialCentreFrame_intertwines_round G axes u T q,
    (e q).symm_apply_apply]

include φ in
/-- Pulling the compact principal back to the finite closed strip is
smooth, with its exact fibre matrix in the nonlinear coefficients. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialCompactPrincipal_pullback
    (A : StripData (I := Iₛ) (sphereProductForm D)) :
    ContDiffOn ℝ ∞ (fun w : Point ↦
      (mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A (Q w)).toLinearMap.toContinuousLinearMap)
      closedStrip := by
  let j : Point → RoundGraphSpatialJetFeatures E × Fibre :=
    fun w ↦ ((mixedStageCompatibleCoreSpatialFeatureMap G axes u T w, (0, 0)), 0)
  have hj : ContDiffOn ℝ ∞ j closedStrip :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes u T).prodMk contDiffOn_const).prodMk
      contDiffOn_const
  obtain ⟨K, r, _, hr, hK, hProd⟩ := exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u T
  have hm : MapsTo j closedStrip
      (roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :=
    fun w _ ↦ hProd ⟨hK (mem_range_self (Q w)), mem_ball_self hr⟩
  refine ((contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure).comp hj hm).congr ?_
  intro w _
  exact (mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex G φ axes u T A (Q w)).symm

end JainFirst.Pairwise
