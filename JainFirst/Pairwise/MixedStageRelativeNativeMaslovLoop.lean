module

public import JainFirst.Pairwise.MixedStageRelativeNativeFrame
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.LabelledSquareDenseMaslovEvaluation
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComparison

/-!
# The original proper-stage strips carry the native relative Maslov loop

The actual Hamiltonian chords become constant after straightening, so the
certified physical frame comparisons at one point of each chord hold on
the entire original chord face. The forward Hamiltonian differential is
retained. In the aligned frames the four true boundary phases read exactly
the labelled Thom class, with signs lower-minus-upper for the first strip
and upper-minus-lower for the second strip.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis
open Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "ℱ" => (D → ℂ)
local notation "𝔐" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "edge" d:max => mixedStageRelativeEdge d
local notation "endQ" d:arg t:arg => (edge d, t)
local notation "mid" => stripTransportMidpoint
local notation "Core" => sphereProductComplexTangentCore D

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u v : Strip data input output)

local notation "u₀" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "v₀" => MixedStageCompatibleCoreMap.ofStrip G v
local notation "U" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes
local notation "W" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G v) axes

/-- The selected height datum has the same Hamiltonian as the original.
The whole straightened compact end is the initial point of its true chord. -/
theorem mixedStageRelativeStraightenedEnds
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (d : Bool) (t : ChordInterval) :
    U (endQ d t) = (if d then input else output).val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH u]
  cases d
  · exact chordFlowStraightenedMap_atOutput (sphereProductForm_isSymplectic D).isNondegenerate u t
  · exact chordFlowStraightenedMap_atInput (sphereProductForm_isSymplectic D).isNondegenerate u t

variable
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  (S : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes))
  (e f : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → ℂ))
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := (MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) x) = Complex.I • e x)
  (hf : ∀ x, f (StripProductTransport.modelStructure
    (u := (MixedStageCompatibleCoreMap.ofStrip G v).straightened axes) x) = Complex.I • f x)
  (C : (ChordInterval × ChordInterval) → (Dart E → ℂ) ≃L[ℂ] (Dart E → ℂ))

local notation "Φ" => mixedStageRelativeComplexFrame G axes u₀ T e he
local notation "Ψ" => mixedStageRelativeComplexFrame G axes v₀ S f hf

include T S in
/-- At a common straightened point, the comparison of the two straightened
frames remains the comparison of their full original centre frames. -/
theorem mixedStageRelativeCentreFrame_modelComparison {q : Square} (hq : U q = W q)
    (x : Fibre) :
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes v₀ S q
      (StripProductTransport.modelComparison T S q q x)) =
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u₀ T q x) := by
  rw [mixedStageCompatibleCoreSpatialCentreFrame_apply, mixedStageCompatibleCoreSpatialCentreFrame_apply]
  rw [StripProductTransport.tangentFromModel_modelComparison, ← hq]

include T S e f he hf in
/-- At the same point the comparison of the actual original complex frames
retains the forward flow derivative and agrees in the common ambient core. -/
theorem mixedStageRelativeComplexFrame_modelComparison {q : Square} (hq : U q = W q)
    (x : ℱ) :
    Ψ q (f (StripProductTransport.modelComparison T S q q (e.symm x))) =
      Φ q x := by
  rw [mixedStageRelativeComplexFrame_apply, mixedStageRelativeComplexFrame_apply,
    f.symm_apply_apply]
  have h : u.map q = v.map q := by
    change (MixedStageCompatibleCoreMap.ofStrip G u).map q = (MixedStageCompatibleCoreMap.ofStrip G v).map q
    rw [← (MixedStageCompatibleCoreMap.ofStrip G u).straightened_forward axes q,
      ← (MixedStageCompatibleCoreMap.ofStrip G v).straightened_forward axes q, hq]
  change sphereProductComplexCoordinateFrame D (v.map q)
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes v₀ S q
      (StripProductTransport.modelComparison T S q q (e.symm x))) =
    sphereProductComplexCoordinateFrame D (u.map q)
      (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u₀ T q (e.symm x))
  rw [mixedStageRelativeCentreFrame_modelComparison G axes u v T S hq, h]

include T e he C in
/-- A gauge acts by the inverse on the extending first-strip frame and by
the forward map on its boundary plane in common analytic coordinates. -/
def mixedStageRelativeAlignedFrame (q : Square) : ℱ ≃L[ℂ] ℱ := (C q).symm.trans (Φ q)

include T S e f he hf C in
/-- The two original complex frames in the actual common gauge agree on both
whole Hamiltonian chord faces. No face-agreement hypothesis is added. -/
theorem mixedStageRelativeAlignedFrame_eq_end
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U j) (T.coords j).matrix)
    (hS : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate W j) (S.coords j).matrix)
    (hC : ∀ d (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (StripProductTransport.modelComparison T S
        (endQ d mid) (endQ d mid) x))
    (d : Bool) (t : ChordInterval) :
    mixedStageRelativeAlignedFrame G axes u T e he C (endQ d t) = Ψ (endQ d t) := by
  let q : Square := endQ d t
  let r : Square := endQ d mid
  have hU (t' : ChordInterval) := mixedStageRelativeStraightenedEnds G axes u hH d t'
  have hW (t' : ChordInterval) := mixedStageRelativeStraightenedEnds G axes v hH d t'
  have hX : U q = W q := (hU t).trans (hW t).symm
  have hT' (x : Fibre) := stripProductTransport_tangentFromModel_const_end U T hT d hU t mid x
  have hS' (x : Fibre) := stripProductTransport_tangentFromModel_const_end W S hS d hW t mid x
  have hCmp (x : Fibre) : StripProductTransport.modelComparison T S q q x =
      StripProductTransport.modelComparison T S r r x := by
    apply (S.tangentFromModel q).injective
    calc
      _ = (T.tangentFromModel q x : Fibre) :=
        StripProductTransport.tangentFromModel_modelComparison T S q q x
      _ = (T.tangentFromModel r x : Fibre) := hT' x
      _ = (S.tangentFromModel r (StripProductTransport.modelComparison T S r r x) : Fibre) :=
        (StripProductTransport.tangentFromModel_modelComparison T S r r x).symm
      _ = _ := (hS' _).symm
  apply ContinuousLinearEquiv.ext
  funext x
  let y : ℱ := (C q).symm x
  change Φ q y = Ψ q x
  have hh := mixedStageRelativeComplexFrame_modelComparison G axes u v T S e f he hf hX y
  have hread : f (StripProductTransport.modelComparison T S q q (e.symm y)) = x := by
    calc
      _ = f (StripProductTransport.modelComparison T S r r (e.symm y)) := congrArg f (hCmp _)
      _ = C q (e (e.symm y)) := (hC d t (e.symm y)).symm
      _ = x := (congrArg (C q) (e.apply_symm_apply y)).trans ((C q).apply_symm_apply x)
  rw [hread] at hh
  exact hh.symm


variable [Fintype V] [DecidableEq E] (φ : ∀ v, Fin 3 ≃ G.Incident v)

include T S e f he hf C φ in
/-- The four real-form phase paths of this actual proper-stage pair read its
canonical closed native Maslov number. Inputs are the certified strip
transports, their genuine common endpoint comparisons, and the actual
boundary frame planes. Neither an index identity nor any Maslov equality
is an input. -/
theorem mixedStageRelativeNativeMaslov_eq_boundaryDegree
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U j) (T.coords j).matrix)
    (hS : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate W j) (S.coords j).matrix)
    (hC : ∀ d (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (StripProductTransport.modelComparison T S
        (endQ d mid) (endQ d mid) x))
    (hCi : Continuous (fun z : Square × ℱ ↦ (C z.1).symm z.2))
    (E₀ E₁ : Bool → ChordInterval → ℱ ≃L[ℂ] ℱ)
    (hE₀ : ∀ d s, (sphereProductComplexRealReference D).map
      ((E₀ d (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      ((mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T d s).map e.toLinearMap).map
        ((C (stripParameter s, edge d)).toLinearMap.restrictScalars ℝ))
    (hE₁ : ∀ d s, (sphereProductComplexRealReference D).map
      ((E₁ d (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (mixedStageCompatibleCoreSpatialPlanes G φ axes v₀ S d s).map f.toLinearMap)
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) :
    mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) =
      Circle.degree Γ := by
  let F₀ := mixedStageRelativeAlignedFrame G axes u T e he C
  have hΦ := continuous_mixedStageRelativeComplexFrame_totalSpace G φ axes u₀ T e he
  have hΨ := continuous_mixedStageRelativeComplexFrame_totalSpace G φ axes v₀ S f hf
  have hF : Continuous (fun z : Square × ℱ ↦
      (⟨u.map z.1, F₀ z.1 z.2⟩ : (sphereProductComplexTangentCore D).TotalSpace)) :=
    hΦ.comp (continuous_fst.prodMk hCi)
  have hface (d : Bool) (t : ChordInterval) : u.map (endQ d t) = v.map (endQ d t) := by
    cases d
    · exact (u.atOutput t).trans (v.atOutput t).symm
    · exact (u.atInput t).trans (v.atInput t).symm
  have hdf (d : Bool) (t : ChordInterval) :
      squaredDeterminantFrame Core u.map F₀ hF (endQ d t) =
        squaredDeterminantFrame Core v.map Ψ hΨ (endQ d t) := by
    have hh := mixedStageRelativeAlignedFrame_eq_end G axes u v T S e f he hf C hH hT hS hC d t
    apply TotalSpace.ext (hface d t)
    apply heq_of_eq
    change (LinearMap.det (F₀ (endQ d t)).toLinearMap) ^ 2 =
      (LinearMap.det (Ψ (endQ d t)).toLinearMap) ^ 2
    rw [show F₀ (endQ d t) = Ψ (endQ d t) from hh]
  have hp₀ (d : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference D).map
        ((E₀ d (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((F₀ (stripParameter s, edge d)).toLinearMap.restrictScalars ℝ) =
      mixedStageComplexTangentPlane G φ (if d then some stage else none)
        ⟨u.map (stripParameter s, edge d), mixedStageRelativeSupport G u₀ d (stripParameter s)⟩ := by
    let q : Square := (stripParameter s, edge d)
    have hcomp : ((F₀ q).toLinearMap.restrictScalars ℝ).comp
        ((C q).toLinearMap.restrictScalars ℝ) = (Φ q).toLinearMap.restrictScalars ℝ := by
      apply LinearMap.ext
      intro x
      change Φ q ((C q).symm (C q x)) = Φ q x
      rw [(C q).symm_apply_apply]
    rw [hE₀, ← Submodule.map_comp, hcomp]
    exact mixedStageRelativeComplexFrame_map_plane G φ axes u₀ T e he d s
  have hp₁ (d : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference D).map
        ((E₁ d (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((Ψ (stripParameter s, edge d)).toLinearMap.restrictScalars ℝ) =
      mixedStageComplexTangentPlane G φ (if d then some stage else none)
        ⟨v.map (stripParameter s, edge d), mixedStageRelativeSupport G v₀ d (stripParameter s)⟩ := by
    rw [hE₁]
    exact mixedStageRelativeComplexFrame_map_plane G φ axes v₀ S f hf d s
  exact closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    (X := TopCat.of 𝔐) (ι := Option (Finset E))
    Core (mixedStageLabels G) (mixedStageDeterminantSquareSection G φ)
    (mixedStageComplexTangentPlane G φ) (mixedStageComplexTangentPlane_isComplexRealForm G φ)
    (sphereProductComplexRealReference_isComplexRealForm D)
    (mixedStageDeterminantSquareSection_ray G φ) (continuous_mixedStageDeterminantSquareSection G φ)
    (mixedStageDeterminantSquareSection_ne_zero G φ)
    stripParameter denseRange_stripParameter none (some stage)
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper (hface false) (hface true) F₀ Ψ hF hΨ
    (hdf false) (hdf true) E₀ E₁ Γ hΓ (hp₀ false) (hp₀ true) (hp₁ false) (hp₁ true)

end JainFirst.Pairwise
