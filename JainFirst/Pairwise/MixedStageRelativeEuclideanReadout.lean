module

public import JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop
public import JainFirst.Floer.V4.PairExistence.StripProductCommonComplexFrames
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComparison
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames

/-!
# Native proper-stage Maslov in the operator's Euclidean frame

The actual common-point transports produce two unitary comparisons in the
operator coordinates. A compact axial unitary family with those endpoint
values aligns the original nonlinear-strip tangent frames. A fixed complex
model change and the reference real form do not change the signed degree.
-/

public noncomputable section

open Bundle Complex Manifold Matrix Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E) (axes : Dart E → Vec3)
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ComplexFibre" => (D → ℂ)
local notation "side" b:max => mixedStageRelativeEdge b
local notation "midEnd" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "UGroup" n:max => Matrix.unitaryGroup (Fin n) ℂ

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u v : Strip data input output)

local notation "u₀" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "v₀" => MixedStageCompatibleCoreMap.ofStrip G v
local notation "U₀" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes
local notation "U₁" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G v) axes

/-- The two compactified common-chord changes are actual unitary maps
in the two analytic Euclidean models. No identification of ends is assumed. -/
theorem exists_mixedStageRelative_unitaryEnds {n : ℕ}
    (T : StripProductTransport U₀) (S : StripProductTransport U₁)
    (e f : Fibre ≃L[ℝ] H n)
    (he : ∀ x, e (StripProductTransport.modelStructure (u := U₀) x) = Complex.I • e x)
    (hf : ∀ x, f (StripProductTransport.modelStructure (u := U₁) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm U₀ x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = StripProductTransport.modelSymplecticForm U₁ x y)
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∃ B : Bool → UGroup n, ∀ d (x : Fibre),
      stripUnitaryComplexFrame (B d) (e x) =
        f (StripProductTransport.modelComparison T S (midEnd d) (midEnd d) x) := by
  have hp (d : Bool) : U₀ (midEnd d) = U₁ (midEnd d) :=
    (mixedStageRelativeStraightenedEnds G axes u hH d _).trans
      (mixedStageRelativeStraightenedEnds G axes v hH d _).symm
  choose B hB using fun d ↦ StripProductTransport.exists_unitary_modelComparison T S e f he hf
    heω hfω (hp d)
  exact ⟨B,hB⟩

variable [Fintype V] [DecidableEq E] (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The degree measured in the actual Euclidean boundary models is the
signed native determinant Maslov, retaining the common axial alignment. -/
theorem mixedStageRelativeNativeMaslov_eq_euclideanBoundaryDegree {n : ℕ}
    (T : StripProductTransport U₀) (S : StripProductTransport U₁)
    (e f : Fibre ≃L[ℝ] H n)
    (he : ∀ x, e (StripProductTransport.modelStructure (u := U₀) x) = Complex.I • e x)
    (hf : ∀ x, f (StripProductTransport.modelStructure (u := U₁) x) = Complex.I • f x)
    (a : H n ≃L[ℂ] ComplexFibre)
    (B : C(ChordInterval, UGroup n))
    (hB : ∀ d (x : Fibre), stripUnitaryComplexFrame (B (side d)) (e x) =
      f (StripProductTransport.modelComparison T S (midEnd d) (midEnd d) x))
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U₀ j) (T.coords j).matrix)
    (hS : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U₁ j) (S.coords j).matrix)
    (A₀ A₁ : Bool → ChordInterval → H n ≃L[ℂ] H n)
    (hA₀ : ∀ b s, (realSubspace (Fin n)).map
      ((A₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      ((mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T b s).map e.toLinearMap).map
        ((stripUnitaryComplexFrame (B (stripParameter s))).toLinearMap.restrictScalars ℝ))
    (hA₁ : ∀ b s, (realSubspace (Fin n)).map
      ((A₁ b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (mixedStageCompatibleCoreSpatialPlanes G φ axes v₀ S b s).map f.toLinearMap)
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase A₀ A₁ t) :
    mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) =
      Circle.degree Γ := by
  let e' := e.trans (realComplexReadout a)
  let f' := f.trans (realComplexReadout a)
  let C (q : Square) := stripUnitaryComplexFrame (B q.1)
  let C' (q : Square) := complexFrameConjugate a (C q)
  have hc : Continuous (fun q : Square ↦ (C q : H n →L[ℂ] H n)) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp B.continuous).comp continuous_fst
  have hc' : Continuous (fun q : Square ↦ (C' q : ComplexFibre →L[ℂ] ComplexFibre)) :=
    continuous_complexFrameConjugate a C hc
  have hCi : Continuous (fun z : Square × ComplexFibre ↦ (C' z.1).symm z.2) :=
    ((continuous_stripComplexFrame_symm C' hc').comp continuous_fst).clm_apply continuous_snd
  have hC (d : Bool) (t : ChordInterval) (x : Fibre) :
      C' (side d, t) (e' x) = f' (StripProductTransport.modelComparison T S (midEnd d) (midEnd d) x) := by
    change a (C (side d, t) (a.symm (a (e x)))) =
      a (f (StripProductTransport.modelComparison T S (midEnd d) (midEnd d) x))
    rw [a.symm_apply_apply]
    exact congrArg a (hB d x)
  let L := (realSubspace (Fin n)).map (a.toLinearMap.restrictScalars ℝ)
  have hL : IsComplexRealForm L :=
    isComplexRealForm_map_modelEquiv a isMaximalTotallyReal_realSubspace
  let F₀ (b : Bool) (t : ChordInterval) := complexFrameConjugate a (A₀ b t)
  let F₁ (b : Bool) (t : ChordInterval) := complexFrameConjugate a (A₁ b t)
  obtain ⟨E₀, E₁, hE₀, hE₁, hPhase⟩ := exists_sameReference_complexBoundaryFrames
    (sphereProductComplexRealReference_isComplexRealForm D) hL F₀ F₁
  have heMap (P : Submodule ℝ Fibre) :
      (P.map e.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) = P.map e'.toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
  have hfMap (P : Submodule ℝ Fibre) :
      (P.map f.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) = P.map f'.toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
  apply mixedStageRelativeNativeMaslov_eq_boundaryDegree G axes u v T S e' f'
    (modelCoordinates_readout_intertwines e he a) (modelCoordinates_readout_intertwines f hf a)
    C' φ hH hT hS hC hCi E₀ E₁
  · intro j s
    rw [hE₀, complexFrameConjugate_plane, hA₀]
    let q : Square := (stripParameter s, side j)
    change (((mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T j s).map e.toLinearMap).map
        ((C q).toLinearMap.restrictScalars ℝ)).map (a.toLinearMap.restrictScalars ℝ) = _
    rw [← complexFrameConjugate_plane a (C q), heMap]
  · intro j s
    rw [hE₁, complexFrameConjugate_plane, hA₁, hfMap]
  · intro t
    exact (hΓ t).trans ((congrFun (relativeComplexFramePhase_conjugate a A₀ A₁) t).symm.trans
      (hPhase t).symm)

end JainFirst.Pairwise
