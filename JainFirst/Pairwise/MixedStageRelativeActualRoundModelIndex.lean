module

public import JainFirst.Pairwise.MixedStageRelativeClosedClassIndex
public import JainFirst.Pairwise.MixedStageEuclideanBoundary
import all JainFirst.Pairwise.MixedStageSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageEndProjectors
import all JainFirst.Pairwise.MixedStageRelativeEndpointPlanes

/-!
# The proper-stage signed integer on the selected actual weighted sections

The selected transverse height end data already provide common native end
charts. The signed determinant theorem uses the identical physical trace
planes and the identical inverse chart derivatives, not a second choice
of end planes or a parity formula. Transport through the actual nonlinear
chart derivatives gives the relative integer and the two labelled disc
contributions for the selected round proper-stage datum.
-/

public noncomputable section

open CategoryTheory Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
set_option synthInstance.maxHeartbeats 190000

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hfGeom" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "A" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (A axes) stage
local notation "L" => graphBranes G φ Floer.V2.Label.vertex
local notation "midEnd" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "D'" axes:max u:max T:max δ:max =>
  (stripConstantPrincipal
    (LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap (mixedStageSpatialReferenceComplex G axes u)))
    δ (mixedStageSpatialPlanes G φ axes u T) 4)

local instance mixedStageRelativeActualRoundModelExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The selected round-data boundary space is exactly the compatible-core
construction on its actual map (including the forward height derivative). -/
theorem mixedStageRelative_actualRoundPlanes_eq (axes : Dt → Vec3)
    {stage : Finset E} {i o : Ch axes stage} (u : Strip (A axes) i o)
    (T : StripProductTransport (chordFlowStraightenedMap hfGeom u)) (b : Bool) (s : ℝ) :
    mixedStageSpatialPlanes G φ axes u T b s =
      mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T b s := by
  cases b <;> rfl

/-- The round-principal comparison on the original proper-stage trace, at
one common weight interval before either of the two strips is chosen. -/
theorem exists_mixedStageRelative_actualRoundModelIndex_eq_native [Nonempty Dt] (axes : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (A axes) hfGeom (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (A axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (Ch axes stage)) :
    ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage) (u v : Strip (A axes) i o)
      (T : StripProductTransport (chordFlowStraightenedMap hfGeom u))
      (S : StripProductTransport (chordFlowStraightenedMap hfGeom v)),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (chordFlowStraightenedMap hfGeom u) d)
          (T.coords d).matrix) →
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (chordFlowStraightenedMap hfGeom v) d)
          (S.coords d).matrix) →
        ∀ δ : ℝ, 0 ≤ δ → δ < ε → (D' axes u T δ).IsFredholm → (D' axes v S δ).IsFredholm →
          (D' axes u T δ).index - (D' axes v S δ).index =
            mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
  obtain ⟨ε, hε, κ, hκ, hData⟩ := exists_mixedStage_uniform_euclidean_boundaryData G φ axes hnd hfinite
  refine ⟨ε, hε, fun stage i o u v T S hT hS δ hδ hδε hFu hFv ↦ ?_⟩
  obtain ⟨c, ψ, hModel⟩ := hData stage i o
  obtain ⟨n,e,Q,M,hn,he,heΩ,hQ,hM,_,hΩ,hComp,hLag,hQLag,hProj,hTrans,hInv,hC1⟩ := hModel u T hT
  obtain ⟨m,f,Q',M',hm,hf,hfΩ,hQ',hM',_,hΩ',hComp',hLag',hQLag',hProj',hTrans',hInv',hC1'⟩ := hModel v S hS
  have hmn : m = n := by omega
  subst m
  choose hu hMu using hM
  choose hv hMv using hM'
  let q (d j : Bool) := (c d).planes j 0
  let Ω := (modelSymplecticForm (chordFlowStraightenedMap hfGeom u)).transport e.toLinearEquiv
  let Ω' := (modelSymplecticForm (chordFlowStraightenedMap hfGeom v)).transport f.toLinearEquiv
  let Jr (w : Strip (A axes) i o) := (mixedStageSpatialReferenceComplex G axes w).toLinearMap.toContinuousLinearMap
  let Je := stripEuclideanPrincipal (n + 1)
  let P₀ := fun b s ↦ (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap
  let P₁ := fun b s ↦ (mixedStageSpatialPlanes G φ axes v S b s).map f.toLinearMap
  have hiso₀ := stripConstantPrincipal_properties_of_constantFibreEquiv e (Jr u) Je he δ
    (mixedStageSpatialPlanes G φ axes u T) 4
  have hiso₁ := stripConstantPrincipal_properties_of_constantFibreEquiv f (Jr v) Je hf δ
    (mixedStageSpatialPlanes G φ axes v S) 4
  have hModel₀ : StripEuclideanEndModel Ω δ P₀ Q := ⟨hLag, hProj, κ, hκ, hC1, hiso₀.1.mp hFu⟩
  have hModel₁ : StripEuclideanEndModel Ω' δ P₁ Q' := ⟨hLag', hProj', κ, hκ, hC1', hiso₁.1.mp hFv⟩
  have heJ (x : Fibre) : e (modelStructure (u := (MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) x) =
      Complex.I • e x := by
    change e (modelStructure (u := chordFlowStraightenedMap hfGeom u) x) = _
    rw [← mixedStageSpatialReferenceComplex_matrix G axes u]
    exact (he x).trans (AlmostComplexStructure.ofComplexModule_apply _)
  have hfJ (x : Fibre) : f (modelStructure (u := (MixedStageCompatibleCoreMap.ofStrip G v).straightened axes) x) =
      Complex.I • f x := by
    change f (modelStructure (u := chordFlowStraightenedMap hfGeom v) x) = _
    rw [← mixedStageSpatialReferenceComplex_matrix G axes v]
    exact (hf x).trans (AlmostComplexStructure.ofComplexModule_apply _)
  have hQnu : Q = fun d j ↦ (q d j).map (mixedStageRelativeEndpointModel G axes u T e d (ψ d) (hu d)).toLinearMap := by
    funext d j
    rw [hQ d j, hMu d]
    rfl
  have hQnv : Q' = fun d j ↦ (q d j).map (mixedStageRelativeEndpointModel G axes v S f d (ψ d) (hv d)).toLinearMap := by
    funext d j
    rw [hQ' d j, hMv d]
    rfl
  let Pn₀ := fun b s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T b s).map e.toLinearMap
  let Pn₁ := fun b s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G v) S b s).map f.toLinearMap
  let Qn₀ := fun d j ↦ (q d j).map (mixedStageRelativeEndpointModel G axes u T e d (ψ d) (hu d)).toLinearMap
  let Qn₁ := fun d j ↦ (q d j).map (mixedStageRelativeEndpointModel G axes v S f d (ψ d) (hv d)).toLinearMap
  have hPu : Pn₀ = P₀ := by
    funext b s
    exact congrArg (fun Sₗ : Submodule ℝ Fibre ↦ Sₗ.map e.toLinearMap)
      (mixedStageRelative_actualRoundPlanes_eq G φ axes u T b s).symm
  have hPv : Pn₁ = P₁ := by
    funext b s
    exact congrArg (fun Sₗ : Submodule ℝ Fibre ↦ Sₗ.map f.toLinearMap)
      (mixedStageRelative_actualRoundPlanes_eq G φ axes v S b s).symm
  subst Q
  subst Q'
  have hModN₀ : StripEuclideanEndModel Ω δ Pn₀ Qn₀ := by
    exact Eq.mp (congrArg (fun p ↦ StripEuclideanEndModel Ω δ p Qn₀) hPu.symm) hModel₀
  have hModN₁ : StripEuclideanEndModel Ω' δ Pn₁ Qn₁ := by
    exact Eq.mp (congrArg (fun p ↦ StripEuclideanEndModel Ω' δ p Qn₁) hPv.symm) hModel₁
  have hSigned := mixedStageRelativeEuclidean_index_eq_native G φ axes u v T S e f heJ hfJ heΩ hfΩ
    rfl hT hS ψ hu hv q Ω Ω' hΩ hΩ' hComp hComp' hδ hδε hModN₀ hModN₁ hQLag hQLag' hTrans' hInv'
  have hi₀ : (stripConstantPrincipal Je δ Pn₀ 4).index = (D' axes u T δ).index :=
    (congrArg (fun p ↦ (stripConstantPrincipal Je δ p 4).index) hPu).trans hiso₀.2.1
  have hi₁ : (stripConstantPrincipal Je δ Pn₁ 4).index = (D' axes v S δ).index :=
    (congrArg (fun p ↦ (stripConstantPrincipal Je δ p 4).index) hPv).trans hiso₁.2.1
  exact (congrArg₂ (fun x y : ℤ ↦ x - y) hi₀ hi₁).symm.trans hSigned

end JainFirst.Pairwise
