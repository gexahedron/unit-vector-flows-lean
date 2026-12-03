module

public import JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification

/-!
# The relative index read by the actual proper-stage closed class

For any two certified Euclidean end models of the original proper-stage
moving planes, the geometric chord midpoint comparisons supply the
unitaries required by the relative index theorem. Undoing the analytic
freezing presents its true signed loop in the aligned original frames.
This theorem does not construct analytic end models for a new datum.
-/

public noncomputable section

open CategoryTheory Complex Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "UGroup" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "side" b:max => mixedStageRelativeEdge b
local notation "midEnd" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "SphereTarget" => (D → UnitSphere)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u v : Strip data input output)

local notation "u₀" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "v₀" => MixedStageCompatibleCoreMap.ofStrip G v
local notation "U₀" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes
local notation "U₁" => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G v) axes

/-- On the measured weighted Euclidean models of the two actual
proper-stage moving-plane strips, the full integer difference is the
native signed determinant Maslov of their actual relative class. The
hypotheses are measured end geometry, smooth decay and Fredholmness,
not any index, degree, or Maslov equality. -/
theorem mixedStageRelativeEuclidean_index_eq_native {n : ℕ}
    (T : StripProductTransport U₀) (S : StripProductTransport U₁)
    (e f : Fibre ≃L[ℝ] H (n + 1))
    (he : ∀ x, e (modelStructure (u := U₀) x) = Complex.I • e x)
    (hf : ∀ x, f (modelStructure (u := U₁) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm U₀ x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = modelSymplecticForm U₁ x y)
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U₀ j) (T.coords j).matrix)
    (hS : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate U₁ j) (S.coords j).matrix)
    (ψ : Bool → PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre) SphereTarget Fibre ∞)
    (hu : ∀ d, U₀ (midEnd d) ∈ (ψ d).source)
    (hv : ∀ d, U₁ (midEnd d) ∈ (ψ d).source)
    (Q : Bool → Bool → Submodule ℝ Fibre)
    (Ω₀ Ω₁ : SymplecticForm (H (n + 1)))
    (hΩ₀ : ∀ x y, (inner ℂ x y).im = Ω₀ x y)
    (hΩ₁ : ∀ x y, (inner ℂ x y).im = Ω₁ x y)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε) :
    let P₀ := fun b s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T b s).map e.toLinearMap
    let P₁ := fun b s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes v₀ S b s).map f.toLinearMap
    let Q₀ := fun d b ↦ (Q d b).map (mixedStageRelativeEndpointModel G axes u T e d (ψ d) (hu d)).toLinearMap
    let Q₁ := fun d b ↦ (Q d b).map (mixedStageRelativeEndpointModel G axes v S f d (ψ d) (hv d)).toLinearMap
    ∀ (_M₀ : StripEuclideanEndModel Ω₀ δ P₀ Q₀) (_M₁ : StripEuclideanEndModel Ω₁ δ P₁ Q₁),
    (∀ d b, Ω₀.IsLagrangian (Q₀ d b)) → (∀ d b, Ω₁.IsLagrangian (Q₁ d b)) →
    (∀ d, Disjoint (Q₁ d false) (Q₁ d true)) →
    (∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q₁ d b) 4).IsInvertible) →
    (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
  intro P₀ P₁ Q₀ Q₁ M₀ M₁ hQLag₀ hQLag₁ hTrans hInv
  obtain ⟨V, hV⟩ := exists_mixedStageRelative_unitaryEnds G axes u v T S e f he hf heω hfω hH
  have hVQ (d b : Bool) : (Q₀ d b).map
      ((UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap =
      Q₁ d b :=
    mixedStageRelativeEndpointModel_map_plane G axes u v T S e f hH d (ψ d) (hu d) (hv d)
      (V d) (hV d) (Q d b)
  obtain ⟨A₀,A₁,F₀,F₁,W₀,W₁,C,R,N₀,N₁,γ,_,_,_,hA₀,hA₁,hIA₀,hIA₁,hAJ₀,hAJ₁,
    hUniform₀,hUniform₁,_,_,hF₀,hF₁,hFP₀,hFP₁,_,_,hTail₀,hTail₁,hCs,hCTail,hγ,hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁
      P₀ P₁ Q₀ Q₁ M₀.lagrangian M₁.lagrangian hQLag₀ hQLag₁ M₀.smoothProjection M₁.smoothProjection
      hTrans M₀.rate_pos M₁.rate_pos M₀.decay M₁.decay V hVQ hδ hδε hInv M₀.fredholm M₁.fredholm
  obtain ⟨E₀,E₁,Γ,_,_,hEP₀,hEP₁,_,_,_,_,hΓ,hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁
      hAJ₀ hAJ₁ M₀.rate_pos M₁.rate_pos hUniform₀ hUniform₁ F₀ F₁
      (fun b ↦ continuous_induced_rng.2 (hF₀ b).continuous)
      (fun b ↦ continuous_induced_rng.2 (hF₁ b).continuous) hFP₀ hFP₁ W₀ W₁ R hTail₀ hTail₁ γ hγ
  obtain ⟨Cbar,_,hCL,hCR⟩ := exists_stripPlateauCompactification C
    (continuous_induced_rng.2 hCs.continuous) (V false) (V true) R (hCTail false) (hCTail true)
  let A (b : Bool) (t : ChordInterval) := (E₀ b t).trans (stripUnitaryComplexFrame (Cbar t))
  have hCB (d : Bool) (x : Fibre) : stripUnitaryComplexFrame (Cbar (side d)) (e x) =
      f (modelComparison T S (midEnd d) (midEnd d) x) := by
    cases d
    · change _ = _ at hCL
      simpa only [mixedStageRelativeEdge, Bool.false_eq_true, ite_false, ← hCL] using hV false x
    · change _ = _ at hCR
      simpa only [mixedStageRelativeEdge, ite_true, ← hCR] using hV true x
  have hA (b : Bool) (s : ℝ) : (realSubspace (Fin (n + 1))).map
      ((A b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P₀ b s).map ((stripUnitaryComplexFrame (Cbar (stripParameter s))).toLinearMap.restrictScalars ℝ) := by
    change (realSubspace (Fin (n + 1))).map
      (((E₀ b (stripParameter s)).trans (stripUnitaryComplexFrame (Cbar (stripParameter s)))).toLinearMap.restrictScalars ℝ) = _
    rw [complexFramePlane_trans, hEP₀]
  have hΓ' (t : ChordInterval) : Γ t = relativeComplexFramePhase A E₁ t :=
    (hΓ t).trans (congrFun (relativeComplexFramePhase_left_axialFrame
      E₀ E₁ (fun a ↦ stripUnitaryComplexFrame (Cbar a))) t).symm
  have hNative := mixedStageRelativeNativeMaslov_eq_euclideanBoundaryDegree G axes u v φ T S e f he hf
    (modelComplexReadout e he) Cbar hCB hH hT hS A E₁ hA hEP₁ Γ hΓ'
  exact hIndex.trans (hDegree.trans hNative.symm)

end JainFirst.Pairwise
