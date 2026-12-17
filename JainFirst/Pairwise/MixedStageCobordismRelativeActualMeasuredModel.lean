module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual
public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds

/-!
# The measured end-model record of the original fixed-boundary round operator

The exact native weighted trace and actual finite chord planes admit the
orthogonal projector data of the Euclidean strip model. The fixed measuring
map gives a genuine conjugacy on the completed domain and equation target;
Fredholmness and the integer index refer to the unchanged physical round
operator. No additional analytical end-model assumption is needed.
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 175000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

local instance mixedStageCobordismRelativeActualMeasuredModelExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {u : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)

/-- The measured moving-boundary model is a consequence of the actual
fixed-side geometry and of Fredholmness of the same original round
operator. It has exactly that operator's integer index. -/
theorem exists_mixedStageCobordismRelativeActualMeasuredModel {n : ℕ}
    (e : (Rₘ D) ≃L[ℝ] H (n + 1)) (Ω : SymplecticForm (H (n + 1)))
    {σ : SmoothTwoForm (Iₘ D) (Xₘ D)} (hσ : σ.IsNondegenerate)
    (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hω : ∀ (q : Square) x y, (inner ℂ (e x) (e y)).im = σ.eval₂ (u q) (F.frame q x) (F.frame q y))
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Pt) (Iₘ D) ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ b t, u (side b,t) = u (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u) (u (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|)))
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u (side b,mid))
    (J : (Rₘ D) →L[ℝ] (Rₘ D)) (hJ : ∀ x, e (J x) = stripEuclideanPrincipal (n + 1) (e x))
    (δ : ℝ) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
    let P' := mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F e h₀ h₁
    let Q' := mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F e p₀ p₁
    (stripConstantPrincipal J δ P 4).IsFredholm →
      Nonempty (StripEuclideanEndModel Ω δ P' Q') ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P' 4).index =
        (stripConstantPrincipal J δ P 4).index := by
  intro P P' Q' hFred
  obtain ⟨hC₀,hEnd₀⟩ := exists_mixedStageCobordismRelativeActualMeasuredProjectionTail
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ u F chordStart h₀ hu hr hFace hRead hF e p₀ hp₀
  obtain ⟨hC₁,hEnd₁⟩ := exists_mixedStageCobordismRelativeActualMeasuredProjectionTail
    (cobordismFixedBoundary_fullAmbientInclusion D) j₁ u F chordFinish h₁ hu hr hFace hRead hF e p₁ hp₁
  have hSmooth (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P' b s).starProjection) := by
    cases b
    · exact hC₀
    · exact hC₁
  have hTail (b d : Bool) : ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P' b s).starProjection - (Q' d b).starProjection‖ +
        ‖deriv (fun z ↦ (P' b z).starProjection) s‖ ≤ C * Real.exp (-r * |s|) := by
    cases b
    · obtain ⟨C,hC,h⟩ := hEnd₀ d
      exact ⟨C,hC.le,h⟩
    · obtain ⟨C,hC,h⟩ := hEnd₁ d
      exact ⟨C,hC.le,h⟩
  have hL (b : Bool) (s : ℝ) : Ω.IsLagrangian (P' b s) :=
    mixedStageCobordismRelativeMeasuredTracePlanes_isLagrangian D F e Ω hσ hΩ hω j₀ j₁ hL₀ hL₁ h₀ h₁ b s
  have hIso := stripConstantPrincipal_properties_of_constantFibreEquiv e J (stripEuclideanPrincipal (n + 1)) hJ δ P 4
  exact ⟨⟨⟨hL,hSmooth,r,hr,hTail,hIso.1.mp hFred⟩⟩, hIso.2.1⟩

end JainFirst.Pairwise
