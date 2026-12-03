module

public import JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop
public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum

/-!
# The boundary loop of the actual fixed zero-H cobordism

Use the literal lower graph times moved brane and trace times remaining
brane, choose their actual native determinant sections, and keep the
certified physical centre-frame witnesses. The loop's degree is the sum
of the native Maslov integers of the two ordinary relative classes.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 190000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Rest" => (D → UnitSphere)
local notation "Pair" => UnitSphere × UnitSphere
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᵣ" => (sphereProductModel D)
local notation "Iₘ" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ) Iᵣ)
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "nativeForm" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "Ref" => mixedStageCobordismRelativeReference D

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (p₀ : SmoothEmbedding I₀ (ModelWithCorners.prod Iₚ (sphereProductModel D)) ∞
    N₀ (Pair × (D → UnitSphere)))
  (p₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local notation "Lower" => cobordismFixedBoundaryLower profile (range p₀)
local notation "Upper" => cobordismFixedBoundaryUpper hR (range p₁)
local notation "Labels" => stripLabels Lower Upper
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance mixedStageCobordismRelativeActualLoopTraceChartedSpaceInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance mixedStageCobordismRelativeActualLoopTraceManifoldInst : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {data : JainFirst.Floer.StripData (nativeLiftedCollarForm.prod (sphereProductForm D))}
  {input output : HamiltonianChord data (cobordismFixedBoundaryLower profile (range p₀))
    (cobordismFixedBoundaryUpper hR (range p₁))}
  (u v : Strip data input output)

local notation "j₀" => cobordismFixedBoundaryLowerEmbedding hprofile p₀
local notation "j₁" => cobordismFixedBoundaryUpperEmbedding hR p₁
local notation "h₀" => cobordismFixedBoundaryLowerEmbedding_range hprofile p₀
local notation "h₁" => cobordismFixedBoundaryUpperEmbedding_range hR p₁
local notation "a" d:max => (Subtype.val (ite (d = true) input output) chordStart)
local notation "u₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u.map (s, chordStart) ∈ S) (h₀)) (u.atLower s))
local notation "u₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u.map (s, chordFinish) ∈ S) (h₁)) (u.atUpper s))
local notation "v₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v.map (s, chordStart) ∈ S) (h₀)) (v.atLower s))
local notation "v₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v.map (s, chordFinish) ∈ S) (h₁)) (v.atUpper s))

/-- The selected literal branes and actual fixed-boundary maps give the
closed winding of their true trace spaces and the exact sum of the two
signed disc classes. The same actual frames retain their end decay and
their native product-form models. -/
theorem exists_mixedStageCobordismRelativeActualLoop
    (hClosed₀ : IsClosed (range p₀)) (hClosed₁ : IsClosed (range p₁))
    (hLag₀ : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (p₀ : N₀ → (Pair × Rest)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (p₁ : N₁ → Rest))
    (hH : ∀ t x, data.hamiltonian (t, x) = 0)
    {r : ℝ} (hr : 0 < r)
    (hu : ∀ (d : Bool), CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap u.map) (a d) (!d) r)
    (hv : ∀ (d : Bool), CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap v.map) (a d) (!d) r) :
    ∃ (C : MixedStageCobordismRelativeSections D Labels)
      (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
      (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v.map)
      (e f : Rₘ ≃L[ℝ] Fₘ) (Γ : Path (1 : Circle) 1)
      (x₀ : DiscClass (M := Target) Lower) (x₁ : DiscClass (M := Target) Upper),
      (∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))) ∧
      (∀ d, CobordismFixedBoundaryMatrixProfile G.matrix d (fun s ↦ Real.exp (-r * |s|))) ∧
      mixedStageCobordismRelativeRoundReadout D F e ∧ mixedStageCobordismRelativeRoundReadout D G f ∧
      (∀ (q : Square) (x y : Rₘ), (nativeForm).eval₂ (u.map q) (F.frame q x) (F.frame q y) =
        (nativeForm).eval₂ (u.map (mid, mid)) x y) ∧
      (∀ (q : Square) (x y : Rₘ), (nativeForm).eval₂ (v.map q) (G.frame q x) (G.frame q y) =
        (nativeForm).eval₂ (v.map (mid, mid)) x y) ∧
      (u.polygonClass - v.polygonClass =
        PolygonClass.disc (X := TopCat.of Target) Labels false x₀ +
          PolygonClass.disc (X := TopCat.of Target) Labels true x₁) ∧
      Circle.degree Γ = C.discMaslov false x₀ + C.discMaslov true x₁ ∧
      ∀ (s : ℝ) (A B : Bool → Fₘ ≃L[ℂ] Fₘ),
        (∀ b, (Ref).map ((A b).toLinearMap.restrictScalars ℝ) =
          (cobordismFixedBoundaryTracePlanes (j₀) (j₁) u.map F.frame u₀ u₁ b s).map e.toLinearMap) →
        (∀ b, (Ref).map ((B b).toLinearMap.restrictScalars ℝ) =
          (cobordismFixedBoundaryTracePlanes (j₀) (j₁) v.map G.frame v₀ v₁ b s).map f.toLinearMap) →
        Γ (stripParameter s) = relativeComplexFramePhase (fun b _ ↦ A b) (fun b _ ↦ B b) (stripParameter s) := by
  obtain ⟨C,hC₀,hC₁⟩ := exists_mixedStageCobordismRelativeNativeSections D hR hprofile p₀ p₁
    hClosed₀ hClosed₁ hLag₀ hLag₁
  have huv := mixedStageCobordismClosedStripDifference_zeroH_ends hR profile (range p₀) (range p₁) u v hH
  have hU (d : Bool) (t : ChordInterval) : u.map (edge d, t) = a d := by
    cases d
    · exact (huv.1 t).1
    · exact (huv.2 t).1
  have hV (d : Bool) (t : ChordInterval) : v.map (edge d, t) = a d := by
    cases d
    · exact (huv.1 t).2
    · exact (huv.2 t).2
  obtain ⟨F,e,hF,he,hFu⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D u.map u.smooth
    (fun d ↦ a d) (fun d t ↦ by cases d <;> exact hU _ t) hr hu
  obtain ⟨G,f,hG,hf,hGv⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D v.map v.smooth
    (fun d ↦ a d) (fun d t ↦ by cases d <;> exact hV _ t) hr hv
  obtain ⟨Γ,hDeg,hLoop⟩ := exists_mixedStageCobordismRelativeBoundaryLoop D (j₀) (j₁) hR profile
    (range p₀) (range p₁) (h₀) (h₁) C hC₀ hC₁ u v F G e f he hf hH
    (fun d t ↦ by cases d <;> exact (hF _).1 t) (fun d t ↦ by cases d <;> exact (hG _).1 t)
  obtain ⟨x₀,x₁,hClass,hSum⟩ := exists_mixedStageCobordismRelativeDiscMaslovSum D hR profile
    (range p₀) (range p₁) C u v
  exact ⟨C,F,G,e,f,Γ,x₀,x₁,hF,hG,he,hf,hFu,hGv,hClass,hDeg.symm.trans hSum,hLoop⟩

end JainFirst.Pairwise
