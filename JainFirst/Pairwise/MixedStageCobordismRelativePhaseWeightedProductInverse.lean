module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedActualInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformProductWeight

/-! The exact cylindrical product chart has genuine original local
weighted inverse continuity on one allowed interval before all strips.
The common end readouts, physical frame, tube, and Fredholm derivative
come from the established actual product geometry. -/

@[expose] public noncomputable section

open Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 42000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "hω" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic D))
local instance mixedStageCobordismRelativePhaseWeightedProductInverseP4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {A : StripData (nativeForm D)}

local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ (Iₘ D) j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ (Iₘ D) j₁ q).toLinearMap)

local notation "Maps" => C(Square, Xₘ D)

/-- Genuine nearby-strip recovery on the actual product Fredholm
sections, with no supplied decay profile, finite-carrier weight, or
Fredholm operator. The original boundary and ordered chords are fixed. -/
theorem exists_mixedStageCobordismRelativePhaseProductUniformWeightedInverse
    (hL₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : Ch} (u : Strip A input output),
        ∃ (F : CobordismFixedBoundaryAmbientFrame ι u.map)
          (T : CobordismFixedBoundaryCompactTube ι j₀ j₁ u.map F.matrix),
          let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
          ∃ C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P,
            ∀ δ : ℝ, 0 ≤ δ → δ < η →
              ∃ C : CobordismFixedBoundarySpatialSectionData A T δ P,
                C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
                HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm ∧
                ∃ O : Set Maps, IsOpen O ∧ u.map ∈ O ∧
                  ∃ read : {m : Maps // m ∈ O ∧ ∃ v : Strip A input output, v.map = m} →
                      StripW1p δ P 4,
                    Continuous read ∧
                    ∀ m, read m ∈ C.S.region ∧ C.S.map (read m) = m.val ∧ C.sectionMap (read m) = 0 ∧
                      ∀ b : StripW1p δ P 4, b ∈ C.S.region → C.S.map b = m.val →
                        C.sectionMap b = 0 → read m = b := by
  obtain ⟨r, hr, η, hη, hηr, hUniform⟩ :=
    exists_cobordismFixedBoundary_product_uniform_actualWeightedFredholm D j₀ j₁ hL₀ hL₁ hZero hFinite hTrans
  refine ⟨r,hr,η,hη,hηr,?_⟩
  intro input output u
  obtain ⟨F,T,C₀,_,_,hSections⟩ := hUniform u
  refine ⟨F,T,C₀,?_⟩
  intro δ hδ hδη
  obtain ⟨C,hAtZero,hZeroSection,hCentre,hDerivative,hFred⟩ := hSections δ hδ hδη
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead (v : Strip A input output) (b : Bool) :
      CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map) (x b) b r := by
    obtain ⟨F',T',C₀',hReadv,_,_⟩ := hUniform v
    have hEnd (d : Bool) : v.map (side d,mid) = u.map (side d,mid) := by
      cases d
      · exact (v.atOutput mid).trans (u.atOutput mid).symm
      · exact (v.atInput mid).trans (u.atInput mid).symm
    simpa only [x,hEnd (!b),Bool.not_not] using hReadv (!b)
  refine ⟨C,hAtZero,hZeroSection,hCentre,hDerivative,hFred,?_⟩
  exact exists_mixedStageCobordismRelativePhaseWeightedActualInverse u F hZero rfl rfl
    u.atLower u.atUpper hδ (hδη.trans_le hηr) C hFred x hRead

end JainFirst.Pairwise
