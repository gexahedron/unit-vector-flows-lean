module

public import JainFirst.Unconditional.ContinuationEndJets.CylindricalContinuation
public import JainFirst.Unconditional.ContinuationWeight.Main

/-!
# Main theorem for blueprint action `continuation-analysis--end-jets`

Assembles the unconditional theorem `continuationEndJets : ContinuationEndJetsAction G φ`,
proving that for any retained common weight `δ > 0` certified by `ContinuationCommonWeightAt`
(blueprint action `continuation-analysis--common-weight`), EVERY full native continuation strip
for `K_b` across ALL required continuation families (ordinary-stage compact pairs including the
protected base stage `∅`, ordinary-to-cylindrical physical and final-time pairs in both directions,
and moving-boundary cylindrical comparison pairs in both directions over `actualSharedData`,
`movingLowerTrack` and `upperBrane`) has all-order ambient readout jets, all-order native
`extChartAt` chord asymptotics at rates strictly above `δ`, and global uniform closed-strip jet
bounds (including the geometric first-jet bound `hB`).
-/

@[expose] public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Action `continuation-analysis--end-jets` ("Control the actual continuation end jets").** -/
theorem continuationEndJets : ContinuationEndJetsAction G φ := by
  intro a ε F aL edge Jref hRef upper hUpper R hR _ W a_cyl δ hCommon
  exact ⟨ordinaryContinuationEndJets G φ hCommon.2.2.1,
    ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR a_cyl
      hCommon.2.2.1 hCommon.2.2.2.1,
    cylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W a_cyl
      hCommon.2.2.2.2⟩

/-- Joint corollary combining `continuation-analysis--common-weight` and
`continuation-analysis--end-jets`: below the uniform cap chosen before local selection, every
weight `δ ∈ (0, β)` simultaneously satisfies both `ContinuationFamilyEndpointsFixed` and all three
continuation end-jet conclusions across every local packet `(F, aL)` and every `b`. -/
theorem continuationCommonWeight_and_endJets_below_cap
    (a : Dart E → Vec3) (ha : OrdinaryStage.GenericHeightAxes G φ a)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (edge : E)
    {Jref : SmoothAlmostComplexStructure (Floer.sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (Floer.sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure
      (Floer.sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (Floer.sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : Pairwise.NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      Floer.V4.NondegenerateChordEndpoints
        (I₀ := Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexModel V)
        (I₁ := Pairwise.nativeStageModel i.1)
        (Pairwise.NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a_cyl i)
        (Floer.V4.vertexBraneParam G φ)
        (Pairwise.nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (Floer.HamiltonianChord
        (Pairwise.NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a_cyl i)
        G.vertexConstraint
        (Set.range (Pairwise.nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) :
    ∃ β > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < β →
      ∀ (F : Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε)
        (aL : Analysis.HilbertParameters),
        ContinuationFamilyEndpointsFixed G φ (a := a) (F := F) (aL := aL)
          edge hRef upper hUpper hR W a_cyl δ ∧
        OrdinaryContinuationEndJets G φ (a := a) (F := F) (aL := aL) δ ∧
        OrdinaryToCylindricalContinuationEndJets G φ (a := a) (F := F) (aL := aL)
          edge hRef upper hUpper hR a_cyl δ ∧
        CylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W a_cyl δ := by
  obtain ⟨β, hβ, hCap⟩ :=
    continuationCommonWeightCap G φ a ha hε hπ edge hRef upper hUpper hR W a_cyl hEnd hFinite
  refine ⟨β, hβ, fun δ hδ hδβ F aL ↦ ?_⟩
  have hFix := hCap δ hδ hδβ F aL
  obtain ⟨h1, h2, h3⟩ :=
    continuationEndJets G φ a F aL edge hRef upper hUpper hR W a_cyl δ hFix.1
  exact ⟨hFix, h1, h2, h3⟩

end JainFirst.Unconditional.ContinuationEndJets
