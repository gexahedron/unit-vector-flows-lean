module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.TrinePositive
public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction

/-! Isolation in the actual original local-S quotient follows from index
one on the given native section, at the weight already admitted by its
pair packet. The accepted tails supply literal native chart coverage. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512

local instance trineIsolateFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Actual moving local-S index one implies isolation of that same
native translation orbit. Nothing is reselected after fixing δ. -/
theorem trine_actualIndex_one_isolated_of_retained_pair
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails (stripSphereCoordinate
      (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    (r : TrineSpatialOffCenterRegularity u δ)
    (hIdx : TrineSpatialSectionHasIndex u T δ 1) :
    IsOpen ({stripPoint (F.data aL) input output ⟨u,hu⟩} :
      Set (Floer.StripModuli input output)) := by
  let D := F.data aL
  have hAcc' := hAcc
  obtain ⟨_,hδ,_,_,_,_,_,_,hDecay,_,_⟩ := hAcc'
  have hEndsAccepted := hDecay input output
  obtain ⟨rate,hδr,hrGap⟩ := exists_between hEndsAccepted.1.2
  have hr : 0 < rate := hδ.trans hδr
  let k := trineHeightEndLabels ε hε hπ (F.height aL) input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t,(if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ (F.height aL) input output
  have hDecayEnds (v : Strip D input output) :=
    exists_trineSpatialAmbientChordJets_of_decay v hr
      (hEndsAccepted.2 rate hδr hrGap v) a ha
  have hSurj := r.regularity_of_nativeIndex T hδ.le hIdx
  obtain ⟨b,S,U,hU,hG,hF,hJet,hBg,hTube,hMap,_,hReal,hFD,hFred,hOne⟩ := hIdx
  let G := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart b U hU G f hG hF D input output
  have hOnto : Surjective (S.spatialLinearization b U hU G f hG hF) :=
    hSurj b S U hU hG hF hJet hBg
  have hCover := exists_trineSpatialTube_native_map_ball u T hδr S hTube b hJet hDecayEnds
  obtain ⟨N,_,hN₀,_,C,hCSection,hC,_⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular u T hu
      hδ.le hδr hDecayEnds S hTube b hJet U hU hG hF hBg hReal hFred hOnto (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N,hN,hN₀',hSub,_,_,r₀,hr₀,_,hMap₀,hCenter⟩ :=
          exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
            u T S hu hTube hMap hCert hr
              (hEndsAccepted.2 rate hδr hrGap u) a ha hδ b hJet U hU hG hF hBg
              hFred N₀ hN₀ hN₀₀ hCover
        exact ⟨N,hN,hN₀',hSub,r₀,hr₀,hMap₀,hCenter⟩)
  have hZero : c.sectionMap 0 = 0 := S.spatialSection_zero b U hU G f hG hF
  have hDeriveOne : (fderiv ℝ c.sectionMap 0).index = 1 := by
    rw [hFD.fderiv]
    exact hOne
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    exact trineStripChart_isolated_at_zero_of_index_one _ hC u hu hN₀ hZero hMap hDeriveOne

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_actualIndex_one_isolated_of_retained_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_actualIndex_one_isolated_of_retained_pair
