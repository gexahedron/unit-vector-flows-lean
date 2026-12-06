module

public import JainFirst.Pairwise.NativeBaseStagePacketLocalIsolation
public import JainFirst.Pairwise.NativeBaseStageIsolatedFactors
public import JainFirst.Pairwise.NativeBaseStageRetainedProductChoice
public import JainFirst.Native.StripAnalysis.StripPiFredholm

/-! The originally retained product has index one at an isolated orbit.
The moving factor has index one on its very same spatial chart, stationary
factors contribute zero from the original pair acceptance, and the literal
normalized product derivative adds these indices. There is no post-selection
cap. The factor metadata must be retained at initial chart construction,
not recovered from an arbitrary weaker existential witness. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 Floer.SplitProduct TrineAmbient NativeInterface.V2 GraphCoefficients OrdinaryStageBase
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Extract the index of the given active chart from the exact canonical
model retained at the initial local choice. -/
theorem localSectionInitialModel_index_one_of_pairAcceptance
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) input output) (hu : u.Nonstationary)
    (off : TrineSpatialOffCenterRegularity u δ)
    (c : StripSectionChart (F.data aL) input output 4 δ)
    (b : StripW1p δ c.planes 4) (hModel : LocalSectionInitialModel u c b)
    (hIso : IsOpen (Set.singleton (stripPoint (F.data aL) input output ⟨u, hu⟩)
      : Set (StripModuli input output))) :
    (fderiv ℝ c.sectionMap b).IsFredholm ∧ (fderiv ℝ c.sectionMap b).index = 1 := by
  obtain ⟨T, hCert, bg, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hChart, hCenter⟩ :=
    hModel.1 hu
  subst c
  have hb : b = 0 := eq_of_heq hCenter
  subst b
  have h := trineHeight_fixedChart_index_one_of_pairAcceptance
    hε hπ F aL hAcc u hu T hCert off S hTube hMap bg U hU hG hF hJet hBg hIso
  exact ⟨h.1, h.2.2⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- Once a product is initially constructed from its original local
charts, no constituent is reselected to compute the full index. The
exact original-packet hypotheses suffice at the existing δ. -/
theorem fixedBaseProductSection_index_one_of_pairAcceptance
    {δ : ℝ} {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    {i o : Chord}
    (u : {u : Strip (P.data ∅) i o // u.Nonstationary})
    (hq : IsOpen ({stripPoint (P.data ∅) i o u} : Set (StripModuli i o)))
    (c : ∀ v, StripSectionChart D (localBaseChord G φ F aL P v i)
      (localBaseChord G φ F aL P v o) 4 δ)
    (center : ∀ v, StripW1p δ (c v).planes 4)
    (hFD : ∀ v, HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (center v))
    (hModel : ∀ v, LocalSectionInitialModel (localBaseStrip G φ F aL P v u.val) (c v) (center v))
    (r : V → ℝ) (hr : ∀ v, 0 < r v) :
    let C := baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
      (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
      c r hr (P.data ∅) i o
    let x := (baseStripNormalizedSource G φ r hr δ (fun v ↦ (c v).planes) 4).symm center
    (fderiv ℝ C.sectionMap x).IsFredholm ∧ (fderiv ℝ C.sectionMap x).index = 1 := by
  obtain ⟨active, hMove, hActiveIso, hInactive⟩ :=
    exists_isolated_localBaseStrip_factor G φ F aL P u hq
  have hMoving : (fderiv ℝ (c active).sectionMap (center active)).IsFredholm ∧
      (fderiv ℝ (c active).sectionMap (center active)).index = 1 := by
    obtain ⟨off⟩ := hOff _ _ (localBaseStrip G φ F aL P active u.val) hMove
    exact localSectionInitialModel_index_one_of_pairAcceptance P.local_pos P.local_lt_pi
      F aL hAcc _ hMove off (c active) (center active) (hModel active) hActiveIso
  have hStationary (w : V) (hw : w ≠ active) :
      (fderiv ℝ (c w).sectionMap (center w)).IsFredholm ∧
        (fderiv ℝ (c w).sectionMap (center w)).index = 0 :=
    (hModel w).2 ((stationaryStrip_iff_not_nonstationary D _).1 (hInactive w hw).1)
  have hFred (w : V) : (fderiv ℝ (c w).sectionMap (center w)).IsFredholm := by
    by_cases hw : w = active
    · subst w
      exact hMoving.1
    · exact (hStationary w hw).1
  have hSum : (∑ w, (fderiv ℝ (c w).sectionMap (center w)).index) = 1 := by
    rw [← hMoving.2]
    apply Finset.sum_eq_single active
    · intro w _ hw
      exact (hStationary w hw).2
    · simp
  let planes := fun v ↦ (c v).planes
  let source := baseStripNormalizedSource G φ r hr δ planes 4
  let x := source.symm center
  have hx : source x = center := source.apply_symm_apply center
  have hD : HasFDerivAt
      (baseStripNormalizedSection G φ r hr δ planes 4 (fun v ↦ (c v).sectionMap))
      (baseStripNormalizedDerivative G φ r hr δ planes 4
        (fun v ↦ fderiv ℝ (c v).sectionMap (center v))) x := by
    apply baseStripNormalizedSection_hasFDerivAt
    intro w
    change HasFDerivAt (c w).sectionMap
      (fderiv ℝ (c w).sectionMap (center w)) (source x w)
    rw [hx]
    exact hFD w
  let L := fun w ↦ fderiv ℝ (c w).sectionMap (center w)
  let : ∀ w, CompleteSpace (StripW1p δ (planes w) 4) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  have hPi := JainFirst.Native.StripAnalysis.fredholm_index_piMap L hFred
  have hProduct : (baseStripNormalizedDerivative G φ r hr δ planes 4 L).IsFredholm := by
    unfold baseStripNormalizedDerivative
    rw [ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]
    exact hPi.1
  let sec := baseStripNormalizedSection G φ r hr δ planes 4 (fun v ↦ (c v).sectionMap)
  change (fderiv ℝ sec x).IsFredholm ∧ (fderiv ℝ sec x).index = 1
  dsimp only [sec]
  rw [hD.fderiv]
  refine ⟨hProduct, ?_⟩
  unfold baseStripNormalizedDerivative
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
  exact hPi.2.trans hSum

/-- The shared initially chosen chart used by both the index and
regularity consumers has index one at an isolated native orbit. This is
a statement about Q.chart and Q.center, not a fresh existence theorem. -/
theorem RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance
    {δ : ℝ} {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) (hu : u.Nonstationary)
    (hq : IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u, hu⟩) : Set (StripModuli i o))) :
    (fderiv ℝ Q.chart.sectionMap Q.center).IsFredholm ∧
      (fderiv ℝ Q.chart.sectionMap Q.center).index = 1 :=
  fixedBaseProductSection_index_one_of_pairAcceptance G φ F aL P hAcc hOff ⟨u, hu⟩ hq
    Q.localChart Q.localCenter Q.local_hasFDerivAt Q.localModel Q.radius Q.radius_pos

/-- Strengthen the original base chart existence before the consumer makes
any choice. The chart and center are constructed for every original strip,
independently of isolation and nonstationarity. The final implication
speaks about that very realized product, including its unchanged weight. -/
theorem exists_retainedBaseProduct_index_one_of_isolated
    {δ : ℝ} {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (i o : Chord) (u : Strip (P.data ∅) i o) :
    ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        Surjective (fderiv ℝ C.sectionMap b) ∧
        (∀ hu : u.Nonstationary, IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u, hu⟩)
          : Set (StripModuli i o)) →
          (fderiv ℝ C.sectionMap b).IsFredholm ∧ (fderiv ℝ C.sectionMap b).index = 1) := by
  let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
  obtain ⟨hReal, hb, hMap, hZero, hFD, hOnto⟩ := Q.spec
  exact ⟨Q.chart, hReal, Q.center, hb, hMap, hZero, hFD, hOnto,
    RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance G φ F aL P hAcc hOff Q⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.localSectionInitialModel_index_one_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.localSectionInitialModel_index_one_of_pairAcceptance

/-- info: 'JainFirst.Pairwise.NativeBaseStage.fixedBaseProductSection_index_one_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.fixedBaseProductSection_index_one_of_pairAcceptance


/-- info: 'JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_retainedBaseProduct_index_one_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_retainedBaseProduct_index_one_of_isolated
