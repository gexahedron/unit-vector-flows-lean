module

public import JainFirst.Unconditional.DiscRightInverse.DiscChart
public import JainFirst.Native.NativeDiscFacePreglueConvergence
public import JainFirst.Native.NativeDiscFacePreglueOrdinary

/-!
# Preglue the representative retained by the actual disc chart

The chart is selected before its disc is inserted. Its representative, mark,
relative class, nonlinear section and evaluation therefore remain together:
the rescaled core is literally the centre of that same analytic section.
The construction uses the original Hamiltonian flow, full chord paths and
both original branes. It is defined for any supplied `DiscFaceChart`, so the
ordinary base, proper-stage and local-trine chart constructions can use it
without an additional quotient-representative choice.

This is a new, jointly selected pregluing family. It does not assert equality
with the earlier `fibrePreglue`, whose independent `Quotient.out` choice may
differ. No Floer correction or uniform inverse of the inserted operator is
asserted here.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse.DiscFaceChart

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}
  {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}
  {a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : DiscFaceChart brane J a q)

/-- Attach the actual representative already retained by the analytic chart. -/
def attachedDisc : AttachedDisc x upper where
  disc := c.disc.map.val
  mark := c.disc.mark 0
  at_node := by
    have he : DiscModuli.eval (0 : Fin 1)
        (Quotient.mk _ c.disc : DiscModuli J 1 a.1.val) = sideChordPoint x upper := by
      rw [c.quotient]
      exact a.2.property
    exact congrArg Subtype.val he

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The insertion uses exactly the disc of the retained analytic chart. -/
theorem attachedDisc_disc : c.attachedDisc.disc = c.disc.map.val := rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The marked source point is the mark of that same representative. -/
theorem attachedDisc_mark : c.attachedDisc.mark = c.disc.mark 0 := rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The analytic chart's normalization fixes the inserted mark at `1`. -/
theorem attachedDisc_mark_eq_one : (c.attachedDisc.mark : ℂ) = 1 :=
  congrArg Subtype.val c.mark

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The representative remains the original evaluation-fibre quotient point. -/
theorem attachedDisc_quotient :
    (Quotient.mk _ c.disc : DiscModuli J 1 a.1.val) = a.2.val := c.quotient

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The inserted disc has exactly the original full integral relative class. -/
theorem attachedDisc_class : c.attachedDisc.disc.relClass = a.1.val := c.disc.class_eq

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Its Maslov label is the original Maslov-two fibre label. -/
theorem attachedDisc_maslov : μ c.attachedDisc.disc.relClass = 2 := by
  rw [c.attachedDisc_class]
  exact a.1.property

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Holomorphicity belongs to this very inserted representative. -/
theorem attachedDisc_holomorphic : c.attachedDisc.disc.IsHolomorphic J :=
  c.disc.map.property

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The same disc solves the equation frozen at its actual attaching side. -/
theorem attachedDisc_frozenHolomorphic
    (hJ : A.complexStructure.freezeSmooth (sideTime upper) = J) :
    c.attachedDisc.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)) := by
  rw [hJ]
  exact c.attachedDisc_holomorphic

/-- One native-square trial map, made from the chart's representative before
the node and positive scale are supplied. -/
def alignedPreglue (hω : form.IsNondegenerate) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, M) :=
  compactifiedMap hω c.attachedDisc node hε

/-- Exact readback of the same analytic-chart representative in the physical strip. -/
theorem alignedPreglue_stripMap (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (c.alignedPreglue hω node hε))
      (physicalMap c.attachedDisc node ε) closedStrip :=
  compactifiedMap_stripMap hω c.attachedDisc node hε

/-- Smoothness up to both closed-strip edges of the same trial map. -/
theorem alignedPreglue_smooth (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (stripMap (c.alignedPreglue hω node hε)) closedStrip :=
  compactifiedMap_smooth hω c.attachedDisc node hε

/-- The complete original chord remains on the negative end. -/
theorem alignedPreglue_atOutput (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    c.alignedPreglue hω node hε (chordStart, t) = x.val t :=
  compactifiedMap_atOutput hω c.attachedDisc node hε t

/-- The same complete original chord remains on the positive end. -/
theorem alignedPreglue_atInput (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    c.alignedPreglue hω node hε (chordFinish, t) = x.val t :=
  compactifiedMap_atInput hω c.attachedDisc node hε t

/-- The original lower brane is retained, including the two corners. -/
theorem alignedPreglue_atLower (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    c.alignedPreglue hω node hε (s, chordStart) ∈ L₀ :=
  compactifiedMap_atLower hω c.attachedDisc node hε s

/-- The original upper brane is retained, including the two corners. -/
theorem alignedPreglue_atUpper (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    c.alignedPreglue hω node hε (s, chordFinish) ∈ L₁ :=
  compactifiedMap_atUpper hω c.attachedDisc node hε s

/-- The exterior tails equal the whole stationary chord for every scale. -/
theorem alignedPreglue_eq_chord_of_far (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (hfar : 1 / 4 ≤ |p.1 - node|) :
    stripMap (c.alignedPreglue hω node hε) p = x.val (chordParameter p.2) := by
  rw [c.alignedPreglue_stripMap hω node hε hp]
  exact physicalMap_eq_chord_of_far hω c.attachedDisc node ε hp hfar

/-- The original inverse Hamiltonian flow reads precisely the chart's disc,
without a separate automorphism or a new quotient representative. -/
theorem alignedPreglue_reverseFlow (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    chordFlow A p.2 (sideTime upper) (stripMap (c.alignedPreglue hω node hε) p) =
      c.disc.map.val (discCoordinate upper node ε p) := by
  rw [c.alignedPreglue_stripMap hω node hε hp, physicalMap_reverseFlow hω]
  change c.disc.map.val ((c.attachedDisc.mark : ℂ) * discCoordinate upper node ε p) = _
  rw [c.attachedDisc_mark_eq_one, one_mul]

/-- On every valid rescaled core, the inserted map is literally the retained
chart's representative in standard Cayley coordinates. -/
theorem alignedPreglue_rescaled_core (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow A (rescaledPoint upper node ε z).2 (sideTime upper)
      (stripMap (c.alignedPreglue hω node hε) (rescaledPoint upper node ε z)) =
        c.disc.map.val (standardCayley z) := by
  rw [c.alignedPreglue_stripMap hω node hε
    (rescaledPoint_mem_closedStrip upper node hε hz hcore)]
  rw [physicalMap_rescaled_core hω c.attachedDisc node hε z hcore,
    c.attachedDisc_mark_eq_one, one_mul]
  rfl

/-- The inserted core is the zero section of the SAME analytic chart whose
linearization and marked-evaluation lift are used in the nodal inverse. -/
theorem alignedPreglue_rescaled_core_section (hω : form.IsNondegenerate)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow A (rescaledPoint upper node ε z).2 (sideTime upper)
      (stripMap (c.alignedPreglue hω node hε) (rescaledPoint upper node ε z)) =
        c.marked.map 0 (standardCayley z) := by
  rw [c.map_zero]
  exact c.alignedPreglue_rescaled_core hω node hε hz hcore

/-- Positive scales tending to zero give the whole original stationary-strip
limit on every region separated from the node, for this same selected chart. -/
theorem alignedPreglue_tendstoUniformlyOn {ι : Type*}
    (hω : form.IsNondegenerate) (node : ℝ)
    (l : Filter ι) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
    (hscale₀ : Tendsto scale l (𝓝 (0 : ℝ)))
    {region : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hregion : region ⊆ closedStrip)
    (haway : ∀ p ∈ region, r ≤ ‖sideCoordinate upper node p‖) :
    TendstoUniformlyOn (fun i ↦ stripMap (c.alignedPreglue hω node (hscale i)))
      (fun p ↦ x.val (chordParameter p.2)) l region := by
  have hs : Tendsto scale l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hscale₀, Eventually.of_forall hscale⟩
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (physicalMap_tendstoUniformlyOn hω c.attachedDisc node hr hregion haway)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hs.eventually (hc δ hδ)] with i hi
  intro p hp
  rw [c.alignedPreglue_stripMap hω node (hscale i) (hregion hp)]
  exact hi p hp

end General

section Ordinary

open _root_.JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

variable {V Eg : Type} [Fintype V] [Fintype Eg] [DecidableEq Eg]
  {G : Graph V Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart Eg → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset Eg} {x : mixedStageChord G (P.data s) s} {upper : Bool}
  {a : OrdinaryFaceFibre G φ P s x upper}
  {brane : BraneData (sphereProductModel (Dart Eg)) (Dart Eg → UnitSphere)}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- At every original stage, including the empty stage, the inserted chart
representative is holomorphic for the actual datum frozen at its own side. -/
theorem attachedDisc_ordinaryPhysicalHolomorphic
    (c : DiscFaceChart brane (potentialProductStructure (Dart Eg)) a q) :
    c.attachedDisc.disc.IsHolomorphic
      ((P.data s).complexStructure.freezeSmooth (sideTime upper)) := by
  apply c.attachedDisc_frozenHolomorphic
  exact OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s
    (sideTime upper) (by cases upper <;> simp [sideTime])

end Ordinary

end JainFirst.Unconditional.DiscRightInverse.DiscFaceChart
