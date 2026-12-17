module

public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
public import JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-! One retained continuous weighted lift of the literal original physical
longitudinal shifts. The datum, both full end chords and every component of
the selected completed section stay unchanged. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageShift

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- Restrict one continuous actual curve to the open inverse domain and
extend its unique read by zero. No lift or derivative is supplied. -/
private theorem lift_continuous_actual_curve
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [Zero X]
    (O : Set M) (hO : IsOpen O) (centre : M) (hCentre : centre ∈ O)
    (m : ℝ → M) (hm : Continuous m) (hm0 : m 0 = centre)
    (Actual : M → Prop) (hActual : ∀ a, Actual (m a))
    (read : {p : M // p ∈ O ∧ Actual p} → X) (hRead : Continuous read)
    (hRead0 : ∀ p, p.val = centre → read p = 0)
    (Spec : ℝ → X → Prop)
    (hSpec : ∀ (a : ℝ) (ha : m a ∈ O), Spec a (read ⟨m a,ha,hActual a⟩)) :
    ∃ f : ℝ → X, f 0 = 0 ∧ ContinuousAt f 0 ∧
      ∃ r > (0 : ℝ), ContinuousOn f (ball 0 r) ∧
        ∀ a : ℝ, |a| < r → Spec a (f a) := by
  let V := m ⁻¹' O
  have hV : IsOpen V := hO.preimage hm
  have hV0 : (0 : ℝ) ∈ V := by
    change m 0 ∈ O
    rw [hm0]
    exact hCentre
  let toActual (a : V) : {p : M // p ∈ O ∧ Actual p} :=
    ⟨m a.val,a.property,hActual a.val⟩
  have hToActual : Continuous toActual :=
    (hm.comp continuous_subtype_val).subtype_mk (fun a : V ↦ (toActual a).property)
  classical
  let f (a : ℝ) : X := if ha : a ∈ V then read (toActual ⟨a,ha⟩) else 0
  have hfa (a : V) : f a.val = read (toActual a) := dite_eq_left a.property
  have hf0 : f 0 = 0 := by
    rw [show f 0 = read (toActual ⟨0,hV0⟩) from dite_eq_left hV0]
    exact hRead0 (toActual ⟨0,hV0⟩) hm0
  have hCont : ContinuousOn f V := continuousOn_iff_continuous_domRestrict.mpr (by
    apply (hRead.comp hToActual).congr
    intro a
    exact (hfa a).symm)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hV0)
  refine ⟨f,hf0,hCont.continuousAt (hV.mem_nhds hV0),r,hr,hCont.mono hBall,?_⟩
  intro a ha
  have haV : a ∈ V := hBall (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using ha))
  rw [hfa ⟨a,haV⟩]
  exact hSpec a haV

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "σ" => sphereProductForm D

local instance nativeSelectedStageShiftLiftExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance nativeSelectedStageShiftLiftManifoldInst : IsManifold (sphereProductModel D) ∞ Pt :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The literal original shift curve is continuous in the original native
compactified map topology, independently of any weighted lift. -/
theorem continuous_nativeShiftMaps {A : StripData σ} {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) :
    Continuous (fun a : ℝ ↦ compactStripShift a u.map) :=
  continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)

/-- Construct the actual selected-stage lift at the original weight and
in the exact retained section, before choosing its one retained curve. -/
theorem exists_nativeSelectedStage_actualShiftLift {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    let C := selectedSection G φ P hw hs u
    ∃ f : ℝ → StripW1p δ C.planes 4, f 0 = 0 ∧ ContinuousAt f 0 ∧
      ∃ r > (0 : ℝ), ContinuousOn f (ball 0 r) ∧
        ∀ b : ℝ, |b| < r → f b ∈ C.chart.region ∧
          C.chart.map (f b) = compactStripShift b u.map ∧ C.chart.sectionMap (f b) = 0 := by
  let C := selectedSection G φ P hw hs u
  obtain ⟨O,hO,hCentre,read,hRead,hRead0,hReadSpec⟩ :=
    NativeSelectedStageInverse.exists_nativeSelectedStage_actualWeightedInverse G φ P hw hs u
  let m (b : ℝ) : Maps := compactStripShift b u.map
  have hm : Continuous m := continuous_nativeShiftMaps G u
  have hm0 : m 0 = u.map := compactStripShift_zero u.map
  let Actual (p : Maps) : Prop := ∃ v : Strip (P.data s) i o, v.map = p
  have hActual (b : ℝ) : Actual (m b) :=
    ⟨u.longitudinalShift b,u.longitudinalShift_map b⟩
  let Spec (b : ℝ) (x : StripW1p δ C.planes 4) : Prop :=
    x ∈ C.chart.region ∧ C.chart.map x = m b ∧ C.chart.sectionMap x = 0
  have hSpec (b : ℝ) (hb : m b ∈ O) : Spec b (read ⟨m b,hb,hActual b⟩) := by
    have h := hReadSpec ⟨m b,hb,hActual b⟩
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  exact lift_continuous_actual_curve (X := StripW1p δ C.planes 4) O hO u.map hCentre
    m hm hm0 Actual hActual read hRead hRead0 Spec hSpec

/-- The ONE retained curve fᵤ, chosen independently of any later window
or derivative argument. -/
def selectedShiftLift {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) : ℝ → StripW1p δ (selectedSection G φ P hw hs u).planes 4 :=
  Classical.choose (exists_nativeSelectedStage_actualShiftLift G φ P hw hs u)

/-- All properties refer to the same retained fᵤ and the same Cᵤ. -/
theorem selectedShiftLift_spec {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    let C := selectedSection G φ P hw hs u
    let f := selectedShiftLift G φ P hw hs u
    f 0 = 0 ∧ ContinuousAt f 0 ∧ ∃ r > (0 : ℝ), ContinuousOn f (ball 0 r) ∧
      ∀ b : ℝ, |b| < r → f b ∈ C.chart.region ∧
        C.chart.map (f b) = compactStripShift b u.map ∧ C.chart.sectionMap (f b) = 0 :=
  Classical.choose_spec (exists_nativeSelectedStage_actualShiftLift G φ P hw hs u)

/-- One radius of validity for the already retained curve. -/
def selectedShiftRadius {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) : ℝ :=
  Classical.choose (selectedShiftLift_spec G φ P hw hs u).2.2

theorem selectedShiftRadius_spec {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    let C := selectedSection G φ P hw hs u
    let f := selectedShiftLift G φ P hw hs u
    let r := selectedShiftRadius G φ P hw hs u
    0 < r ∧ ContinuousOn f (ball 0 r) ∧ ∀ b : ℝ, |b| < r →
      f b ∈ C.chart.region ∧ C.chart.map (f b) = compactStripShift b u.map ∧
        C.chart.sectionMap (f b) = 0 :=
  Classical.choose_spec (selectedShiftLift_spec G φ P hw hs u).2.2

/-- The exact eventual family consumed by the derivative action, using
the retained fᵤ rather than choosing a new curve. -/
theorem selectedShiftLift_eventually {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    let C := selectedSection G φ P hw hs u
    let f := selectedShiftLift G φ P hw hs u
    ∀ᶠ b in 𝓝 (0 : ℝ), f b ∈ C.chart.region ∧
      C.chart.map (f b) = compactStripShift b u.map ∧ C.chart.sectionMap (f b) = 0 := by
  have h := selectedShiftRadius_spec G φ P hw hs u
  filter_upwards [ball_mem_nhds (0 : ℝ) h.1] with b hb
  exact h.2.2 b (by simpa only [mem_ball_zero_iff,Real.norm_eq_abs] using hb)

/-- Both complete original parametrized end chords are retained for
every shift in the chosen interval. -/
theorem selectedShiftLift_endpoints {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) (b : ℝ) (hb : |b| < selectedShiftRadius G φ P hw hs u) :
    let C := selectedSection G φ P hw hs u
    let f := selectedShiftLift G φ P hw hs u
    ∀ t : ChordInterval, C.chart.map (f b) (chordStart,t) = o.val t ∧
      C.chart.map (f b) (chordFinish,t) = i.val t := by
  have hm := ((selectedShiftRadius_spec G φ P hw hs u).2.2 b hb).2.1
  have he := hm.trans (u.longitudinalShift_map b).symm
  dsimp only
  intro t
  exact ⟨(congrArg (fun m : Maps ↦ m (chordStart,t)) he).trans ((u.longitudinalShift b).atOutput t),
    (congrArg (fun m : Maps ↦ m (chordFinish,t)) he).trans ((u.longitudinalShift b).atInput t)⟩

/-- Proof choices of the same retained weight and stage do not reselect fᵤ. -/
theorem selectedShiftLift_proof_irrel {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) (hw' : StageWeight G φ P δ) (hs' : s ≠ ∅) :
    selectedShiftLift G φ P hw hs u = selectedShiftLift G φ P hw' hs' u := rfl

end JainFirst.Pairwise.NativeSelectedStageShift
