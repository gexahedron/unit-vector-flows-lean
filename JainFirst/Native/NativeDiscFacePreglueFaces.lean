module

public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Floer.V2.Bubbling
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.GeometricCounts

/-!
# Actual preglues on the complete native stationary-disc face carrier

The input is the existing StationaryBubbleAt, including its original lower
or upper Maslov-two evaluation-fibre element and its equality of full end
chords. The selectors below only expose this literal sum. The representative
is the one already fixed by fibreRepresentative for that same fibre element;
it is independent of the node and the positive insertion scale.

The trial map uses the original pairData and the same compactified insertion
as fibrePreglue. Both original ordered ends, both labels, the retained disc
and mark, exact tails and the inverse-flow core are read from that one map.
No new disc, datum, weight, preglue certificate or analytic estimate is
assumed. This is the raw-map construction, before residual estimates,
nonlinear correction, class surgery and collars.
-/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V2 Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : FloerGeometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}
  {X Y : O} {input output : D.Generators X Y}

/-- Read the literal subtype data of the original native face.

The original carrier is a non-exposed definition in its owning module. This
identity bridge keeps its complete public data type available here without
changing that carrier, choosing another face, or exposing its owner's body. -/
@[no_expose] def stationaryBubbleData
    (b : StationaryBubbleAt D J μ X Y input output) :
    {_a : MaslovTwoEvaluationFiber (J X) (μ X)
        ⟨output.val chordStart, output.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J Y) (μ Y)
        ⟨output.val chordFinish, output.property.2.1⟩ // input = output} := b

/-- Construct the original carrier from exactly its supplied summand and equality. -/
@[no_expose] def stationaryBubbleOfData (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
        ⟨output.val chordStart, output.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J Y) (μ Y)
        ⟨output.val chordFinish, output.property.2.1⟩) :
    StationaryBubbleAt D J μ X Y input output := ⟨a, h⟩

private theorem stationaryBubbleData_ofData (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
        ⟨output.val chordStart, output.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J Y) (μ Y)
        ⟨output.val chordFinish, output.property.2.1⟩) :
    stationaryBubbleData (stationaryBubbleOfData h a) = ⟨a, h⟩ := rfl

private theorem stationaryBubbleOfData_data
    (b : StationaryBubbleAt D J μ X Y input output) :
    stationaryBubbleOfData (stationaryBubbleData b).property
      (stationaryBubbleData b).val = b := rfl

/-- The actual labelled summand of the original native face. -/
def stationaryBubbleSide (b : StationaryBubbleAt D J μ X Y input output) : Bool :=
  match (stationaryBubbleData b).val with
  | .inl _ => false
  | .inr _ => true

/-- Expose the same fixed marked representative of the original face summand. -/
def stationaryBubbleDisc (b : StationaryBubbleAt D J μ X Y input output) :
    AttachedDisc output (stationaryBubbleSide b) := by
  unfold stationaryBubbleSide
  rcases stationaryBubbleData b with ⟨a, _⟩
  cases a with
  | inl a => exact fibreDisc (x := output) (upper := false) a
  | inr a => exact fibreDisc (x := output) (upper := true) a

/-- The exact original lower constructor has lower boundary label. -/
theorem stationaryBubbleSide_lower (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
      ⟨output.val chordStart, output.property.1⟩) :
    stationaryBubbleSide (stationaryBubbleOfData h (Sum.inl a) :
      StationaryBubbleAt D J μ X Y input output) = false := by
  simp only [stationaryBubbleSide, stationaryBubbleData_ofData]

/-- The exact original upper constructor has upper boundary label. -/
theorem stationaryBubbleSide_upper (h : input = output)
    (a : MaslovTwoEvaluationFiber (J Y) (μ Y)
      ⟨output.val chordFinish, output.property.2.1⟩) :
    stationaryBubbleSide (stationaryBubbleOfData h (Sum.inr a) :
      StationaryBubbleAt D J μ X Y input output) = true := by
  simp only [stationaryBubbleSide, stationaryBubbleData_ofData]

/-- The lower selector is the existing original lower-fibre disc, with its proven label. -/
theorem stationaryBubbleDisc_lower (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
      ⟨output.val chordStart, output.property.1⟩) :
    cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_lower (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inl a) :
        StationaryBubbleAt D J μ X Y input output)) =
          fibreDisc (x := output) (upper := false) a := by
  rfl

/-- The upper selector is the existing original upper-fibre disc, with its proven label. -/
theorem stationaryBubbleDisc_upper (h : input = output)
    (a : MaslovTwoEvaluationFiber (J Y) (μ Y)
      ⟨output.val chordFinish, output.property.2.1⟩) :
    cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_upper (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inr a) :
        StationaryBubbleAt D J μ X Y input output)) =
          fibreDisc (x := output) (upper := true) a := by
  rfl

/-- The lower disc, mark and quotient belong to the same original full fibre. -/
theorem stationaryBubbleDisc_lower_original (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
      ⟨output.val chordStart, output.property.1⟩) :
    (cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_lower (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inl a) :
        StationaryBubbleAt D J μ X Y input output))).disc =
      (fibreRepresentative (x := output) (upper := false) a).map.val ∧
    (cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_lower (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inl a) :
        StationaryBubbleAt D J μ X Y input output))).mark =
      (fibreRepresentative (x := output) (upper := false) a).mark 0 ∧
    (Quotient.mk _ (fibreRepresentative (x := output) (upper := false) a) :
      DiscModuli (J X) 1 a.1.val) = a.2.val :=
  ⟨rfl, rfl, fibreRepresentative_quotient (x := output) (upper := false) a⟩

/-- The upper disc, mark and quotient belong to the same original full fibre. -/
theorem stationaryBubbleDisc_upper_original (h : input = output)
    (a : MaslovTwoEvaluationFiber (J Y) (μ Y)
      ⟨output.val chordFinish, output.property.2.1⟩) :
    (cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_upper (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inr a) :
        StationaryBubbleAt D J μ X Y input output))).disc =
      (fibreRepresentative (x := output) (upper := true) a).map.val ∧
    (cast (congrArg (AttachedDisc output)
      (stationaryBubbleSide_upper (D := D) (J := J) (μ := μ) h a))
      (stationaryBubbleDisc (stationaryBubbleOfData h (Sum.inr a) :
        StationaryBubbleAt D J μ X Y input output))).mark =
      (fibreRepresentative (x := output) (upper := true) a).mark 0 ∧
    (Quotient.mk _ (fibreRepresentative (x := output) (upper := true) a) :
      DiscModuli (J Y) 1 a.1.val) = a.2.val :=
  ⟨rfl, rfl, fibreRepresentative_quotient (x := output) (upper := true) a⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]

/-- The actual native-square trial map for every original stationary-disc face. -/
def stationaryBubblePreglue (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) : C(ChordInterval × ChordInterval, M) :=
  compactifiedMap hω (stationaryBubbleDisc b) node hε

/-- On the lower summand this is the same preglue already fixed for that fibre. -/
theorem stationaryBubblePreglue_lower (hω : form.IsNondegenerate)
    (h : input = output)
    (a : MaslovTwoEvaluationFiber (J X) (μ X)
      ⟨output.val chordStart, output.property.1⟩)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    stationaryBubblePreglue hω (stationaryBubbleOfData h (Sum.inl a) :
      StationaryBubbleAt D J μ X Y input output) node hε =
        fibrePreglue (x := output) (upper := false) hω a node hε := by
  rfl

/-- On the upper summand this is the same preglue already fixed for that fibre. -/
theorem stationaryBubblePreglue_upper (hω : form.IsNondegenerate)
    (h : input = output)
    (a : MaslovTwoEvaluationFiber (J Y) (μ Y)
      ⟨output.val chordFinish, output.property.2.1⟩)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    stationaryBubblePreglue hω (stationaryBubbleOfData h (Sum.inr a) :
      StationaryBubbleAt D J μ X Y input output) node hε =
        fibrePreglue (x := output) (upper := true) hω a node hε := by
  rfl

/-- Exact physical readback of that same selected original marked disc. -/
theorem stationaryBubblePreglue_stripMap (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (stationaryBubblePreglue hω b node hε))
      (physicalMap (stationaryBubbleDisc b) node ε) closedStrip :=
  compactifiedMap_stripMap hω (stationaryBubbleDisc b) node hε

/-- Smoothness up to both original physical boundary traces. -/
theorem stationaryBubblePreglue_smooth (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (stripMap (stationaryBubblePreglue hω b node hε)) closedStrip :=
  compactifiedMap_smooth hω (stationaryBubbleDisc b) node hε

/-- The entire original output chord occupies the negative end. -/
theorem stationaryBubblePreglue_atOutput (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    stationaryBubblePreglue hω b node hε (chordStart, t) = output.val t :=
  compactifiedMap_atOutput hω (stationaryBubbleDisc b) node hε t

/-- The original face equality gives the entire original input chord at the positive end. -/
theorem stationaryBubblePreglue_atInput (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    stationaryBubblePreglue hω b node hε (chordFinish, t) = input.val t :=
  (compactifiedMap_atInput hω (stationaryBubbleDisc b) node hε t).trans
    (congrArg (fun y : D.Generators X Y ↦ y.val t) b.property).symm

/-- The complete lower edge has its original label, including both corners. -/
theorem stationaryBubblePreglue_atLower (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    stationaryBubblePreglue hω b node hε (s, chordStart) ∈ L X :=
  compactifiedMap_atLower hω (stationaryBubbleDisc b) node hε s

/-- The complete upper edge has its original label, including both corners. -/
theorem stationaryBubblePreglue_atUpper (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    stationaryBubblePreglue hω b node hε (s, chordFinish) ∈ L Y :=
  compactifiedMap_atUpper hω (stationaryBubbleDisc b) node hε s

/-- The same trial map is exactly the original full stationary chord away from the node. -/
theorem stationaryBubblePreglue_eq_chord_of_far (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (hfar : 1 / 4 ≤ |p.1 - node|) :
    stripMap (stationaryBubblePreglue hω b node hε) p = output.val (chordParameter p.2) := by
  rw [stationaryBubblePreglue_stripMap hω b node hε hp]
  exact physicalMap_eq_chord_of_far hω (stationaryBubbleDisc b) node ε hp hfar

/-- The original inverse pair flow recovers the same disc and mark everywhere on the strip. -/
theorem stationaryBubblePreglue_reverseFlow (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    chordFlow (D.pairData X Y) p.2 (sideTime (stationaryBubbleSide b))
      (stripMap (stationaryBubblePreglue hω b node hε) p) =
        (stationaryBubbleDisc b).disc
          (((stationaryBubbleDisc b).mark : ℂ) *
            discCoordinate (stationaryBubbleSide b) node ε p) := by
  rw [stationaryBubblePreglue_stripMap hω b node hε hp, physicalMap_reverseFlow hω]
  rfl

/-- The scaled core recovers this same original marked disc exactly in the original flow frame. -/
theorem stationaryBubblePreglue_rescaled_core (hω : form.IsNondegenerate)
    (b : StationaryBubbleAt D J μ X Y input output)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow (D.pairData X Y)
      (rescaledPoint (stationaryBubbleSide b) node ε z).2
      (sideTime (stationaryBubbleSide b))
      (stripMap (stationaryBubblePreglue hω b node hε)
        (rescaledPoint (stationaryBubbleSide b) node ε z)) =
      (stationaryBubbleDisc b).disc
        (((stationaryBubbleDisc b).mark : ℂ) * standardCayley z) := by
  rw [stationaryBubblePreglue_stripMap hω b node hε
    (rescaledPoint_mem_closedStrip (stationaryBubbleSide b) node hε hz hcore)]
  exact physicalMap_rescaled_core hω (stationaryBubbleDisc b) node hε z hcore

end JainFirst.NativeDiscFacePreglue
