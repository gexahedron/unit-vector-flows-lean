module

public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.Floer.DiscPotential
import all JainFirst.Native.NativeDiscFacePreglueCompactification
import all JainFirst.Floer.DiscPotential
import all JainFirst.Floer.Disc

/-!
# Pregluings of the original Maslov-two evaluation fibres

The input is an element of the existing marked-disc evaluation fibre through
an endpoint of the original Hamiltonian chord. Its quotient representative is
chosen once, before the insertion scale, and its actual mark, holomorphic map
and integral disc class are retained. The explicit construction then supplies
the physical trial map and its certified native-square compactification.

No preglue, residual estimate, right inverse or nonlinear correction is an
input. These maps do not yet assert the Floer equation or the relative class
of a smoothing. The class theorem below identifies the inserted original
disc itself, before the separate stationary-plus-disc surgery calculation.
-/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- The original chord endpoint, valued in its original boundary label. -/
def sideChordPoint (x : HamiltonianChord A L₀ L₁) (upper : Bool) :
    sideBrane L₀ L₁ upper :=
  ⟨x.val (sideEndpoint upper), by
    cases upper
    · exact x.property.1
    · exact x.property.2.1⟩

variable {J : SmoothAlmostComplexStructure I M}
  {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}

/-- One representative of this very evaluation-fibre element, independent
of the node coordinate and the insertion scale. -/
def fibreRepresentative (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    MarkedDisc J 1 a.1.val :=
  Quotient.out a.2.val

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The chosen representative belongs to the original marked conformal quotient. -/
theorem fibreRepresentative_quotient
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    (Quotient.mk _ (fibreRepresentative a) : DiscModuli J 1 a.1.val) = a.2.val :=
  Quotient.out_eq a.2.val

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Its original mark evaluates at the original full chord endpoint. -/
theorem fibreRepresentative_at_node
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    (fibreRepresentative a).map.val ((fibreRepresentative a).mark 0) =
      x.val (sideEndpoint upper) := by
  have he : DiscModuli.eval (0 : Fin 1)
      (Quotient.mk _ (fibreRepresentative a) : DiscModuli J 1 a.1.val) =
        sideChordPoint x upper := by
    rw [fibreRepresentative_quotient]
    exact a.2.property
  exact congrArg Subtype.val he

/-- The actual attached disc of the given original evaluation-fibre element. -/
def fibreDisc (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    AttachedDisc x upper where
  disc := (fibreRepresentative a).map.val
  mark := (fibreRepresentative a).mark 0
  at_node := fibreRepresentative_at_node a

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The inserted disc is the same holomorphic disc for the original target structure. -/
theorem fibreDisc_holomorphic
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    (fibreDisc a).disc.IsHolomorphic J :=
  (fibreRepresentative a).map.property

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The inserted disc has exactly the original integral relative disc class. -/
theorem fibreDisc_class
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    (fibreDisc a).disc.relClass = a.1.val :=
  (fibreRepresentative a).class_eq

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Its original Maslov label evaluates to two. -/
theorem fibreDisc_maslov
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    μ (fibreDisc a).disc.relClass = 2 := by
  rw [fibreDisc_class]
  exact a.1.property

/-- The actual native-square trial map for this original fibre element.
Only the positive scale varies after the representative has been chosen. -/
def fibrePreglue (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) : C(ChordInterval × ChordInterval, M) :=
  compactifiedMap hω (fibreDisc a) node hε

/-- Literal readback of the fixed representative in the physical trial map. -/
theorem fibrePreglue_stripMap (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (fibrePreglue hω a node hε))
      (physicalMap (fibreDisc a) node ε) closedStrip :=
  compactifiedMap_stripMap hω (fibreDisc a) node hε

/-- Smoothness up to both physical boundary traces of the same original map. -/
theorem fibrePreglue_smooth (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (fibrePreglue hω a node hε)) closedStrip :=
  compactifiedMap_smooth hω (fibreDisc a) node hε

/-- The full original chord is retained on the negative end. -/
theorem fibrePreglue_atOutput (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    fibrePreglue hω a node hε (chordStart, t) = x.val t :=
  compactifiedMap_atOutput hω (fibreDisc a) node hε t

/-- The same full original chord is retained on the positive end. -/
theorem fibrePreglue_atInput (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    fibrePreglue hω a node hε (chordFinish, t) = x.val t :=
  compactifiedMap_atInput hω (fibreDisc a) node hε t

/-- The original lower brane, including the corners. -/
theorem fibrePreglue_atLower (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    fibrePreglue hω a node hε (s, chordStart) ∈ L₀ :=
  compactifiedMap_atLower hω (fibreDisc a) node hε s

/-- The original upper brane, including the corners. -/
theorem fibrePreglue_atUpper (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    fibrePreglue hω a node hε (s, chordFinish) ∈ L₁ :=
  compactifiedMap_atUpper hω (fibreDisc a) node hε s

/-- Outside the same fixed insertion region the physical map is exactly
the entire original stationary chord strip, for every positive scale. -/
theorem fibrePreglue_eq_chord_of_far (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (hfar : 1 / 4 ≤ |p.1 - node|) :
    stripMap (fibrePreglue hω a node hε) p = x.val (chordParameter p.2) := by
  rw [fibrePreglue_stripMap hω a node hε hp]
  exact physicalMap_eq_chord_of_far hω (fibreDisc a) node ε hp hfar

/-- In the original inverse-flow frame, the native-square trial map reads
the same original marked disc at every point of the physical strip. -/
theorem fibrePreglue_reverseFlow (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    chordFlow A p.2 (sideTime upper) (stripMap (fibrePreglue hω a node hε) p) =
      (fibreRepresentative a).map.val
        (((fibreRepresentative a).mark 0 : ℂ) * discCoordinate upper node ε p) := by
  rw [fibrePreglue_stripMap hω a node hε hp, physicalMap_reverseFlow hω]
  rfl

/-- Every closed upper-half-plane core point is an actual point of the
original closed strip after the prescribed positive rescaling. -/
theorem rescaledPoint_mem_closedStrip (upper : Bool) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    rescaledPoint upper node ε z ∈ closedStrip := by
  have hnorm : |ε * z.im| ≤ 1 / 8 := by
    have h := (Complex.abs_im_le_norm ((ε : ℂ) * z)).trans hcore
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using h
  have hlow : 0 ≤ ε * z.im := mul_nonneg hε.le hz
  have hhigh : ε * z.im ≤ 1 :=
    ((le_abs_self (ε * z.im)).trans hnorm).trans (by norm_num)
  cases upper
  · exact ⟨hlow, hhigh⟩
  · change 0 ≤ 1 - ε * z.im ∧ 1 - ε * z.im ≤ 1
    constructor <;> linarith

/-- The native-square preglue recovers the SAME original marked disc
exactly on every valid rescaled core window, in the original inverse flow. -/
theorem fibrePreglue_rescaled_core (hω : form.IsNondegenerate)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper))
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow A (rescaledPoint upper node ε z).2 (sideTime upper)
      (stripMap (fibrePreglue hω a node hε) (rescaledPoint upper node ε z)) =
        (fibreRepresentative a).map.val
          (((fibreRepresentative a).mark 0 : ℂ) * standardCayley z) := by
  rw [fibrePreglue_stripMap hω a node hε
    (rescaledPoint_mem_closedStrip upper node hε hz hcore)]
  exact physicalMap_rescaled_core hω (fibreDisc a) node hε z hcore

end JainFirst.NativeDiscFacePreglue
