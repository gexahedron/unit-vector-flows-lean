module

public import JainFirst.Pairwise.NativeOrdinaryCurvedParity
public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts
public import JainFirst.Pairwise.FiniteStageCountEndpoint
public import JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.GraphVertexRoundWeights
import all JainFirst.Pairwise.GraphStageDiscDegrees

/-!
# The curved identity for the same original ordinary-stage counts

For a retained regular ordinary member, the generators and rigid fibres
below are the complete original finite carriers.  The prescribed boundary
consists of every matching pair of isolated native orbits and, only when
the full end chords coincide, the complete original Maslov-two evaluation
fibres at the lower and upper endpoints of that chord.

The boundary label is an integral class in the original two-label group:
the sum of the two strip classes, or the actual lower/upper disc insertion.
Its coefficient is proved to be the original matrix product or original
background-brane disc weight, before imposing any compactification.

The remaining geometric premise asks for a genuine compact Hausdorff
one-manifold compactifying each class of the actual retained index-two
native quotient, with exactly this labelled boundary.  From that premise
the standard even-boundary theorem gives the curved identity.  The already
proved same-member potential cancellation then gives square zero.  Neither
the matrix square nor the weighted boundary identity is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators Classical ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCurved

open Floer Floer.V4 Floer.SplitProduct GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageFixedIndexEnergyExponentInst

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  {stage : Finset E} (hs : stage ≠ ∅)

local notation "Chord" => mixedStageChord G (P.data stage) stage
local notation "C" => NativeRestoredStage.retainedRegular_properStageCounts
  G φ P hw hRegular stage hs

/-- The point on the original lower brane at the beginning of the full chord. -/
def lowerPoint (x : Chord) : G.vertexConstraint := ⟨x.val chordStart, x.property.1⟩

/-- The point on the original upper brane at the end of the same full chord. -/
def upperPoint (x : Chord) : edgeStage stage := ⟨x.val chordFinish, x.property.2.1⟩

/-- The complete original lower Maslov-two evaluation fibre, with its
actual frozen ordinary structure and determinant Maslov function. -/
abbrev LowerDisc (x : Chord) :=
  MaslovTwoEvaluationFiber ((P.data stage).complexStructure.freezeSmooth 0)
    (mixedStageDiscMaslov G φ none) (lowerPoint G φ P x)

/-- The complete original upper Maslov-two evaluation fibre. -/
abbrev UpperDisc (x : Chord) :=
  MaslovTwoEvaluationFiber ((P.data stage).complexStructure.freezeSmooth 1)
    (mixedStageDiscMaslov G φ (some stage)) (upperPoint G φ P x)

local instance ordinaryCurvedLowerFintype (x : Chord) : Fintype (LowerDisc G φ P x) :=
  Fintype.ofFinite _

local instance ordinaryCurvedUpperFintype (x : Chord) : Fintype (UpperDisc G φ P x) :=
  Fintype.ofFinite _

/-- The original labelled integral class group, before any coefficient
specialization.  The two boundary labels remain distinct. -/
abbrev OriginalClass :=
  PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage stage))

/-- The full proposed boundary list on the original native carriers. -/
abbrev Boundary (input output : Chord) :=
  NativeOrdinaryCurvedAlgebra.Boundary (fun x y : Chord ↦ IsolatedStrip x y)
    (LowerDisc G φ P) (UpperDisc G φ P) input output

/-- The actual two-strip sum or the actual single-boundary disc
insertion in the original integral class group. -/
def boundaryClass {input output : Chord} (b : Boundary G φ P input output) :
    OriginalClass G (stage := stage) :=
  match b with
  | Sum.inl b => b.2.1.val.polygonClass + b.2.2.val.polygonClass
  | Sum.inr d => match d.val with
    | Sum.inl d => PolygonClass.disc (X := TopCat.of (Ambient E))
        (stripLabels G.vertexConstraint (edgeStage stage)) false d.1.val
    | Sum.inr d => PolygonClass.disc (X := TopCat.of (Ambient E))
        (stripLabels G.vertexConstraint (edgeStage stage)) true d.1.val

variable {K : Type} [Field K] (f : E → Kˣ)

/-- Original native strip coefficient, read on the entire isolated orbit. -/
def stripCoefficient {input output : Chord} (u : IsolatedStrip input output) : K :=
  (stageModuliWeight G φ f u.val : K)

/-- The lower coefficient uses the existing coefficient image of the
original background brane on the same full disc class. -/
def lowerCoefficient (input : Chord) (d : LowerDisc G φ P input) : K :=
  (Additive.toMul (α := Kˣ) ((unitBranes G φ f none).evaluate d.1.val) : K)

/-- The upper coefficient retains the original stage label and class. -/
def upperCoefficient (input : Chord) (d : UpperDisc G φ P input) : K :=
  (Additive.toMul (α := Kˣ) ((unitBranes G φ f (some stage)).evaluate d.1.val) : K)

/-- Weights on the actual finite list are component products and disc
brane evaluations, not a separately supplied weighting. -/
def boundaryWeight {input output : Chord} (b : Boundary G φ P input output) : K :=
  NativeOrdinaryCurvedAlgebra.boundaryWeight (fun x y : Chord ↦ IsolatedStrip x y)
    (LowerDisc G φ P) (UpperDisc G φ P) (stripCoefficient G φ P f)
    (lowerCoefficient G φ P f) (upperCoefficient G φ P f) b

/-- Evaluate the unchanged native integer edge exponents in the chosen field. -/
def evaluateClass (B : OriginalClass G (stage := stage)) : K :=
  (stripWeight f (stageExponent G φ stage B) : K)

/-- Every prescribed end weight is the character of that exact original
class.  The lower/upper disc readbacks use the actual native branes. -/
theorem boundaryWeight_eq_evaluateClass {input output : Chord}
    (b : Boundary G φ P input output) :
    boundaryWeight G φ P f b = evaluateClass G φ f (boundaryClass G φ P b) := by
  rcases b with b | ⟨d, _hdiag⟩
  · change (stripWeight f (stageExponent G φ stage b.2.1.val.polygonClass) : K) *
        (stripWeight f (stageExponent G φ stage b.2.2.val.polygonClass) : K) =
      (stripWeight f (stageExponent G φ stage
        (b.2.1.val.polygonClass + b.2.2.val.polygonClass)) : K)
    simp [map_add, stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  · cases d with
    | inl d =>
        change (Additive.toMul (α := Kˣ) ((unitBranes G φ f none).evaluate d.1.val) : K) = _
        have hEvaluate :
            Additive.toMul (α := Kˣ) ((unitBranes G φ f none).evaluate d.1.val) =
              stageVertexDiscUnitWeight G φ stage f d.1.val :=
          unitBranes_vertex_weight G φ stage f d.1.val
        exact congrArg (fun z : Kˣ ↦ (z : K)) hEvaluate
    | inr d =>
        change (Additive.toMul (α := Kˣ) ((unitBranes G φ f (some stage)).evaluate d.1.val) : K) = _
        have hEvaluate :
            Additive.toMul (α := Kˣ) ((unitBranes G φ f (some stage)).evaluate d.1.val) =
              stageUpperDiscUnitWeight G φ stage f d.1.val :=
          unitBranes_stage_weight G φ stage f d.1.val
        exact congrArg (fun z : Kˣ ↦ (z : K)) hEvaluate

/-- The finite matrix used in the boundary algebra is literally the
constructed original canonical stage matrix. -/
theorem matrix_eq_original :
    letI : ∀ x y : Chord, Fintype (IsolatedStrip x y) := (C).rigid
    NativeOrdinaryCurvedAlgebra.matrix (fun x y : Chord ↦ IsolatedStrip x y)
      (stripCoefficient G φ P f) = (C).matrixOver f := rfl

/-- Original lower potential at the actual chord endpoint. -/
def lowerPotential (input : Chord) : K :=
  discPotential ((P.data stage).complexStructure.freezeSmooth 0) (unitBranes G φ f none)
    (mixedStageDiscMaslov G φ none) (lowerPoint G φ P input)

/-- Original upper potential at the actual chord endpoint. -/
def upperPotential (input : Chord) : K :=
  discPotential ((P.data stage).complexStructure.freezeSmooth 1)
    (unitBranes G φ f (some stage)) (mixedStageDiscMaslov G φ (some stage))
    (upperPoint G φ P input)

/-- The complete lower face sum is the actual disc-potential consumer. -/
theorem sum_lowerCoefficient (input : Chord) :
    (∑ d : LowerDisc G φ P input, lowerCoefficient G φ P f input d) =
      lowerPotential G φ P f input := rfl

/-- The complete upper face sum is the actual disc-potential consumer. -/
theorem sum_upperCoefficient (input : Chord) :
    (∑ d : UpperDisc G φ P input, upperCoefficient G φ P f input d) =
      upperPotential G φ P f input := rfl

/-- The precise finite boundary sum on the original chord and strip
carriers, with actual boundary potentials and full ordered end chords. -/
theorem sum_boundaryWeight (input output : Chord) :
    letI : DecidableEq Chord := Classical.decEq _
    letI : Fintype Chord := (C).chords
    letI : ∀ x y : Chord, Fintype (IsolatedStrip x y) := (C).rigid
    (∑ b : Boundary G φ P input output, boundaryWeight G φ P f b) =
      ((C).matrixOver f * (C).matrixOver f) output input +
        if input = output then
          lowerPotential G φ P f input + upperPotential G φ P f input
        else 0 := by
  let _ : DecidableEq Chord := Classical.decEq _
  let _ : Fintype Chord := (C).chords
  let _ : ∀ x y : Chord, Fintype (IsolatedStrip x y) := (C).rigid
  exact NativeOrdinaryCurvedAlgebra.sum_boundaryWeight (fun x y : Chord ↦ IsolatedStrip x y)
    (LowerDisc G φ P) (UpperDisc G φ P) (stripCoefficient G φ P f)
    (lowerCoefficient G φ P f) (upperCoefficient G φ P f) input output

/-- Index two means the index of the unchanged retained physical section
at an actual representative of the original translation orbit. -/
def HasRetainedIndexTwo {input output : Chord} (q : StripModuli input output) : Prop :=
  ∃ u : {u : Strip (P.data stage) input output // u.Nonstationary},
    Quotient.mk (stripTranslation input output) u = q ∧
      (selectedSection G φ P hw hs u.val).linearization.index = 2

/-- The retained integer index is independent of the actual representative
of a native orbit.  This follows from physical energy invariance and the
proved original energy-index identity, without reselecting a chart or weight. -/
theorem retainedIndex_eq_of_same_orbit {input output : Chord}
    (u v : {u : Strip (P.data stage) input output // u.Nonstationary})
    (h : Quotient.mk (stripTranslation input output) u =
      Quotient.mk (stripTranslation input output) v) :
    (selectedSection G φ P hw hs u.val).linearization.index =
      (selectedSection G φ P hw hs v.val).linearization.index := by
  have he : u.val.energy = v.val.energy := by
    simpa only [StripModuli.energy_mk] using
      congrArg (fun q : StripModuli input output ↦ q.energy) h
  have hi := nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub
    G φ P hw hs u.val v.val
  rw [he, sub_self] at hi
  have hz : (((selectedSection G φ P hw hs u.val).linearization.index -
      (selectedSection G φ P hw hs v.val).linearization.index : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hi.symm).resolve_left (ne_of_gt Real.pi_pos)
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp hz)

/-- Every representative has the retained index used in the actual
interior predicate; the existential definition cannot select a different
index on the same orbit. -/
theorem hasRetainedIndexTwo_mk_iff {input output : Chord}
    (u : {u : Strip (P.data stage) input output // u.Nonstationary}) :
    HasRetainedIndexTwo G φ P hw hs (Quotient.mk (stripTranslation input output) u) ↔
      (selectedSection G φ P hw hs u.val).linearization.index = 2 := by
  constructor
  · rintro ⟨v, hv, htwo⟩
    exact (retainedIndex_eq_of_same_orbit G φ P hw hs v u hv).symm.trans htwo
  · intro htwo
    exact ⟨u, rfl, htwo⟩

/-- The actual retained index-two native quotient at one original
integral class, with its inherited native topology. -/
abbrev IndexTwoClassInterior (input output : Chord) (B : OriginalClass G (stage := stage)) :=
  {q : StripModuli input output // q.polygonClass = B ∧ HasRetainedIndexTwo G φ P hw hs q}

/-- The remaining geometric obligation: compactify the actual original
class fibre as a compact Hausdorff one-manifold with exactly the full
labelled broken/disc boundary.  This asserts no matrix or count equation. -/
def BoundaryCompactification : Prop :=
  ∀ input output : Chord,
    PSS.BoundaryCompactification (IndexTwoClassInterior G φ P hw hs input output)
      (boundaryClass G φ P (input := input) (output := output))

/-- Standard one-manifold parity proves the curved identity for the
exact original canonical matrix under its honest compactification premise. -/
theorem matrix_square_eq_diagonal_of_compactification [CharP K 2]
    (hcompact : BoundaryCompactification G φ P hw hs) :
    letI : DecidableEq Chord := Classical.decEq _
    letI : Fintype Chord := (C).chords
    (C).matrixOver f * (C).matrixOver f = Matrix.diagonal (fun input : Chord ↦
      lowerPotential G φ P f input + upperPotential G φ P f input) := by
  let _ : DecidableEq Chord := Classical.decEq _
  let _ : Fintype Chord := (C).chords
  let _ : ∀ x y : Chord, Fintype (IsolatedStrip x y) := (C).rigid
  exact NativeOrdinaryCurvedParity.matrix_square_of_compactification
    (fun x y : Chord ↦ IsolatedStrip x y) (LowerDisc G φ P) (UpperDisc G φ P)
    (stripCoefficient G φ P f) (lowerCoefficient G φ P f) (upperCoefficient G φ P f)
    (IndexTwoClassInterior G φ P hw hs) (fun _ _ ↦ boundaryClass G φ P)
    (evaluateClass G φ f) (fun _ _ b ↦ boundaryWeight_eq_evaluateClass G φ P f b) hcompact

/-- The same member's already proved potential cancellation removes the
curvature, after the actual compactification premise supplies parity. -/
theorem matrix_square_eq_zero_of_compactification [CharP K 2]
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hcompact : BoundaryCompactification G φ P hw hs) :
    letI : Fintype Chord := (C).chords
    (C).matrixOver f * (C).matrixOver f = 0 := by
  let _ : DecidableEq Chord := Classical.decEq _
  let _ : Fintype Chord := (C).chords
  rw [matrix_square_eq_diagonal_of_compactification G φ P hw hRegular hs f hcompact]
  have hpot : (fun input : Chord ↦
      lowerPotential G φ P f input + upperPotential G φ P f input) = 0 := by
    funext input
    exact OrdinaryNativePotentials.boundaryPotentials_cancel G φ axes F aL P stage f hflow
      (lowerPoint G φ P input) (upperPoint G φ P input)
  rw [hpot]
  change Matrix.diagonal (fun _ : Chord ↦ (0 : K)) = 0
  exact Matrix.diagonal_zero

/-- The exact differential square field of the finite-count endpoint is
derived from geometric compactification and the prescribed circulation;
no `hSquare` is an input. -/
theorem differential_square_eq_zero_of_compactification [CharP K 2]
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hcompact : BoundaryCompactification G φ P hw hs) :
    ((C).differentialOver f).comp ((C).differentialOver f) = 0 := by
  let _ : Fintype Chord := (C).chords
  change ((C).matrixOver f).mulVecLin.comp ((C).matrixOver f).mulVecLin = 0
  rw [← Matrix.mulVecLin_mul,
    matrix_square_eq_zero_of_compactification G φ P hw hRegular hs f hflow hcompact,
    Matrix.mulVecLin_zero]

end JainFirst.Pairwise.NativeOrdinaryCurved
