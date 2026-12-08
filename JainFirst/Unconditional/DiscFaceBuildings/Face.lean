module

public import JainFirst.Unconditional.DiscFaceBuildings.Independence
public import JainFirst.Unconditional.Extraction.BuildingAccounting
public import JainFirst.Floer.V2.Bubbling
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling

/-!
# One native building for every minimal-disc face

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

Let `D` be a native geometry with label structures `J` and Maslov functions `μ` satisfying
`DiscFaceInputs D J μ` (the unary marked data are the explicit strip data, the labels are closed, the
frozen structure of every pair datum at strip time `0` / `1` is the structure of the first / second
label, and `μ a 0 ≠ 2`; these are published facts for the required families, see `Main`).

For a stationary-bubble face `f : Floer.V2.StationaryBubbleAt D J μ a b input z` (a Maslov-two
evaluation-fibre element on the first label at `z(0)`, `Sum.inl`, or on the second label at `z(1)`,
`Sum.inr`, with `input = z`):

* `faceFibre f`: its label, evaluation point and fibre element; `faceUpper f`: its side (`false` for
  the first label); `faceSideIndex f`: the boundary arc of a unary domain carrying it;
* `FaceRep f`: the normalized representatives of `f` (mark `1`, same class and quotient point);
* `faceData hI f d q v`: the stationary strip at `z` filled on `d`, with `v` attached by the flags
  `(q, 1)`; `faceData_valid`: valid for every `d`, every `q` on the side of `f`, every `v`;
* `faceBuildingAt hI f`: ONE full building; `faceData_mk`: every `faceData hI f d q v` represents it
  (independence of `d`, `q`, `v`), through one generating step `faceData_reparametrizes`;
* `discFaceBuilding hI`: the single assignment on `Floer.V2.StationaryBubbles D J μ n X x z`;
  `discFaceBuilding_faceRealization` (the published `FaceRealization` clause) and
  `discFaceBuilding_class` (class `stationaryBubbleClass f`), and `discFaceBuilding_hstat` (the
  stationary hypothesis of `Extraction.gate3Accepted_of_assembled`).
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The inputs of the face buildings: the unary marked data are the explicit strip data, the labels
are closed, the frozen structure of every pair datum at strip time `0` (resp. `1`) is the structure of
the first (resp. second) label, and the zero class does not have Maslov index two. -/
structure DiscFaceInputs : Prop where
  /-- The unary marked data are the explicit strip data of the pairs. -/
  markedStripData : UnaryMarkedStripData D
  /-- The labels are closed. -/
  closed : ∀ a, IsClosed (L a)
  /-- The frozen structure at strip time `0` is that of the first label. -/
  lower : ∀ (a b : O) (y : M),
    (D.pairData a b).complexStructure.tangentEndomorphism (0, y) = (J a).toEndomorphism y
  /-- The frozen structure at strip time `1` is that of the second label. -/
  upper : ∀ (a b : O) (y : M),
    (D.pairData a b).complexStructure.tangentEndomorphism (1, y) = (J b).toEndomorphism y
  /-- The zero class does not have Maslov index two. -/
  maslov_zero : ∀ a, μ a 0 ≠ 2

variable {D J μ}

/-! ### The attached fibre element of a face -/

/-- The literal data of a stationary-bubble face: its labelled fibre summand and the equality of the
two chords (an identity bridge onto the non-exposed published carrier). -/
@[no_expose] def bubbleData {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    {_u : MaslovTwoEvaluationFiber (J a) (μ a) ⟨z.val chordStart, z.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩ // input = z} :=
  f

/-- The face with a given labelled fibre summand. -/
@[no_expose] def bubbleOfData {a b : O} {input z : D.Generators a b} (h : input = z)
    (u : MaslovTwoEvaluationFiber (J a) (μ a) ⟨z.val chordStart, z.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩) :
    Floer.V2.StationaryBubbleAt D J μ a b input z :=
  ⟨u, h⟩

theorem bubbleData_ofData {a b : O} {input z : D.Generators a b} (h : input = z)
    (u : MaslovTwoEvaluationFiber (J a) (μ a) ⟨z.val chordStart, z.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩) :
    (bubbleData (bubbleOfData (D := D) h u)).val = u := by
  rfl

/-- Every face is `bubbleOfData` of its data. -/
theorem bubbleOfData_data {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    bubbleOfData (bubbleData f).property (bubbleData f).val = f := by
  rfl

/-- The label, the evaluation point and the Maslov-two fibre element of a stationary-bubble face. -/
def faceFibre {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    Σ l : O, Σ p : L l, MaslovTwoEvaluationFiber (J l) (μ l) p :=
  match (bubbleData f).val with
  | .inl u => ⟨a, ⟨z.val chordStart, z.property.1⟩, u⟩
  | .inr u => ⟨b, ⟨z.val chordFinish, z.property.2.1⟩, u⟩

/-- The side of a face: `false` for a disc on the first label (`Sum.inl`), `true` for the second. -/
def faceUpper {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : Bool :=
  match (bubbleData f).val with
  | .inl _ => false
  | .inr _ => true

/-- The boundary arc of a unary domain on the side of the face: `side 1` (strip time `0`) for the
first label, `side 0` (strip time `1`) for the second. -/
def faceSideIndex {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : Fin 2 :=
  sideIndex (faceUpper f)

theorem faceFibre_label {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    (faceFibre f).1 = sideLabel a b (faceUpper f) := by
  rcases f with ⟨u | u, h⟩ <;> rfl

theorem faceFibre_point {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    ((faceFibre f).2.1 : M) = z.val (sideEnd (faceUpper f)) := by
  rcases f with ⟨u | u, h⟩ <;> rfl

/-- **The first-label side.** A disc on the first label lies on the arc `side 1` of strip time `0`,
attached at the start `z(0)` of the chord, with the label and fibre element of the face. -/
theorem face_inl {a b : O} {input z : D.Generators a b}
    (u : MaslovTwoEvaluationFiber (J a) (μ a) ⟨z.val chordStart, z.property.1⟩) (h : input = z) :
    faceUpper (bubbleOfData (D := D) h (.inl u)) = false ∧
      faceSideIndex (bubbleOfData (D := D) h (.inl u)) = 1 ∧
      faceFibre (bubbleOfData (D := D) h (.inl u)) = ⟨a, ⟨z.val chordStart, z.property.1⟩, u⟩ ∧
      sideTime false = 0 ∧ sideEnd false = chordStart := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The second-label side.** A disc on the second label lies on the arc `side 0` of strip time `1`,
attached at the end `z(1)` of the chord, with the label and fibre element of the face. -/
theorem face_inr {a b : O} {input z : D.Generators a b}
    (u : MaslovTwoEvaluationFiber (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩)
    (h : input = z) :
    faceUpper (bubbleOfData (D := D) h (.inr u)) = true ∧
      faceSideIndex (bubbleOfData (D := D) h (.inr u)) = 0 ∧
      faceFibre (bubbleOfData (D := D) h (.inr u)) = ⟨b, ⟨z.val chordFinish, z.property.2.1⟩, u⟩ ∧
      sideTime true = 1 ∧ sideEnd true = chordFinish := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The normalized representatives of a face: marked discs of its fibre element with mark `1`. -/
abbrev FaceRep {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :=
  NormalizedRep (faceFibre f).2.2

/-- The normalization of the chosen representative of the face's fibre element. -/
def faceRepOut {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : FaceRep f :=
  normalizedOut (faceFibre f).2.2

/-- The reference normalized representative is the chosen marked representative `Quotient.out` of the
face's fibre element (the representative of `NativeDiscFacePreglue.fibreRepresentative`), normalized
together with its map: `w ↦ u (m w)` with `m` its actual mark, and mark `1`. -/
theorem faceRepOut_spec {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    (faceRepOut f).val = normalizeMarked (Quotient.out (faceFibre f).2.2.2.val) ∧
      ∀ w : ℂ, (faceRepOut f).val.map.val w =
        (Quotient.out (faceFibre f).2.2.2.val).map.val
          (markPoint (Quotient.out (faceFibre f).2.2.2.val) * w) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-! ### The face data and their validity -/

/-- **The parametrized face data**: the stationary strip at the chord of `f` filled on `d`, with the
normalized representative `v` of `f` attached by the node flags `(q, 1)`. -/
def faceData (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) (q : ℂ)
    (v : FaceRep f) : FullBuildingData D J :=
  discFaceData D J hI.markedStripData hI.closed z d q (faceFibre f).1 v.val.map

/-- The frozen structure at the strip time of the face's side is the structure of its label. -/
theorem faceStructure (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (y : M) :
    (D.pairData a b).complexStructure.tangentEndomorphism (sideTime (faceUpper f), y) =
      (J (faceFibre f).1).toEndomorphism y := by
  rcases f with ⟨u | u, h⟩
  · exact hI.lower a b y
  · exact hI.upper a b y

/-- **Validity.** For every unary domain `d`, every point `q` of the arc of `d` on the side of `f`
(a nonpuncture boundary point) and every normalized representative `v` of `f`, the face data are a
valid parametrized building. -/
theorem faceData_valid (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) :
    (faceData hI f d q v).Valid D J :=
  discFaceData_valid D J hI.markedStripData hI.closed z d hq (faceFibre_label f) v.val.map
    ((normalizedRep_apply_one v).trans (faceFibre_point f)) (faceStructure hI f)
    (normalizedRep_nonconstant (hI.maslov_zero _) v)

/-- The face data as a parametrized building. -/
def faceParametrized (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) : ParametrizedBuilding D J :=
  ⟨faceData hI f d q v, faceData_valid hI f d hq v⟩

/-! ### The one building of a face and its independence -/

/-- The flag of the reference choice: the boundary point of strip length `0` on the side. -/
def referenceFlag (upper : Bool) : ℂ := unaryFullStripChart canonicalDomain (0, sideTime upper)

theorem referenceFlag_mem (upper : Bool) :
    referenceFlag upper ∈ canonicalDomain.side (sideIndex upper) := by
  cases upper
  · exact (unaryFullStripChart_sides canonicalDomain 0).1
  · exact (unaryFullStripChart_sides canonicalDomain 0).2

/-- **The one full building `b_f` of a face**: the class of the face data on the canonical unary
domain, the reference flag on the side of `f` and the normalized chosen representative of `f`. -/
def faceBuildingAt (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : FullBuilding D J :=
  Quotient.mk (buildingSetoid D J)
    (faceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) (faceRepOut f))

/-- **One generating step of the building quotient between any two face data of the same face**: the
strip translation on the root and the Möbius extension of the disc reparametrization on the disc. -/
theorem faceData_reparametrizes (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) {d d' : PolygonDomain 1} {q q' : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (hq' : q' ∈ d'.side (faceSideIndex f))
    (v v' : FaceRep f) :
    BuildingReparametrizes D J (faceParametrized hI f d hq v) (faceParametrized hI f d' hq' v') := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_reparam_of_normalized (v.property.1.trans v'.property.1.symm)
    v.property.2 v'.property.2
  exact discFaceData_reparametrizes D J hI.markedStripData hI.closed z hq hq' v.val.map
    v'.val.map φ hφ hφ1 (v.val.class_eq.trans v'.val.class_eq.symm) _ _

/-- **Independence.** Every face data — any unary domain `d`, any point `q` of the arc on the side of
`f`, any normalized representative `v` — represents the one building `faceBuildingAt hI f`. -/
theorem faceData_mk (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) :
    Quotient.mk (buildingSetoid D J) (faceParametrized hI f d hq v) = faceBuildingAt hI f :=
  Quotient.sound (Relation.EqvGen.rel _ _ (faceData_reparametrizes hI f hq _ v (faceRepOut f)))

/-- The full building of a face does not depend on the unary domain, the flag on the side of the face
or the normalized representative. -/
theorem faceData_mk_eq (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) {d d' : PolygonDomain 1} {q q' : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (hq' : q' ∈ d'.side (faceSideIndex f))
    (v v' : FaceRep f) :
    (Quotient.mk (buildingSetoid D J) (faceParametrized hI f d hq v) : FullBuilding D J) =
      Quotient.mk (buildingSetoid D J) (faceParametrized hI f d' hq' v') :=
  (faceData_mk hI f d hq v).trans (faceData_mk hI f d' hq' v').symm

/-- Every marked representative `u` of the face's fibre element, normalized together with its map
(`normalizeMarked`), gives face data of the same building. -/
theorem faceData_mk_ofRep (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (u : MarkedDisc (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val) =
      (faceFibre f).2.2.2.val) :
    Quotient.mk (buildingSetoid D J)
        (faceParametrized hI f d hq (NormalizedRep.ofRep (faceFibre f).2.2 u hu)) =
      faceBuildingAt hI f :=
  faceData_mk hI f d hq _

/-! ### Realization and class -/

/-- The energy of the face building is the area of its disc (the stationary strip has energy `0`). -/
theorem faceParametrized_energy (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) :
    (faceParametrized hI f d hq v).energy D J = v.val.map.val.area form := by
  change ∑ v' : Fin 2, ((faceData hI f d q v).component v').energy D J = _
  rw [Fin.sum_univ_two]
  change (stationaryFill D hI.markedStripData hI.closed z d).solution.energy +
    v.val.map.val.area form = _
  rw [stationaryFill_energy, zero_add]

/-- The class of the face data: the class of the attached disc (the stationary strip has class `0`). -/
theorem faceParametrized_class (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f) :
    (faceParametrized hI f d hq v).class D J =
      JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 (faceFibre f).2.2.1.val := by
  change ∑ v' : Fin 2, ((faceData hI f d q v).component v').class D J = _
  rw [Fin.sum_univ_two]
  change (stationaryFill D hI.markedStripData hI.closed z d).normalizedPolygonClassWithLabels L
      (FloerGeometry.sideLabels ![a, b]) +
    JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 v.val.map.val.relClass = _
  rw [stationaryFill_class, zero_add, v.val.class_eq]

/-- **The class of the face building** is the class of the attached disc. -/
theorem faceBuildingAt_class (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    (faceBuildingAt hI f).class D J =
      JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 (faceFibre f).2.2.1.val := by
  rw [faceBuildingAt, fullBuilding_class_mk, faceParametrized_class]

/-- The face of arity one, read as a face of its two labels (an identity bridge onto the non-exposed
published carrier). -/
@[no_expose] def bubblesAt {X : Fin 2 → O} {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    Floer.V2.StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z :=
  f

/-- There are no stationary-bubble faces outside arity one. -/
theorem bubbles_isEmpty {n : ℕ} (hn : n ≠ 1) {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} :
    IsEmpty (Floer.V2.StationaryBubbles D J μ n X x z) := by
  match n, hn with
  | 0, _ => exact ⟨fun f ↦ PEmpty.elim f⟩
  | _ + 2, _ => exact ⟨fun f ↦ PEmpty.elim f⟩

variable (μ) in
/-- **The single assignment of full buildings to stationary-bubble faces** (only arity one has such
faces). -/
def discFaceBuilding (hI : DiscFaceInputs D J μ) :
    ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J
  | 1, _, _, _, f => faceBuildingAt hI (bubblesAt f)
  | 0, _, _, _, f => ((bubbles_isEmpty (by decide)).false f).elim
  | _ + 2, _, _, _, f => ((bubbles_isEmpty (by omega)).false f).elim

theorem discFaceBuilding_one (hI : DiscFaceInputs D J μ) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    discFaceBuilding μ hI 1 X x z f = faceBuildingAt hI (bubblesAt f) := by
  rfl

/-- **`b_f` realizes `f`**: the published face-realization predicate of the stationary branch. -/
theorem discFaceBuilding_faceRealization (hI : DiscFaceInputs D J μ) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    FaceRealization D J μ X x z (Sum.inr f) (discFaceBuilding μ hI 1 X x z f) := by
  unfold FaceRealization
  refine ⟨faceParametrized hI (bubblesAt f) canonicalDomain (referenceFlag_mem _)
    (faceRepOut (bubblesAt f)), rfl, rfl, rfl, 0, 1, (show (0 : Fin 2) ≠ 1 by decide), ?_⟩
  unfold RepresentsStationaryBubble
  refine ⟨stationaryFill_energy D _ _ z _, rfl, ?_⟩
  rcases f with ⟨u | u, h⟩
  · unfold RepresentsDiscFibre
    let F := bubblesAt (D := D) (J := J) (μ := μ) (X := X) (x := x) (z := z) ⟨.inl u, h⟩
    exact ⟨(faceRepOut F).val, (faceRepOut F).property.1, rfl⟩
  · unfold RepresentsDiscFibre
    let F := bubblesAt (D := D) (J := J) (μ := μ) (X := X) (x := x) (z := z) ⟨.inr u, h⟩
    exact ⟨(faceRepOut F).val, (faceRepOut F).property.1, rfl⟩

/-- **`b_f` has class `stationaryBubbleClass f`.** -/
theorem discFaceBuilding_class (hI : DiscFaceInputs D J μ) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (f : Floer.V2.StationaryBubbles D J μ 1 X x z) :
    (discFaceBuilding μ hI 1 X x z f).class D J =
      Floer.V2.stationaryBubbleClass D J μ 1 X x z f := by
  rw [discFaceBuilding_one, faceBuildingAt_class]
  rcases f with ⟨u | u, h⟩ <;> rfl

/-- **The stationary hypothesis of `Extraction.gate3Accepted_of_assembled`**, for the assignment
`discFaceBuilding μ hI`, in every positive arity. -/
theorem discFaceBuilding_hstat (hI : DiscFaceInputs D J μ) :
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (f : Floer.V2.StationaryBubbles D J μ n X x z),
      FaceRealization D J μ X x z (Sum.inr f) (discFaceBuilding μ hI n X x z f) ∧
        (discFaceBuilding μ hI n X x z f).class D J =
          Floer.V2.stationaryBubbleClass D J μ n X x z f
  | 1, _, X, x, z, f => ⟨discFaceBuilding_faceRealization hI X x z f,
      discFaceBuilding_class hI X x z f⟩
  | 0, h, _, _, _, _ => absurd h (lt_irrefl 0)
  | _ + 2, _, _, _, _, f => ((bubbles_isEmpty (by omega)).false f).elim

end JainFirst.Unconditional.DiscFaceBuildings
