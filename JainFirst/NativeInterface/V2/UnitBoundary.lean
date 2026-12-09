module

public import JainFirst.NativeInterface.V2.FamilyBoundary
public import JainFirst.NativeInterface.V2.Rigid

/-!
# The marked-unit boundary ledger

The ledger is on actual native count carriers. Its exhaustiveness is imposed only after
all full graph limits have been constructed: no disc, sphere or constant stabilizer is
removed from that full carrier. A proof of the unit milestone must identify this ledger
with the entire boundary and hence prove every required bubbling/negative-index exclusion.
Ordinary strip Maslov-two bubbles remain in the separate vertex-strip milestone.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L)

/-- The exact dependent unary input tuple. -/
def unaryInputs (a b : O) (input : D.Generators a b) :
    ∀ i : Fin 1, D.Generators ((![a, b]) i.castSucc) ((![a, b]) i.succ) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact input

/-- Actual dependent two-input tuple. -/
def binaryInputs (a b c : O) (x : D.Generators a b) (y : D.Generators b c) :
    ∀ i : Fin 2, D.Generators ((![a, b, c]) i.castSucc) ((![a, b, c]) i.succ) := by
  refine Fin.cases x ?_
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact y

/-- Coordinate/count data for both unit homotopies. No analytic theorem is a field. -/
structure UnitSliceData where
  /-- Stabilized one-output unit domains. -/
  unitDomain : ∀ a, D.Generators a a → MarkedDomain 0 0 1
  /-- The actual unit-count problems. -/
  unitCount : ∀ a, D.Generators a a →
    CountProblem (form := form) (L := L) (A := UnitParameters)
  /-- Stabilized domains for the left and right homotopies. -/
  homotopyDomain : Bool → ∀ a b, D.Generators a b → D.Generators a b →
    UnitHomotopyParameters → MarkedDomain 1 1 0
  /-- Their actual native parameterized count problems. -/
  homotopyCount : Bool → ∀ a b, D.Generators a b → D.Generators a b →
    CountProblem (form := form) (L := L) (A := UnitHomotopyParameters)
  /-- Proposed cochain units, identified with the above counts in acceptance. -/
  unitCochain : ∀ a, D.Generators a a →₀ Floer.K
  /-- Proposed homotopies, likewise identified at every native matrix element. -/
  homotopy : Bool → ∀ a b, Module.End Floer.K (D.Generators a b →₀ Floer.K)

variable (U : UnitSliceData D)

/-- Exact unit-cycle boundary factors. -/
abbrev UnitCycleFaces (a : O) (output : D.Generators a a) :=
  Σ middle : D.Generators a a, (U.unitCount a middle).Rigid ×
    D.Rigid ![a, a] (unaryInputs D a a middle) output

/-- The full expected unit homotopy boundary: identity, one unit product and both
strip-breaking terms. All factors are actual native zero-dimensional count carriers. -/
inductive UnitHomotopyFaces (side : Bool) (a b : O)
    (input output : D.Generators a b)
  | identity (same : input = output)
  | leftProduct (left : side = true) (unitInput : D.Generators a a)
      (unit : (U.unitCount a unitInput).Rigid)
      (polygon : D.Rigid ![a, a, b] (binaryInputs D a a b unitInput input) output)
  | rightProduct (right : side = false) (unitInput : D.Generators b b)
      (unit : (U.unitCount b unitInput).Rigid)
      (polygon : D.Rigid ![a, b, b] (binaryInputs D a b b input unitInput) output)
  | inputBreak (middle : D.Generators a b)
      (strip : D.Rigid ![a, b] (unaryInputs D a b input) middle)
      (homotopy : (U.homotopyCount side a b middle output).Rigid)
  | outputBreak (middle : D.Generators a b)
      (homotopy : (U.homotopyCount side a b input middle).Rigid)
      (strip : D.Rigid ![a, b] (unaryInputs D a b middle) output)

variable {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
  (J : O → SmoothAlmostComplexStructure I M)
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ a, SurfaceModuli (form := form) (L := L) (P a) → RelativeClass L)

/-- An actual component representing a specified native ordinary polygon orbit. -/
def NativeOrbitComponent {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Moduli X x z) :
    Set (SurfaceComponent D J P) :=
  {c | ∃ v : BuildingComponent D J, c = .native v ∧ RepresentsOrbit D J X x z u v}

/-- An actual component representing a specified decorated native count point. -/
def CountCurveComponent {A₀ : Type} [TopologicalSpace A₀]
    (C : CountProblem (form := form) (L := L) (A := A₀))
    (u : FamilyPoint (form := form) (L := L) C.problem) :
    Set (SurfaceComponent D J P) :=
  {c | ∃ (a : A) (v : (P a).Solutions (form := form) (L := L)),
    P a = C.problem u.1 ∧ EqOn v.val u.2.out.val (C.problem u.1).surface ∧
      classOf a (Quotient.mk _ v) = C.classOf u.1 u.2 ∧ c = .decorated a v}

/-- Exact labelled component and edge representation in a full two-component building. -/
def PairBoundaryRealization (first second : Set (SurfaceComponent D J P))
    (b : SurfaceLimit (T := T) D J P classOf 1) (parentPort childPort : ℕ) : Prop :=
  ∃ c : SurfaceBuilding (T := T) D J P 1, Quotient.mk _ c = b ∧
    c.val.vertices = 2 ∧ c.val.nodes = 1 ∧
    ∃ v w e, v ≠ w ∧ c.val.component v ∈ first ∧ c.val.component w ∈ second ∧
      c.val.first e = v ∧ c.val.second e = w ∧
      c.val.link e = .breaking parentPort childPort ∧ c.val.interiorNode e = false

/-- Geometric realization of a unit-cycle face, including the actual middle chord. -/
@[no_expose] def UnitCycleFaceRealization (a : O) (output : D.Generators a a)
    (f : UnitCycleFaces D U a output) (b : SurfaceLimit (T := T) D J P classOf 1) : Prop :=
  PairBoundaryRealization D J P classOf
    (NativeOrbitComponent D J P ![a, a] (unaryInputs D a a f.1) output (rigidPoint D _ _ _ f.2.2))
    (CountCurveComponent D J P classOf (U.unitCount a f.1) f.2.1.val) b 1 0

/-- The identity endpoint is an actual stationary strip in its stabilized marked domain. -/
def StationaryMarkedComponent (a b : O) (chord : D.Generators a b) :
    Set (SurfaceComponent D J P) :=
  {c | ∃ (t : A) (u : (P t).Solutions (form := form) (L := L))
    (strip : Strip chord chord), ¬ strip.Nonstationary ∧ c = .decorated t u ∧
      classOf t (Quotient.mk _ u) = 0 ∧
      ∃ φ : (P t).surface ≃ₜ Floer.closedStrip,
        ∀ w : (P t).surface, u.val w = Floer.stripMap strip.map (φ w)}

/-- Every unit boundary tag identifies its actual component maps, not just its class. -/
@[no_expose] def UnitHomotopyFaceRealization {side : Bool} {a b : O}
    {input output : D.Generators a b} (f : UnitHomotopyFaces D U side a b input output)
    (limit : SurfaceLimit (T := T) D J P classOf 1) : Prop :=
  match f with
  | .identity _ => ∃ c : SurfaceBuilding (T := T) D J P 1,
      Quotient.mk _ c = limit ∧ c.val.vertices = 1 ∧ c.val.nodes = 0 ∧
      ∃ v, c.val.component v ∈ StationaryMarkedComponent D J P classOf a b output
  | .leftProduct _ unitInput unit polygon =>
      PairBoundaryRealization D J P classOf
        (NativeOrbitComponent D J P ![a, a, b]
          (binaryInputs D a a b unitInput input) output (rigidPoint D _ _ _ polygon))
        (CountCurveComponent D J P classOf (U.unitCount a unitInput) unit.val) limit 1 0
  | .rightProduct _ unitInput unit polygon =>
      PairBoundaryRealization D J P classOf
        (NativeOrbitComponent D J P ![a, b, b]
          (binaryInputs D a b b input unitInput) output (rigidPoint D _ _ _ polygon))
        (CountCurveComponent D J P classOf (U.unitCount b unitInput) unit.val) limit 2 0
  | .inputBreak middle strip homotopy =>
      PairBoundaryRealization D J P classOf
        (CountCurveComponent D J P classOf (U.homotopyCount side a b middle output) homotopy.val)
        (NativeOrbitComponent D J P ![a, b] (unaryInputs D a b input) middle
          (rigidPoint D _ _ _ strip))
        limit 1 0
  | .outputBreak middle homotopy strip =>
      PairBoundaryRealization D J P classOf
        (NativeOrbitComponent D J P ![a, b] (unaryInputs D a b middle) output
          (rigidPoint D _ _ _ strip))
        (CountCurveComponent D J P classOf (U.homotopyCount side a b input middle) homotopy.val)
        limit 1 0

/-- The compactified homotopy parameter is the actual closed interval. -/
def unitClosedParameter (t : UnitHomotopyParameters) : Icc (0 : ℝ) 1 :=
  ⟨t.val, t.property.1.le, t.property.2.le⟩

/-- Full native boundary and both collars for each unit cycle family. -/
def UnitCycleBoundaryAcceptance (a : O) (output : D.Generators a a)
    (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  ∃ B : CountBoundaryData D J Unit (U.unitCount a output) 1,
    B.Accepted D J (fun _ ↦ ()) p δ ∧
    ∃ e : B.Boundary D J ≃ UnitCycleFaces D U a output,
      ∀ b, UnitCycleFaceRealization D U J B.problem B.classOf a output (e b) b.val

/-- Exhaustive identity/product/breaking ledger for each of the two homotopies.
Every limit, including all bubbles in the full carrier, must appear in this ledger. -/
def UnitHomotopyBoundaryAcceptance (side : Bool) (a b : O)
    (input output : D.Generators a b) (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  ∃ B : CountBoundaryData D J (Icc (0 : ℝ) 1)
    (U.homotopyCount side a b input output) 1,
    B.Accepted D J unitClosedParameter p δ ∧
    ∃ e : B.Boundary D J ≃ UnitHomotopyFaces D U side a b input output,
      ∀ b, UnitHomotopyFaceRealization D U J B.problem B.classOf (e b) b.val ∧
        match e b with
        | .identity _ => b.val.out.val.parameter = 0
        | .leftProduct _ _ _ _ => b.val.out.val.parameter = 1
        | .rightProduct _ _ _ _ => b.val.out.val.parameter = 1
        | .inputBreak _ _ h => b.val.out.val.parameter = unitClosedParameter h.val.1
        | .outputBreak _ h _ => b.val.out.val.parameter = unitClosedParameter h.val.1

end JainFirst.NativeInterface.V2
