module

public import JainFirst.NativeInterface.V2.UnitBoundary
public import JainFirst.NativeInterface.V2.Incidence

/-!
# The native annular ledger and its fixed generation maps

The source basis consists of actual cyclic words of native chords. The annulus has
one inner output and the ordered outer inputs of that word. Its global compactified
parameter retains the actual modulus and angular coordinates. Every boundary point
belongs to the full graph carrier, before the two nodal faces and ordinary breaking
are identified. The two boundary nodes are coupled to that same actual modulus.

No V1 declaration supplied this interface. Empty boundaries are allowed only when
there are no native degenerations; a one-node replacement of the boundary degeneration
fails `CoupledAnnularBoundary`. The maps in the final milestone are arguments, so a
new unrelated pair of maps cannot be substituted for those used in generation.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

/-- Successor in the actual cyclic list of boundary labels. -/
def annulusCyclicNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- An actual cyclic Hochschild input word, with its ordered native chord paths. -/
structure AnnulusWord where
  /-- Number of additional outer punctures after the distinguished outer puncture. -/
  additional : ℕ
  /-- Actual cyclic boundary labels. -/
  label : Fin (additional + 1) → O
  /-- Actual chord at each outer puncture. -/
  chord : ∀ i, D.Generators (label i) (label (annulusCyclicNext i))

/-- The actual closed interval coordinate of a modulus `r>1`: `r=1` and `r=∞`
become the distinct endpoints zero and one. Angular limits are retained as real values. -/
def annulusClosedParameter {n : ℕ} (q : AnnulusParameters n) :
    Icc (0 : ℝ) 1 × (Fin n → ℝ) :=
  (⟨1 - 1 / q.val.1, by
      constructor
      · have h : 1 / q.val.1 ≤ (1 : ℝ) :=
          (div_le_one (lt_trans zero_lt_one q.property.1)).mpr q.property.1.le
        linarith
      · have h := div_nonneg (by norm_num : (0 : ℝ) ≤ 1)
          (lt_trans zero_lt_one q.property.1).le
        linarith⟩, q.val.2)

/-- Coordinate data of the native annular homotopy; no analytic theorem is a field. -/
structure AnnulusSliceData (a : O) where
  /-- Actual annular equations for each word and inner output. -/
  count : ∀ w : AnnulusWord D, D.Generators a a →
    CountProblem (form := form) (L := L) (A := AnnulusParameters w.additional)
  /-- Actual incidence count; zero is allowed if this slice has no extra constraints. -/
  equations : AnnulusWord D → ℕ
  /-- Proposed homotopy, identified at every matrix element with the native counts. -/
  homotopy : (AnnulusWord D →₀ Floer.K) →ₗ[Floer.K] (D.Generators a a →₀ Floer.K)

/-- The domain is the literal modulus/angle family and its ends are the specified word.
Incidence points, if present, are actual marked points in that surface. -/
def AnnulusDomainAcceptance {a : O} (A : AnnulusSliceData D a)
    (w : AnnulusWord D) (output : D.Generators a a) : Prop :=
  ∀ q : AnnulusParameters w.additional,
    let P := (A.count w output).problem q
    P.kind = .annulus ∧ P.boundaryMarks = [] ∧ P.interiorMarks = [] ∧
      P.surface = annulusSurface q.val.1 \ {z | z ∈ P.otherPunctures} ∧
      P.interior = annulusInterior q.val.1 ∧
      P.otherPunctures = List.ofFn (fun i ↦
        (q.val.1 : ℂ) * Complex.exp ((q.val.2 i : ℂ) * Complex.I)) ∧
      P.endCount = w.additional + 2 ∧
      List.ofFn P.ends = output.val :: List.ofFn (fun i ↦ (w.chord i).val) ∧
      List.ofFn P.lowerLabel = a :: List.ofFn w.label ∧
      List.ofFn P.upperLabel = a :: List.ofFn (fun i ↦ w.label (annulusCyclicNext i)) ∧
      List.ofFn P.outgoing = true :: List.replicate (w.additional + 1) false ∧
      P.constraintCount = A.equations w ∧
      (∀ i, P.constraintPoint i ∈ P.surface) ∧
      ∃ d : MarkedDomain 2 0 0, DomainRealization (form := form) P d q.val.1

variable {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ t, SurfaceModuli (form := form) (L := L) (P t) → RelativeClass L)

/-- First degeneration: two actual disc components joined at one interior node. -/
def AnnulusInteriorFace (b : SurfaceLimit (T := T) D J P classOf 0) : Prop :=
  BoundaryShape D J P classOf 0 b 2 1 1 (fun _ ↦ 1)

/-- Second degeneration: two actual discs joined at two boundary nodes. -/
def AnnulusBoundaryFace (b : SurfaceLimit (T := T) D J P classOf 0) : Prop :=
  BoundaryShape D J P classOf 0 b 2 2 0 (fun _ ↦ 1)

/-- All remaining retained ends are actual ordinary-chord breaks off an annulus.
Both maps, the middle chord and the integral classes are retained in the full carrier. -/
def AnnulusBreakingFace (b : SurfaceLimit (T := T) D J P classOf 0) : Prop :=
  ∃ c : SurfaceBuilding (T := T) D J P 0, Quotient.mk _ c = b ∧
    c.val.vertices = 2 ∧ c.val.nodes = 1 ∧
    ∃ v u e i j, v ≠ u ∧
      (c.val.component v).euler D J P = 0 ∧
      (c.val.component u).euler D J P = 1 ∧
      c.val.link e = .breaking i j ∧ c.val.interiorNode e = false

/-- Classification of the entire full boundary, plus actual coupled modulus collars.
The collar's two smoothing coordinates are the same actual `r-1`; convergence of
both coordinate changes is already required in the full graph convergence predicate. -/
def AnnulusBoundaryAcceptance {a : O} (S : AnnulusSliceData D a)
    (w : AnnulusWord D) (output : D.Generators a a)
    (p : ℝ≥0∞) (δ : ℝ)
    (B : CountBoundaryData D J (Icc (0 : ℝ) 1 × (Fin w.additional → ℝ))
      (S.count w output) 0) : Prop :=
  B.Accepted D J annulusClosedParameter p δ ∧
    (∀ b : B.Boundary D J,
      (AnnulusInteriorFace D J B.problem B.classOf b.val ∧ b.val.out.val.parameter.1 = 1) ∨
      (AnnulusBoundaryFace D J B.problem B.classOf b.val ∧ b.val.out.val.parameter.1 = 0) ∨
      AnnulusBreakingFace D J B.problem B.classOf b.val) ∧
    ∀ b : B.Boundary D J,
      AnnulusBoundaryFace D J B.problem B.classOf b.val →
      ∃ (ε : ℝ) (hε : 0 < ε) (U : Set (S.count w output).OneDimensional), IsOpen U ∧
      ∃ e : Ioo (0 : ℝ) ε ≃ₜ U,
        let r := fun t : ℝ ↦
          if ht : t ∈ Ioo (0 : ℝ) 1 then
            (((e ⟨ε * t, by constructor <;> nlinarith [ht.1, ht.2]⟩).val.val).1).val.1
          else 2
        CoupledAnnularBoundary 2 2 (fun t ↦ r t - 1) (fun t ↦ r t - 1) ∧
        ∀ seq : ℕ → Ioo (0 : ℝ) ε,
          Tendsto (fun m ↦ (seq m).val) atTop (𝓝 0) ↔
            SurfaceLimitConverges D J B.problem B.classOf B.parameter 0
              (fun m ↦ (B.native ((e (seq m)).val.val)).1)
              (fun m ↦ (B.native ((e (seq m)).val.val)).2) b.val

variable {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ)) (TopCat.of M)}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)

/-- Weighted sum on a specified actual full-boundary stratum. -/
def CountBoundaryData.faceCount {A₀ : Type} [TopologicalSpace A₀]
    {C : CountProblem (form := form) (L := L) (A := A₀)} {χ₀ : ℤ}
    (B : CountBoundaryData D J T C χ₀) [Finite (B.Boundary D J)]
    (face : SurfaceLimit (T := T) D J B.problem B.classOf χ₀ → Prop) : Floer.K := by
  classical
  letI := Fintype.ofFinite (B.Boundary D J)
  exact ∑ b : B.Boundary D J,
    if face b.val then (twistedWeight L β (b.val.out.class D J B.problem B.classOf) : Floer.K)
    else 0

end JainFirst.NativeInterface.V2
