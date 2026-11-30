module

public import JainFirst.Floer.PerturbationConditions
public import JainFirst.Floer.CliffordTorus
public import JainFirst.Floer.GraphModelReduction
public import JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.Cards.BookkeepingPerturbation

/-!
# Three geometric labels and a test against the empty-curve construction

The vertex constraint, edge constraint and Clifford torus lie in the same sphere product.
Replacing all polygon one-forms by zero while keeping a nonzero end Hamiltonian fails the
actual end-matching equation. This obstruction precedes every count or mirror comparison.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V2

/-- The three geometric boundary conditions used by the graph argument. -/
inductive Label
  /-- Product of vertex trines. -/
  | vertex
  /-- Product of edge antidiagonals. -/
  | edge
  /-- Product of equators. -/
  | torus
  deriving DecidableEq

instance : Fintype Label where
  elems := {.vertex, .edge, .torus}
  complete x := by cases x <;> simp

/-- The actual three Lagrangians in the common ambient sphere product. -/
def graphLabels {V E : Type} [Fintype E] (G : Graph V E) :
    Label → Set (Dart E → UnitSphere)
  | .vertex => G.vertexConstraint
  | .edge => Graph.edgeConstraint E
  | .torus => cliffordTorus (Dart E)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Repeating a geometric label changes its brane decoration, without introducing a new
Lagrangian or independent polygon perturbations. In particular `Option Label` can distinguish
the universal torus from the critical torus while using this one three-label geometry. -/
def pullbackGeometry (D : FloerGeometry (form := form) L) {P : Type} (f : P → O) :
    FloerGeometry (form := form) (L ∘ f) where
  pairData X Y := D.pairData (f X) (f Y)
  polygonData n X d := D.polygonData n (f ∘ X) d
  expand n X d := D.expand n (f ∘ X) d
  degree X Y := D.degree (f X) (f Y)

/-- Naturality of the actual positive-arity perturbation one-form and target structure
under changes of marked-disc coordinates. One- and two-punctured unstable domains require
separate conventions; the uncurved category uses only arities at least one. -/
def PositiveAutEquivariance (D : FloerGeometry (form := form) L) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O) (d e : PolygonDomain (n + 1))
    (f : DiscAutomorphism),
    (∀ i, f.toFun (d.puncture i) = e.puncture i) →
    ∀ z ∈ openDisc, ∀ x : M,
      (∀ v : ℂ,
        let df := fderiv ℝ f.toFun z v
        df.re * (D.polygonData (n + 1) X e).hamiltonianReal (f.toFun z) x +
          df.im * (D.polygonData (n + 1) X e).hamiltonianImag (f.toFun z) x =
          v.re * (D.polygonData (n + 1) X d).hamiltonianReal z x +
            v.im * (D.polygonData (n + 1) X d).hamiltonianImag z x) ∧
      ((D.polygonData (n + 1) X e).complexStructure (f.toFun z)).toEndomorphism x =
        ((D.polygonData (n + 1) X d).complexStructure z).toEndomorphism x

/-- Necessary perturbation conditions, all stated on the actual datum. This is only a core:
regularity, smooth dependence on domains and compatibility with analytic gluing remain to
be added before it can serve as an honest Floer construction. -/
def PerturbationCore (D : FloerGeometry (form := form) L) : Prop :=
  D.MatchesEnds ∧ D.ZeroBoundaryPerturbation ∧ PositiveAutEquivariance D

/-- With vanishing polygon one-forms, end matching forces every end Hamiltonian to vanish
on the whole chord interval. The proof uses the imaginary strip tangent, so it does not
depend on a choice of coordinates or on the existence of any solution. -/
theorem endHamiltonian_eq_zero_of_zeroPolygon (D : FloerGeometry (form := form) L)
    (h : D.zeroPolygonHamiltonian.MatchesEnds) (X Y : O) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
    (D.pairData X Y).hamiltonian (t, x) = 0 := by
  let path : Fin 2 → O := ![X, Y]
  let domain : PolygonDomain 1 :=
    { angle := ![0, Real.pi]
      angle_nonneg := by intro i; fin_cases i <;> simp [Real.pi_pos.le]
      angle_lt := by
        intro i
        fin_cases i <;> simp <;> linarith [Real.pi_pos]
      ordered := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Real.pi_pos] }
  have hz : (0, t) ∈ endHalfStrip (decide ((0 : Fin 2) = 0)) := ⟨le_refl _, ht⟩
  have hm := (h 1 path domain 0 (0, t) hz x).1 (0, 1)
  change _ * 0 + _ * 0 = 1 * (D.pairData X Y).hamiltonian (t, x) at hm
  simpa using hm.symm

/-- The specific degenerate datum obtained by zeroing every polygon one-form fails end
matching whenever one retained chord Hamiltonian has a nonzero value in strip time. -/
theorem zeroPolygonHamiltonian_not_matchesEnds (D : FloerGeometry (form := form) L)
    (X Y : O) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M)
    (hH : (D.pairData X Y).hamiltonian (t, x) ≠ 0) :
    ¬ D.zeroPolygonHamiltonian.MatchesEnds :=
  fun h ↦ hH (endHamiltonian_eq_zero_of_zeroPolygon D h X Y t ht x)

/-- The empty-curve construction in the audit already violates a necessary geometric
condition, independently of its vacuous count identities. -/
theorem zeroPolygonHamiltonian_not_perturbationCore (D : FloerGeometry (form := form) L)
    (X Y : O) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M)
    (hH : (D.pairData X Y).hamiltonian (t, x) ≠ 0) :
    ¬ PerturbationCore D.zeroPolygonHamiltonian :=
  fun h ↦ zeroPolygonHamiltonian_not_matchesEnds D X Y t ht x hH h.1

/-- The audit's stronger degeneracy condition also fails: for a nonempty self-boundary,
vanishing polygon one-forms cannot match pair data having no constant self-chords. -/
theorem zeroPolygonHamiltonian_not_matchesEnds_of_no_constant_self
    (D : FloerGeometry (form := form) L) (X : O) (p : L X)
    (hno : ∀ c : D.Generators X X,
      ∃ s t : ChordInterval, c.val s ≠ c.val t) :
    ¬ D.zeroPolygonHamiltonian.MatchesEnds := by
  intro h
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun y ↦ (D.pairData X X).hamiltonian (t, y)) = fun _ ↦ 0 :=
    funext fun y ↦ endHamiltonian_eq_zero_of_zeroPolygon D h X X t ht y
  let c : D.Generators X X :=
    ⟨ContinuousMap.const _ p.val, p.property, p.property,
      contMDiff_const.contMDiffOn, fun t ht ↦ by
        rw [hzero t (Ioo_subset_Icc_self ht), SmoothTwoForm.hamiltonianVectorField_const]
        change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ p.val) t (1 : ℝ) = 0
        rw [mfderiv_const]
        rfl⟩
  obtain ⟨s, t, hst⟩ := hno c
  exact hst rfl

end JainFirst.Floer.V2
