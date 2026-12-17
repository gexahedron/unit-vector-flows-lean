module

public import JainFirst.NativeInterface.V2.Counts
public import JainFirst.NativeInterface.V2.Gluing
public import JainFirst.NativeInterface.V2.Incidence

/-!
# Exhaustive native boundaries of decorated count families

Boundary points are *all* full graph limits of actual index-one sequences outside the
unbroken image. They are not an arbitrary list supplied by the caller. A compactification
uses precisely that carrier, its prescribed convergence, and multiplicity-one collars.
The compactified parameter is explicit; milestones fix it to the actual closed unit
interval or annular modulus/angle coordinates. Thus distinct parameter endpoints cannot
be identified merely because their maps coincide.

The stored index must be the derivative index of the actual completed CR section,
with or without the actual incidence equations, at the same exponent and weight as
the collars. Empty actual fibres remain legitimate; an unrelated zero operator or
an arbitrary integer label is not an argument that can replace this realization.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O A A₀ T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  [TopologicalSpace A] [TopologicalSpace A₀] [TopologicalSpace T]
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (C : CountProblem (form := form) (L := L) (A := A₀))
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ a, SurfaceModuli (form := form) (L := L) (P a) → RelativeClass L)
  (parameter : A → T) (expectedParameter : A₀ → T) (χ : ℤ)
  (native : FamilyPoint (form := form) (L := L) C.problem →
    Σ a, (P a).Solutions (form := form) (L := L))
  (unbroken : FamilyPoint (form := form) (L := L) C.problem → SurfaceLimit (T := T) D J P classOf χ)

/-- Inclusion in the component system preserves the actual domain, map, class and
compactified global parameter, rather than only the name of a moduli space. -/
def FamilyInclusionRealization : Prop :=
  ∀ u, P (native u).1 = C.problem u.1 ∧
    EqOn (native u).2.val u.2.out.val (C.problem u.1).surface ∧
    classOf (native u).1 (Quotient.mk _ (native u).2) = C.classOf u.1 u.2 ∧
    parameter (native u).1 = expectedParameter u.1 ∧
    ∃ b : SurfaceBuilding (T := T) D J P χ,
      Quotient.mk _ b = unbroken u ∧ b.val.parameter = expectedParameter u.1 ∧
      b.val.vertices = 1 ∧ b.val.nodes = 0 ∧
      ∃ v, b.val.component v = .decorated (native u).1 (native u).2

/-- The exhaustive boundary carrier, defined independently of any gluing image. -/
abbrev FamilyBoundary :=
  {b : SurfaceLimit (T := T) D J P classOf χ //
    b ∉ range unbroken ∧ ∃ seq : ℕ → C.OneDimensional,
      SurfaceLimitConverges D J P classOf parameter χ
        (fun m ↦ (native (seq m).val).1) (fun m ↦ (native (seq m).val).2) b}

/-- A free boundary node changes only the marking data. -/
def addFreeBoundaryMark (Q : SurfaceProblem (I := I) (M := M) (O := O)) (z : ℂ) :
    SurfaceProblem (I := I) (M := M) (O := O) :=
  { Q with boundaryMarks := Q.boundaryMarks ++ [z] }

/-- The same actual component system is closed under adding/forgetting free nodes,
with the same coefficients and global parameter. No independent ghost datum is allowed. -/
def FreeNodeCoherence : Prop :=
  ∀ a z, z ∈ (P a).surface \ (P a).interior →
    z ∉ (P a).boundaryMarks → (∀ i, z ≠ (P a).constraintPoint i) →
    ∃ b, P b = addFreeBoundaryMark (P a) z ∧ parameter b = parameter a

/-- The actual derivative index, integral class, end data and native family topology.
The alternative is exactly the actual combined CR/incidence section, not a free index
or operator. All analytic coordinates use the supplied exponent and collar weight. -/
def CountProblem.IndexRealization (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  ∃ hp : AdmissibleExponent p,
    letI : Fact (1 ≤ p) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.1.le⟩
    (∀ a, SurfaceClassRealization (form := form) (L := L)
      (C.problem a) (C.classOf a) ∧ SurfaceEndRealization D (C.problem a)) ∧
    ∃ (branes : O → BraneData I M) (parameters equations : ℕ),
      (∀ a, (branes a).support = L a) ∧
        (FamilyAnalyticAcceptance C.problem C.classOf branes p δ parameters C.index ∨
          IncidenceAnalyticAcceptance C.problem C.classOf branes p δ
            parameters equations C.index)

/-- Across-class compactness, exhaustive full boundary, topology and collars, all on
the realized native index strata. The energy bound concerns index zero and one together. -/
def FamilyBoundaryAcceptance (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  CountProblem.IndexRealization D C p δ ∧
    FamilyInclusionRealization D J C P classOf parameter expectedParameter χ native unbroken ∧
    FreeNodeCoherence P parameter ∧
    NativeInterface.EnergyIndexBoundAcceptance
      (fun u : FamilyPoint (form := form) (L := L) C.problem ↦
        surfaceEnergy C.problem u.1 u.2.out) C.index 0 1 ∧
    SurfaceExtractionAcceptance D J P classOf parameter χ
      {u | ∃ v : FamilyPoint (form := form) (L := L) C.problem, 0 ≤ C.index v ∧ C.index v ≤ 1 ∧
        u = ⟨(native v).1, Quotient.mk _ (native v).2⟩} ∧
    Finite (FamilyBoundary D J C P classOf parameter χ native unbroken) ∧
    SurfaceCompactificationAcceptance D J P classOf parameter χ
      (fun u : C.OneDimensional ↦ native u.val)
      (Sum.inl : C.OneDimensional →
        C.OneDimensional ⊕ FamilyBoundary D J C P classOf parameter χ native unbroken)
      Sum.inr
      (Sum.elim (fun u : C.OneDimensional ↦ unbroken u.val) Subtype.val)
      (fun u : C.OneDimensional ↦ C.classOf u.val.1 u.val.2)
      (fun b : FamilyBoundary D J C P classOf parameter χ native unbroken ↦
        b.val.out.class D J P classOf)

/-- Exact combinatorial shape in the full graph carrier, modulo actual reparametrization. -/
def BoundaryShape (b : SurfaceLimit (T := T) D J P classOf χ)
    (vertices nodes interiorNodes : ℕ) (euler : Fin vertices → ℤ) : Prop :=
  ∃ c : SurfaceBuilding (T := T) D J P χ, Quotient.mk _ c = b ∧
    c.val.nodes = nodes ∧
    (∑ e : Fin c.val.nodes, if c.val.interiorNode e then (1 : ℕ) else 0) = interiorNodes ∧
    ∃ v : Fin vertices ≃ Fin c.val.vertices,
      ∀ i, (c.val.component (v i)).euler D J P = euler i

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

variable {E H M O A A₀ T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  [TopologicalSpace A] [TopologicalSpace A₀] [TopologicalSpace T]
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (C : CountProblem (form := form) (L := L) (A := A₀))
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ a, SurfaceModuli (form := form) (L := L) (P a) → RelativeClass L)
  (parameter : A → T) (χ : ℤ)
  (native : FamilyPoint (form := form) (L := L) C.problem →
    Σ a, (P a).Solutions (form := form) (L := L))
  (unbroken : FamilyPoint (form := form) (L := L) C.problem → SurfaceLimit (T := T) D J P classOf χ)

/-- Uniform comparison of the actual growing first-jet norms over each entire collar. -/
def FamilyCollarNormAcceptance (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧
    ∀ b : FamilyBoundary D J C P classOf parameter χ native unbroken,
      ∃ (ε : ℝ) (U : Set C.OneDimensional), 0 < ε ∧ IsOpen U ∧
      ∃ e : Ioo (0 : ℝ) ε ≃ₜ U,
        let point := fun t ↦ native (e t).val.val
        ∃ (S : Ioo (0 : ℝ) ε → SobolevData)
          (F G : ∀ t w, TangentSpace I ((point t).2.val w) ≃L[ℝ] E),
          (∀ t, SurfaceNormRealization (P (point t).1) (S t) δ) ∧
          (∀ a : ℕ → Ioo (0 : ℝ) ε,
            Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) ↔
              SurfaceLimitConverges D J P classOf parameter χ
                (fun m ↦ (point (a m)).1) (fun m ↦ (point (a m)).2) b.val) ∧
          (∀ seq : ℕ → C.OneDimensional,
            SurfaceLimitConverges D J P classOf parameter χ
              (fun m ↦ (native (seq m).val).1) (fun m ↦ (native (seq m).val).2) b.val →
              ∀ᶠ m in atTop, seq m ∈ U) ∧
          ∃ K : ℝ, 0 < K ∧ ∀ t w, w ∈ (P (point t).1).surface → ∀ v : E × E × E,
            let A := fun w ↦ (G t w).toContinuousLinearMap.comp
              (F t w).symm.toContinuousLinearMap
            let jet := (A w v.1,
              A w v.2.1 + fderivWithin ℝ A (P (point t).1).surface w ((S t).first w) v.1,
              A w v.2.2 + fderivWithin ℝ A (P (point t).1).surface w ((S t).second w) v.1)
            ContDiffOn ℝ ∞ A (P (point t).1).surface ∧
            ‖jet‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖jet‖

/-- Data of a proposed compactification, with all component problems and inclusions.
No field is a compactness, regularity or gluing theorem. -/
structure CountBoundaryData (T : Type) [TopologicalSpace T]
    (C : CountProblem (form := form) (L := L) (A := A₀)) (χ : ℤ) where
  /-- Parameter space for every decorated component, including bubbled strata. -/
  componentParameter : Type
  /-- Topology of the actual component parameters. -/
  [componentTopology : TopologicalSpace componentParameter]
  /-- Actual component equations. -/
  problem : componentParameter → SurfaceProblem (I := I) (M := M) (O := O)
  /-- Integral class on every actual component. -/
  classOf : ∀ a, SurfaceModuli (form := form) (L := L) (problem a) → RelativeClass L
  /-- Retained global compactified parameter. -/
  parameter : componentParameter → T
  /-- Actual inclusion of each unbroken native map. -/
  native : FamilyPoint (form := form) (L := L) C.problem →
    Σ a, (problem a).Solutions (form := form) (L := L)
  /-- Its proposed full graph limit. -/
  unbroken : FamilyPoint (form := form) (L := L) C.problem →
    SurfaceLimit (T := T) D J problem classOf χ

attribute [instance] CountBoundaryData.componentTopology

variable {C χ}

/-- The entire native boundary, determined by the proposed data and fixed convergence. -/
abbrev CountBoundaryData.Boundary (B : CountBoundaryData D J T C χ) :=
  FamilyBoundary D J C B.problem B.classOf B.parameter χ B.native B.unbroken

/-- Exhaustion, realized topology, multiplicity-one collars and uniform native norms. -/
def CountBoundaryData.Accepted (B : CountBoundaryData D J T C χ)
    (expected : A₀ → T) (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  FamilyBoundaryAcceptance D J C B.problem B.classOf B.parameter expected χ
    B.native B.unbroken p δ ∧
    FamilyCollarNormAcceptance D J C B.problem B.classOf B.parameter χ
      B.native B.unbroken p δ

end JainFirst.NativeInterface.V2
