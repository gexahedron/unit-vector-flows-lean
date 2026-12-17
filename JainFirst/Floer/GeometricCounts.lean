module

public import JainFirst.Floer.PolygonFilling
public import JainFirst.Floer.NormalizedPolygonClass
public import JainFirst.Floer.ModuliCount
public import JainFirst.AInfinityCohomology

/-!
# Class-refined Floer counts and the resulting cohomology

The generators are Hamiltonian chords. The coefficient of a polygon
operation is obtained from the isolated points of the corresponding
unparametrized solution space, using the class of the compactified map.
Finiteness and the count identities are explicit hypotheses.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (L : O → Set M)

/-- The auxiliary data on pairs and on pointed domains with labelled boundary. -/
structure FloerGeometry where
  /-- The time-dependent data for the generator chords at each ordered pair. -/
  pairData : O → O → StripData form
  /-- The perturbations on each marked domain. -/
  polygonData : ∀ (n : ℕ) (_X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonData d form
  /-- The topological expansions of the strip-like ends. -/
  expand : ∀ n X d, PolygonExpansion (polygonData n X d)
  /-- The parity assignment to chord generators. -/
  degree : ∀ X Y, HamiltonianChord (pairData X Y) (L X) (L Y) → ZMod 2

namespace FloerGeometry

variable {L} (D : FloerGeometry (form := form) L)

/-- The chosen chord generators for each pair. -/
abbrev Generators (X Y : O) := HamiltonianChord (D.pairData X Y) (L X) (L Y)

/-- The sequence of labels preceding the punctures in counterclockwise order. -/
def sideLabels {n : ℕ} (X : Fin (n + 1) → O) : Fin (n + 1) → O :=
  Fin.cases (X (Fin.last n)) (fun i ↦ X i.castSucc)

/-- Chord paths at the successive punctures, with the output first. -/
def endPaths {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Fin (n + 1) → C(ChordInterval, M) :=
  Fin.cases z.val (fun i ↦ (x i).val)

variable {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Configurations with prescribed chords. For unary operations the
zero-energy stationary strips are excluded. -/
abbrev Configurations :=
  {u : Σ d : PolygonDomain n, FilledPolygon (D.expand n X d) (L ∘ sideLabels X)
      (D.endPaths X x z) // n = 1 → 0 < u.2.solution.energy}

/-- The signed polygon class of a configuration with global brane labels.
The output chord has negative coefficient on its forward parametrization. -/
def configurationClass (u : D.Configurations X x z) : ↥(PolygonClass (TopCat.of M) L) :=
  u.val.2.normalizedPolygonClassWithLabels L (sideLabels X)

/-- Forget the choice of compactified source parametrization. -/
def forgetExpansion (u : D.Configurations X x z) :
    PolygonConfigurations (D.polygonData n X) (L ∘ sideLabels X) (D.endPaths X x z) :=
  ⟨u.val.1, u.val.2.solution⟩

/-- The marked, compactified maps carry the topology of their angles and uniform convergence
on the expanded unit disc. -/
instance configurationsTopology : TopologicalSpace (D.Configurations X x z) :=
  .induced (fun u ↦ ((u.val.1.angle, u.val.2.map) :
    (Fin (n + 1) → ℝ) × C(closedDisc, M))) inferInstance

/-- The classwise quotient by conformal reparametrizations of the solutions. -/
def configurationSetoid : Setoid (D.Configurations X x z) where
  r u v := (polygonReparametrization (D.polygonData n X) (L ∘ sideLabels X)
    (D.endPaths X x z)).r (D.forgetExpansion X x z u) (D.forgetExpansion X x z v) ∧
    D.configurationClass X x z u = D.configurationClass X x z v
  iseqv := by
    let S := polygonReparametrization (D.polygonData n X) (L ∘ sideLabels X) (D.endPaths X x z)
    exact ⟨fun u ↦ ⟨S.refl _, rfl⟩, fun h ↦ ⟨S.symm h.1, h.2.symm⟩,
      fun h h' ↦ ⟨S.trans h.1 h'.1, h.2.trans h'.2⟩⟩

/-- The unparametrized moduli with their integral relative classes. -/
def Moduli := Quotient (D.configurationSetoid X x z)

instance moduliTopology : TopologicalSpace (D.Moduli X x z) :=
  inferInstanceAs (TopologicalSpace (Quotient (D.configurationSetoid X x z)))

/-- The relative class descends to the classwise quotient. -/
def moduliClass : D.Moduli X x z → ↥(PolygonClass (TopCat.of M) L) :=
  Quotient.lift (D.configurationClass X x z) (fun _ _ h ↦ h.2)

/-- The isolated points of the quotient moduli, used with regular data for the zero
dimensional count. -/
def Rigid := {u : D.Moduli X x z // IsOpen ({u} : Set (D.Moduli X x z))}

variable {D} in
/-- Well-definedness of the integral polygon class under source reparametrization.
This is the relative chain compatibility used in §3 and Smith §2.4. -/
def ClassInvariant (D : FloerGeometry (form := form) L) : Prop :=
  ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u v : D.Configurations X x z),
    (polygonReparametrization (D.polygonData n X) (L ∘ sideLabels X) (D.endPaths X x z)).r
      (D.forgetExpansion X x z u) (D.forgetExpansion X x z v) →
      D.configurationClass X x z u = D.configurationClass X x z v

/-- Finite geometric counts in §3, using compactness and regularity in expected dimension
zero. Smith §2.4 and Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §9. -/
@[expose]
def RigidFiniteness : Prop :=
  ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)

variable [∀ n (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]

/-- The class-refined mod-two count of the geometric operations. -/
def counts : FloerCountData (AddMonoidAlgebra (ZMod 2) ↥(PolygonClass (TopCat.of M) L))
    O D.Generators :=
  countModuli (fun _ X x z ↦ D.Rigid X x z) (fun _ X x z u ↦ D.moduliClass X x z u.val)

/-- The index-parity identity for the counts of §3. Smith §2.4 and Seidel,
*Fukaya Categories and Picard–Lefschetz Theory*, §11. -/
def CountParity : Prop :=
  D.counts.RespectsParity D.degree

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- The classwise gluing count in §3. Smith §2.4 and Seidel, *Fukaya Categories and
Picard–Lefschetz Theory*, §9. Includes every nullary insertion. -/
def CountBoundary : Prop :=
  D.counts.BoundaryIdentity

variable {k : Type} [Field k] [CharP k 2]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}

set_option maxHeartbeats 700000 in
/-- The curve counts weighted by the lifts of the common twisting class. -/
def weightedCategory (lift : ∀ j, BackgroundBrane
    (TopPair.ofSubset (X := TopCat.of M) (L j)) (ModuleCat.of ℤ (Additive kˣ)) χ)
    (hdegree : D.CountParity) (hboundary : D.CountBoundary) :
    CurvedAInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree) := by
  let weight := (PolygonClass.evaluate (X := TopCat.of M) L lift).toAddMonoidHom
  exact D.counts.weightedCategory weight D.degree hdegree hboundary

/-- Floer cohomology is the cohomology of the count differential on curvature-zero branes. -/
abbrev floerCohomology (lift : ∀ j, BackgroundBrane
    (TopPair.ofSubset (X := TopCat.of M) (L j)) (ModuleCat.of ℤ (Additive kˣ)) χ)
    (hdegree : D.CountParity) (hboundary : D.CountBoundary)
    (X Y : (D.weightedCategory lift hdegree hboundary).CurvatureZeroObject) :=
  (D.weightedCategory lift hdegree hboundary).curvatureZero.HomCohomology X Y

end FloerGeometry
end JainFirst.Floer
