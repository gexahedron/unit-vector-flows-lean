module

public import JainFirst.PaperFaithful.CO.GraphMaps
public import JainFirst.PaperFaithful.CO2.QuantumBasis
public import JainFirst.PrimitiveUnitInjectivity
public import JainFirst.SplitTorusDifferential
public import JainFirst.NilpotentTorusCoefficients
public import JainFirst.EquatorJacobianCompletion
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.EquatorJacobian
import all JainFirst.PaperFaithful.CO2.QuantumBasis

/-! # Finite quantum coefficients for the actual torus incidence counts (§3.2) -/

@[expose] public noncomputable section
open scoped ContDiff Manifold Classical
open CategoryTheory TauCeti JainFirst.Floer JainFirst.Floer.V3
open JainFirst.EquatorJacobian JainFirst.CliffordClosedOpen

namespace JainFirst.PaperFaithful

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι]

omit [CharP k 2] in
/-- Bilinearity and the point-divisor counts determine the entire
length-zero map on the squarefree incidence basis. -/
theorem finiteCO_scalar (q : ι → k) {V : Type} [AddCommGroup V]
    [Module k V] [Module (SphereQuantumPresentation q) V]
    [IsScalarTower k (SphereQuantumPresentation q) V]
    (F : SphereQuantumPresentation q →ₗ[k] V)
    (m : V →ₗ[SphereQuantumPresentation q] V →ₗ[SphereQuantumPresentation q] V)
    (hm : ∀ a b, F (a * b) = m (F a) (F b))
    (hu : m (F 1) (F 1) = F 1)
    (hp : ∀ i, F (pointClass q i) = pointClass q i • F 1)
    (a : SphereQuantumPresentation q) : F a = a • F 1 := by
  classical
  let g := (LinearMap.toSpanSingleton (SphereQuantumPresentation q) V (F 1)).restrictScalars k
  have eq : F = g := by
    apply (CO2.quantumBasis q).ext
    intro s
    change F (CO2.quantumBasis q s) = CO2.quantumBasis q s • F 1
    simp only [CO2.quantumBasis_apply]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, hm, hp, ih, m.map_smul, LinearMap.smul_apply,
        map_smul, hu, mul_smul]
  exact DFunLike.congr_fun eq a

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

abbrev FiniteQuantum := SphereQuantumPresentation (fun i => (q i : K))

/-- The actual quotient map from Laurent coefficients to the quantum algebra. -/
def finiteQuotient : Laurent (Dart E) K →+* FiniteQuantum q :=
  (quantumJacobianEquiv (q := fun i => (q i : K)) (fun i => (q i).ne_zero)).symm.toRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk _)

omit [Fintype E] in
theorem finiteQuotient_coordinate (i : Dart E) :
    finiteQuotient q (laurentCoordinate (K := K) i) = pointClass (fun j => (q j : K)) i :=
  quantumJacobianEquiv_symm_coordinate (fun j => (q j).ne_zero) i

omit [Fintype E] in
/-- Each of the two-hemisphere coefficients of the split differential is
zero after evaluating in A. -/
theorem finite_hemisphere_zero (i : Dart E) :
    finiteQuotient q (logarithmicEquation (fun j => (q j : K)) i) = 0 := by
  have h : logarithmicEquation (fun j => (q j : K)) i ∈ laurentCriticalIdeal (fun j => (q j : K)) := by
    rw [laurentCriticalIdeal_eq_span_logarithmic]
    exact Ideal.subset_span (Set.mem_range_self i)
  unfold finiteQuotient
  rw [RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem).mpr h, map_zero]

omit [Fintype E] in
/-- Specialize the actual face coefficients before taking the homology of
the subset-indexed complex. -/
theorem finiteSplitDifferential_zero :
    splitTorusDifferential (fun i => finiteQuotient q (logarithmicEquation (fun j => (q j : K)) i)) = 0 := by
  have hz : (fun i => finiteQuotient q (logarithmicEquation (fun j => (q j : K)) i)) =
      (0 : Dart E → FiniteQuantum q) := funext (finite_hemisphere_zero q)
  rw [hz, splitTorusDifferential_zero]

def quantumWindingUnit {R : Type} [CommRing R] (z : ι → Rˣ) (n : ι → ℤ) : Rˣ :=
  ∏ i, z i ^ n i

def quantumWindingCharacter {R : Type} [CommRing R] (z : ι → Rˣ) :
    (ι → ℤ) →+ Additive Rˣ where
  toFun n := Additive.ofMul (quantumWindingUnit z n)
  map_zero' := by change quantumWindingUnit z 0 = 1; simp [quantumWindingUnit]
  map_add' a b := by
    change quantumWindingUnit z (a + b) = quantumWindingUnit z a * quantumWindingUnit z b
    simp [quantumWindingUnit, zpow_add, Finset.prod_mul_distrib]

def weightedCharacter {P R : Type} [AddMonoid P] [CommRing R] (b h : P →+ Additive Rˣ) :
    P →+ Additive Rˣ := b + h

/-- Evaluate the reference character and its actual boundary windings in A. -/
def finiteWeight :
    PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ (fun _ : Unit => none)) →+
      Additive (FiniteQuantum q)ˣ :=
  let coord i := Units.map (finiteQuotient q).toMonoidHom (laurentCoordinate (K := K) i)
  let base := (Units.map (algebraMap K (FiniteQuantum q)).toMonoidHom).toAdditive.comp (baseWeight G q βV βE)
  let character : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive (FiniteQuantum q)ˣ :=
    weightedCharacter (R := FiniteQuantum q) base ((quantumWindingCharacter coord).comp (boundaryWinding G))
  character.comp (pullbackClassMap (L := V2.decoratedLabels G) (fun _ : Unit => (none : Option V2.Label)))

instance finiteQuantum_local : IsLocalRing (FiniteQuantum q) := criticalQuotient_isLocalRing
  (fun i => (criticalRoots q i : K)) _ (criticalRoots_sq q)

instance finiteQuantum_charP : CharP (FiniteQuantum q) 2 :=
  charP_of_injective_algebraMap (algebraMap K (FiniteQuantum q)).injective 2

end JainFirst.PaperFaithful

namespace JainFirst.PaperFaithful.CO
set_option backward.isDefEq.respectTransparency false
variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  {R k J : Type} [Field k] [CommRing R] [CharP R 2] [Algebra k R]
  (P : DiscChoices D) (incidence : J → Set M) (f : IncidenceFinite D P incidence)
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)
  (hpar : CountParity D P incidence f w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree))
  (T : O) (hboundary : ClosedOpenBoundary D P incidence f w C T)

/-- Count over R, then take the k-linear combination of the incidence generators. -/
def groundClosedOpenZero :
    (J →₀ k) →ₗ[k] (ModuleCat.restrictScalars (algebraMap k R)).obj (ModuleCat.of R (C.HomCohomology T T)) := by
  let mapR := closedOpenZero D P incidence f w hpar C T hboundary
  exact Finsupp.linearCombination k (fun j : J => mapR (Finsupp.single j 1))
end JainFirst.PaperFaithful.CO

namespace JainFirst.PaperFaithful
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {k ι : Type} [Field k] [Fintype ι] (q : ι → k)
variable {N : Type} [AddCommGroup N] [Module k N] [Module (SphereQuantumPresentation q) N]
  [IsLocalRing (SphereQuantumPresentation q)]

/-- The specialized torus model, multiplicativity on the quantum incidence
basis, and the divisor counts are required for the same native marked map. -/
def FiniteTorusNormalization
    (m : N →ₗ[SphereQuantumPresentation q] N →ₗ[SphereQuantumPresentation q] N)
    (raw : (Finset ι →₀ k) →ₗ[k] N) : Prop :=
  let F := raw ∘ₗ (CO2.quantumPresentation q).toLinearMap
  (∀ a b, F (a * b) = m (F a) (F b)) ∧
  (∀ i, F (pointClass q i) = pointClass q i • F 1) ∧
  ∃ e : SplitTorusHF ι (SphereQuantumPresentation q) ≃ₗ[SphereQuantumPresentation q] N,
    (fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal (SphereQuantumPresentation q))
      (splitTorusCoordinates (e.symm (F 1)) i)) ≠ 0

theorem finiteGraphCOZero_injective [IsScalarTower k (SphereQuantumPresentation q) N]
    (m : N →ₗ[SphereQuantumPresentation q] N →ₗ[SphereQuantumPresentation q] N)
    (raw : (Finset ι →₀ k) →ₗ[k] N)
    (h : FiniteTorusNormalization q m raw) : Function.Injective raw := by
  obtain ⟨hm, hpole, model, hu⟩ := h
  let F := raw ∘ₗ (CO2.quantumPresentation q).toLinearMap
  let b := Module.Basis.ofRepr (model.symm.trans splitTorusCoordinates)
  change ∀ a b, F (a * b) = m (F a) (F b) at hm
  have hu1 := hm 1 1
  rw [one_mul] at hu1
  have e := finiteCO_scalar q F m hm hu1.symm hpole
  have hinj := PrimitiveUnitInjectivity.scalar_injective_of_nonzero_residue b (F 1) (by exact hu)
  intro x y hxy
  obtain ⟨a, rfl⟩ := (CO2.quantumPresentation q).surjective x
  obtain ⟨d, rfl⟩ := (CO2.quantumPresentation q).surjective y
  exact congrArg (CO2.quantumPresentation q) (hinj ((e a).symm.trans (hxy.trans (e d))))

end JainFirst.PaperFaithful
