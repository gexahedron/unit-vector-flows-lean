module

public import JainFirst.Floer.V3.Coherence
public import JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts

/-!
# Consistency at the boundary of domain moduli

A stable disc component is detected by conformal rescalings: original punctures cluster
onto its punctures, and its open sides retain their labels. The pulled-back perturbation
one-forms and complex structures must converge in every derivative on compact sets to the
data already chosen on that component. This is a condition across different arities; mere
smoothness on the interior of each space of angle coordinates cannot imply it.

Free-node data are canonical evaluations of D. Their forgetful equality is proved here,
not offered as an open construction. Rescaling at a free node and the specified boundary
complex structure remain separate requirements. Class invariance is unconditional.
-/

public noncomputable section

open CategoryTheory Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- The forgotten-node datum has no independent choices. -/
def boundaryNodeData : V3.BoundaryNodeData D :=
  fun n X d _i z ↦
    (D.polygonData (n + 1) X d, (D.polygonData (n + 1) X d).complexStructure z.val)

/-- Forgetful compatibility holds for every D by using its canonical node evaluation. -/
theorem forgetfulCompatibleBoundaryNodes :
    V3.ForgetfulCompatibleBoundaryNodes D (boundaryNodeData D) :=
  fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- The actual complex structure at every free node on the indicated support is J. -/
abbrev BoundaryStructureAt (T : O) (J : SmoothAlmostComplexStructure I M) :=
  V3.BoundaryStructureAt D (boundaryNodeData D) T J

/-- A component limit in the stable marked-disc compactification, with its actual labels.
Surjectivity prevents unused limit punctures. The side condition includes boundary points
away from nodes, not just interior convergence of unlabelled discs. -/
def ComponentLimit {n m : ℕ} (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)) : Prop :=
  Function.Surjective π ∧ π 0 = 0 ∧
    (∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop
      (𝓝 (d.puncture (π i)))) ∧
    ∀ i z, z ∈ d.side i → ∀ᶠ k in atTop,
      ∃ j, (φ k).toFun z ∈ (ds k).side j ∧
        FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i

/-- Pull back the Hamiltonian one-form by the actual component rescaling. -/
def componentHamiltonian {n : ℕ} (X : Fin (n + 2) → O) (d : PolygonDomain (n + 1))
    (φ : DiscAutomorphism) (v : ℂ) (z : ℂ) (x : M) : ℝ :=
  (fderivWithin ℝ φ.toFun closedDisc z v).re *
      (D.polygonData (n + 1) X d).hamiltonianReal (φ.toFun z) x +
    (fderivWithin ℝ φ.toFun closedDisc z v).im *
      (D.polygonData (n + 1) X d).hamiltonianImag (φ.toFun z) x

/-- The target structure in one fixed tangent-bundle trivialization. -/
def componentStructure {n : ℕ} (X : Fin (n + 2) → O) (d : PolygonDomain (n + 1))
    (φ : DiscAutomorphism) (x₀ : M) (p : ℂ × E) : E →L[ℝ] E :=
  inTangentCoordinates I I id id
    ((D.polygonData (n + 1) X d).complexStructure (φ.toFun p.1)).toEndomorphism
    x₀ ((extChartAt I x₀).symm p.2)

/-- External ends inherited by a stable component converge in every derivative, allowing
the translation of strip length. Singleton cluster fibres distinguish inherited ends from
new nodal ends, whose matching is part of the component gluing coordinates. -/
def InheritedEndConsistency {n m : ℕ}
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)) : Prop :=
  ∀ i, (∀ j, π j = π i → j = i) → (i = 0 ↔ π i = 0) →
    ∃ shift : ℕ → ℝ, ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ endHalfStrip (decide (i = 0)) →
      (∀ᶠ k in atTop, ∀ p ∈ K,
        (p.1 + shift k, p.2) ∈ endHalfStrip (decide (i = 0))) ∧
      ∀ r : ℕ, TendstoUniformlyOn
        (fun k ↦ iteratedFDerivWithin ℝ r
          (fun p : ℝ × ℝ ↦ (φ k).invFun
            (((D.polygonData (n + 1) X (ds k)).endChart i).toFun
              (p.1 + shift k, p.2))) (endHalfStrip (decide (i = 0))))
        (iteratedFDerivWithin ℝ r
          ((D.polygonData (m + 1) Y d).endChart (π i)).toFun
          (endHalfStrip (decide (i = 0)))) atTop K

/-- A two-punctured disc has a translation symmetry. Its chosen end charts are
equivariant on germs: for each marked automorphism, a translation identifies the
charts sufficiently far along the corresponding end. The cutoff depends on the
automorphism; demanding this equality on the entire truncated half-strip is
incompatible with separated end images. -/
def StripEndGermEquivariance : Prop :=
  ∀ (X : Fin 2 → O) (d e : PolygonDomain 1) (f : DiscAutomorphism),
    (∀ i, f.toFun (d.puncture i) = e.puncture i) →
    ∀ i, ∃ shift cutoff : ℝ, 0 ≤ cutoff ∧
      ∀ p ∈ endHalfStrip (decide (i = 0)),
        (if i = 0 then p.1 ≤ -cutoff else cutoff ≤ p.1) →
        (p.1 + shift, p.2) ∈ endHalfStrip (decide (i = 0)) ∧
        f.toFun (((D.polygonData 1 X d).endChart i).toFun p) =
          ((D.polygonData 1 X e).endChart i).toFun (p.1 + shift, p.2)

/-- Smooth gluing consistency on every stable component, in every target chart,
together with the separate end-germ convention for two-punctured strips.
The compact sets can meet labelled sides but avoid punctures. Derivatives are taken within
the limiting component and chart. Applying this to every vertex records the full tree
boundary condition; compactification and analytic gluing of solutions remain open. -/
def SeidelConsistency : Prop :=
  StripEndGermEquivariance D ∧
  ∀ n m, 1 ≤ n → 1 ≤ m →
    ∀ (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)),
    ComponentLimit X Y ds d φ π →
    InheritedEndConsistency D X Y ds d φ π ∧
    ∀ (x₀ : M) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ d.surface ×ˢ (extChartAt I x₀).target → ∀ r : ℕ,
      (∀ v ∈ ({1, Complex.I} : Set ℂ),
        TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
          (fun p : ℂ × E ↦ componentHamiltonian D X (ds k) (φ k) v p.1
            ((extChartAt I x₀).symm p.2))
          (d.surface ×ˢ (extChartAt I x₀).target))
          (iteratedFDerivWithin ℝ r
            (fun p : ℂ × E ↦ componentHamiltonian D Y d DiscAutomorphism.refl v p.1
              ((extChartAt I x₀).symm p.2))
            (d.surface ×ˢ (extChartAt I x₀).target)) atTop K) ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (componentStructure D X (ds k) (φ k) x₀)
        (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K

/-- Conditions on the single datum used in all counts, including boundary gluing consistency.
The tautological forgotten-node equality and the proved class invariant are not open inputs. -/
def PerturbationCoherence : Prop :=
  V2.PerturbationCore D ∧ V3.SmoothDomainDependence D ∧
    V3.BoundaryNodeConsistency D (boundaryNodeData D) ∧ SeidelConsistency D

end JainFirst.Floer.V4
