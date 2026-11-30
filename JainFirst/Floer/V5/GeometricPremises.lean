module

public import JainFirst.Floer.V5.TreedDisks
public import JainFirst.Floer.V5.Coefficients
public import JainFirst.TiltedTorusTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.Coefficients

/-!
# Explicit geometric premises of the hybrid root

The tilted-torus outputs remain premises until the concurrent TILT construction is
checked and connected. The old polygon coherence predicate is reused on a polygon-only
auxiliary datum with exactly the same polygon data. Its degenerate zero-Hamiltonian
self-chords are never generators, never assumed finite and never counted.

Native Fredholm theory, regularity, compactification and gluing are still open. They must
prove the native realization, finiteness and count equations for the single datum, rather
than for unrelated private choices. `NativeCounts` counts all isolated orbits, so deleting
singular or otherwise inconvenient solutions cannot discharge it.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E)

/-- The exact placement outputs needed from TILT; all tangent maps use the actual embeddings. -/
def TiltedTorusPremises : Prop :=
  Isometry g ∧
  SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
    V4.potentialProductStructure (Dart E) ∧
  SmoothForm.mpullback g g.contMDiff (sphereProductForm (Dart E)) =
    sphereProductForm (Dart E) ∧
  Finite ↥(placedLabels G g .torus ∩ G.vertexConstraint) ∧
  Finite ↥(placedLabels G g .torus ∩ Graph.edgeConstraint E) ∧
  Nat.card ↥(placedLabels G g .torus ∩ G.vertexConstraint) = 4 ^ Fintype.card V ∧
  Nat.card ↥(placedLabels G g .torus ∩ Graph.edgeConstraint E) = 2 ^ Fintype.card E ∧
  ∀ X Y : V2.Label, X ≠ Y → ∀ (p : braneSpace V E X) (q : braneSpace V E Y),
    placedParam G φ g X p = placedParam G φ g Y q →
      Surjective ((mfderiv (braneModel V E X) (sphereProductModel (Dart E))
        (placedParam G φ g X) p).coprod
        (mfderiv (braneModel V E Y) (sphereProductModel (Dart E)) (placedParam G φ g Y) q))

variable {G φ g} (D : HybridFloerGeometry G g)

/-- V4's full smooth, equivariant, forgotten-node and stable-component consistency is kept
on the identical polygon family. There is no generator comparison with this auxiliary datum. -/
def CoherentPolygons : Prop :=
  ∃ A : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G g),
    V4.PerturbationCoherence A ∧
    (∀ n X d, A.polygonData n X d = D.polygonData n X d) ∧
    ∀ X Y, (∀ t p, (A.pairData X Y).hamiltonian (t, p) = 0) ∧
      ∀ t p, (A.pairData X Y).complexStructure.tangentEndomorphism (t, p) =
        (D.pairJ X Y t).toEndomorphism p

/-- Smooth finite-dimensional vector fields, including their dependence on flow time. -/
def SmoothFlows (F : FlowData (V := V) (E := E)) : Prop :=
  (∀ X, ContMDiff (braneModel V E (V2.decoration X))
    (braneModel V E (V2.decoration X)).tangent ∞
      (fun p ↦ (⟨p, F.pure X p⟩ : TangentBundle
        (braneModel V E (V2.decoration X)) (braneSpace V E (V2.decoration X))))) ∧
  ∀ n X S p, ContMDiff (𝓘(ℝ).prod (braneModel V E (V2.decoration (S.left X p))))
    (braneModel V E (V2.decoration (S.left X p))).tangent ∞
      (fun a : ℝ × braneSpace V E (V2.decoration (S.left X p)) ↦
        (⟨a.2, F.vector n X S p a.1 a.2⟩ : TangentBundle
          (braneModel V E (V2.decoration (S.left X p)))
          (braneSpace V E (V2.decoration (S.left X p)))))

/-- The flow fields are gradients for one positive symmetric metric outside compact
perturbation intervals. The negative-gradient convention puts the cohomological unit at
the Morse minimum. Smoothness and incidence transversality remain additional obligations. -/
def MorseFlows (F : FlowData (V := V) (E := E)) : Prop :=
  ∃ b : ∀ X (p : braneSpace V E X),
    TangentSpace (braneModel V E X) p →L[ℝ]
      TangentSpace (braneModel V E X) p →L[ℝ] ℝ,
    (∀ X, ContMDiff (braneModel V E X)
      ((braneModel V E X).prod 𝓘(ℝ,
        braneModelSpace V E X →L[ℝ] braneModelSpace V E X →L[ℝ] ℝ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk'
        (braneModelSpace V E X →L[ℝ] braneModelSpace V E X →L[ℝ] ℝ)
        (E := fun a ↦ TangentSpace (braneModel V E X) a →L[ℝ]
          TangentSpace (braneModel V E X) a →L[ℝ] ℝ) p (b X p))) ∧
    (∀ X p v w, b X p v w = b X p w v) ∧
    (∀ X p v, v ≠ 0 → 0 < b X p v v) ∧
    (∀ X p v, b (V2.decoration X) p (F.pure X p) v =
      -(mfderiv (braneModel V E (V2.decoration X)) 𝓘(ℝ)
        (D.morse.function _) p v)) ∧
    ∀ n X S p, ∃ R > (0 : ℝ), ∀ s, R < |s| → ∀ a v,
      b (V2.decoration (S.left X p)) a (F.vector n X S p s a) v =
        -(mfderiv (braneModel V E (V2.decoration (S.left X p))) 𝓘(ℝ)
          (D.morse.function _) a v)

/-- The torus disc calculation is transported through actual evaluation fibres at `J₀`.
The concurrent `TiltedTorusTransport.evaluationFiberEquiv` is the intended discharge route. -/
def TorusDiscTransport : Prop :=
  ∀ (B : DiscClass (cliffordTorus (Dart E))) (p : cliffordTorus (Dart E)),
    Nonempty (DiscEvaluationFiber (V4.potentialProductStructure (Dart E)) B p ≃
      DiscEvaluationFiber (V4.potentialProductStructure (Dart E))
        (TopPair.singularHomologyMap (torusPairMap G g) (ModuleCat.of ℤ ℤ) 2 B)
        ⟨g p, ⟨p, p.property, rfl⟩⟩)

omit [Fintype V] in
/-- The checked TILT transport theorem discharges the evaluation-fibre guard as soon as
the actual placement preserves `J₀`. No additional regularity hypothesis is required. -/
theorem torusDiscTransport_of_pullback_eq
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E)) : TorusDiscTransport (G := G) (g := g) := by
  intro B p
  have hg : MapsTo g (cliffordTorus (Dart E)) (placedLabels G g .torus) :=
    fun x hx ↦ ⟨x, hx, rfl⟩
  have hgi : MapsTo g.symm (placedLabels G g .torus) (cliffordTorus (Dart E)) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have e := TiltedTorus.evaluationFiberEquiv g hg hgi
    (V4.potentialProductStructure (Dart E)) (B := B) rfl p
    ⟨g p, ⟨p, p.property, rfl⟩⟩ rfl
  rw [hJ] at e
  exact ⟨e⟩

end JainFirst.Floer.V5
