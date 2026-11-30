module

public import JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V4.Coherence

/-!
# Interior perturbations for the hybrid model

The Morse and intersection generators of V5 are retained. The polygon equation now
allows an interior Hamiltonian one-form. Its support, coherence and same-support
vanishing are explicit predicates. In particular, varying J alone is not claimed to
regularize constant mixed polygons. All ends still have zero Hamiltonian.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- Smooth Hamiltonian coefficients only; support and consistency are separate obligations. -/
structure InteriorHamiltonians where
  /-- The real coefficient of the domain one-form. -/
  realPart : ∀ n, (Fin (n + 1) → Option V2.Label) → PolygonDomain n →
    ℂ → (Dart E → UnitSphere) → ℝ
  /-- The imaginary coefficient of the domain one-form. -/
  imagPart : ∀ n, (Fin (n + 1) → Option V2.Label) → PolygonDomain n →
    ℂ → (Dart E → UnitSphere) → ℝ
  /-- Smoothness of the real coefficient on each actual punctured domain. -/
  smoothReal : ∀ n X d, ContMDiffOn
    (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
    (fun p : ℂ × (Dart E → UnitSphere) ↦ realPart n X d p.1 p.2)
    (d.surface ×ˢ univ)
  /-- Smoothness of the imaginary coefficient on each actual punctured domain. -/
  smoothImag : ∀ n X d, ContMDiffOn
    (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
    (fun p : ℂ × (Dart E → UnitSphere) ↦ imagPart n X d p.1 p.2)
    (d.surface ×ˢ univ)

variable (K : InteriorHamiltonians (E := E))

/-- The counted equation uses K and exactly the original almost complex structures and ends. -/
def polygonData (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    PolygonData d (sphereProductForm (Dart E)) where
  hamiltonianReal := K.realPart n X d
  hamiltonianImag := K.imagPart n X d
  smoothReal := K.smoothReal n X d
  smoothImag := K.smoothImag n X d
  complexStructure := (D.polygon n X d).complexStructure
  smoothStructure := (D.polygon n X d).smoothStructure
  compatible := (D.polygon n X d).compatible
  endChart := (D.polygon n X d).endChart
  separatedEnds := (D.polygon n X d).separatedEnds

/-- K vanishes on boundary collars, long ends, and every same-support pearl component.
The first two clauses leave constant corner generators and their asymptotic operators intact. -/
def InteriorSupported : Prop :=
  (∀ n X d z, z ∈ d.surface ∩ discBoundary →
    ∃ U ∈ 𝓝[d.surface] z, ∀ w ∈ U, ∀ p,
      K.realPart n X d w p = 0 ∧ K.imagPart n X d w p = 0) ∧
  (∀ n X d i, ∃ R > (0 : ℝ), ∀ s t,
    (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| → ∀ p,
      K.realPart n X d ((D.polygon n X d).endChart i |>.toFun (s, t)) p = 0 ∧
      K.imagPart n X d ((D.polygon n X d).endChart i |>.toFun (s, t)) p = 0) ∧
  ∀ n X d, (∀ i, V2.decoration (X i) = V2.decoration (X 0)) → ∀ z p,
    K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0

/-- Reuse all V4 smooth, nodal, rescaling and reparametrization consistency on the new K.
The auxiliary chord geometry supplies no finite generators and no counted moduli. -/
def CoherentPolygons : Prop :=
  ∃ A : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G g),
    V4.PerturbationCoherence A ∧
    (∀ n X d, A.polygonData n X d = polygonData D K n X d) ∧
    ∀ X Y, (∀ t p, (A.pairData X Y).hamiltonian (t, p) = 0) ∧
      ∀ t p, (A.pairData X Y).complexStructure.tangentEndomorphism (t, p) =
        (D.pairJ X Y t).toEndomorphism p

/-- The support clause gives zero Hamiltonian on precisely the same long strip-like ends. -/
theorem hamiltonian_zero_on_ends (h : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (i : Fin (n + 1)) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| → ∀ p,
      (polygonData D K n X d).hamiltonianReal
        (((polygonData D K n X d).endChart i).toFun (s, t)) p = 0 ∧
      (polygonData D K n X d).hamiltonianImag
        (((polygonData D K n X d).endChart i).toFun (s, t)) p = 0 :=
  h.2.1 n X d i


/-- Cyclic left label at a local corner, including the output. -/
def cornerLeft {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (i : Fin (n + 1)) :=
  X ⟨i.val - 1, by omega⟩

/-- Cyclic right label at a local corner. -/
def cornerRight {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (i : Fin (n + 1)) :=
  if i = 0 then X (Fin.last n) else X i

/-- Interior K excludes obstructed constant polygons with at least three transverse corners.
The actual (0,1) residual is required nonzero; a nonzero coefficient alone would not suffice. -/
def InteriorRegularizing : Prop :=
  InteriorSupported D K ∧
  (∀ X d z p, K.realPart 1 X d z p = 0 ∧ K.imagPart 1 X d z p = 0) ∧
  ∀ n (X : Fin (n + 1) → Option V2.Label) d,
    3 ≤ Nat.card {i : Fin (n + 1) //
      V2.decoration (cornerLeft X i) ≠ V2.decoration (cornerRight X i)} →
    ∀ p, (∀ i, p ∈ decoratedLabels G g (X i)) →
      ∃ z ∈ openDisc,
        (polygonData D K n X d).derivative (fun _ ↦ p) z Complex.I ≠
          (polygonData D K n X d).complexStructure z p
            ((polygonData D K n X d).derivative (fun _ ↦ p) z 1)

/-- Curvature in the dx wedge dy orientation, with Tau Ceti's omega(X_H,v) = dH(v).
The energy identity subtracts its integral; the H=0 identity cannot be reused. -/
def hamiltonianCurvature (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (z : ℂ) (p : Dart E → UnitSphere) : ℝ :=
  deriv (fun s : ℝ ↦ K.imagPart n X d (z + s) p) 0 -
    deriv (fun t : ℝ ↦ K.realPart n X d (z + t * Complex.I) p) 0 -
    (sphereProductForm (Dart E)).eval₂ p
      ((sphereProductForm (Dart E)).hamiltonianVectorField (K.realPart n X d z) p)
      ((sphereProductForm (Dart E)).hamiltonianVectorField (K.imagPart n X d z) p)

end JainFirst.Floer.V5_1
