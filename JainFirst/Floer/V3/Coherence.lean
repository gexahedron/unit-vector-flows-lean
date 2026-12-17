module

public import JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts

/-!
# Domain and forgotten-boundary-node data

Smoothness is tested on actual smooth families of angle coordinates, including the end
charts. A boundary node is an extra marked point, not a chord puncture. Its main-component
datum must be pulled back from the domain with that mark forgotten, and its bubble uses
the target structure at the attaching point. These are requirements on the data used in
the boundary argument; they do not construct regular moduli or gluing collars.
-/

public noncomputable section

open CategoryTheory Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V3

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- Smooth variation in every finite-dimensional smooth family of marked domains.
The three fields are the actual one-form coefficients, tangent endomorphism and end charts. -/
def SmoothDomainDependence : Prop :=
  ∀ (m n : ℕ) (X : Fin (n + 2) → O) (d : (Fin m → ℝ) → PolygonDomain (n + 1))
    (U : Set (Fin m → ℝ)), IsOpen U →
    ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U →
    let S : Set ((Fin m → ℝ) × ℂ × M) :=
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D.polygonData (n + 1) X (d p.1)).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D.polygonData (n + 1) X (d p.1)).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((D.polygonData (n + 1) X (d p.1)).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin (n + 2), ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦
        ((D.polygonData (n + 1) X (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0)))

/-- Auxiliary data on the main component and bubble at a free boundary node.
This is only data: all compatibility requirements are separate propositions. -/
abbrev BoundaryNodeData (_D : FloerGeometry (form := form) L) :=
  ∀ (n : ℕ) (_X : Fin (n + 2) → O) (d : PolygonDomain (n + 1)) (i : Fin (n + 2))
    (_z : {z : ℂ // z ∈ d.side i}), PolygonData d form × SmoothAlmostComplexStructure I M

/-- Forgetting the free node leaves the main operator unchanged; the attached disc sees
the complex structure at that very node. A node is never treated as an extra chord end. -/
def ForgetfulCompatibleBoundaryNodes (N : BoundaryNodeData D) : Prop :=
  ∀ n X d i z,
    (N n X d i z).1 = D.polygonData (n + 1) X d ∧
    (N n X d i z).2 = (D.polygonData (n + 1) X d).complexStructure z.val

/-- All bubbles on a specified support use the supplied actual boundary structure. -/
def BoundaryStructureAt (N : BoundaryNodeData D) (T : O)
    (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ n X d i z, FloerGeometry.sideLabels X i = T → (N n X d i z).2 = J

/-- Under an actual conformal rescaling towards a free node the Hamiltonian form tends
to zero and the target structure tends to the bubble structure. The data are evaluated
on `D` along the approaching domains, not on an independently chosen limiting operator.
The scalar `a` is the complex derivative of a local conformal rescaling. -/
def BoundaryNodeConsistency (N : BoundaryNodeData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O) (d : PolygonDomain (n + 1))
    (i : Fin (n + 2)) (z : {z : ℂ // z ∈ d.side i})
    (ds : ℕ → PolygonDomain (n + 1)),
    Tendsto (fun k ↦ (ds k).angle) atTop (𝓝 d.angle) →
    ∀ (u a : ℕ → ℂ), (∀ k, u k ∈ (ds k).surface) →
      Tendsto u atTop (𝓝 z.val) → Tendsto a atTop (𝓝 0) →
      ∀ x : M,
        Tendsto (fun k ↦
          ((D.polygonData (n + 1) X (ds k)).complexStructure (u k)).toEndomorphism x)
          atTop (𝓝 ((N n X d i z).2.toEndomorphism x)) ∧
        ∀ v : ℂ, Tendsto (fun k ↦
          (a k * v).re * (D.polygonData (n + 1) X (ds k)).hamiltonianReal (u k) x +
          (a k * v).im * (D.polygonData (n + 1) X (ds k)).hamiltonianImag (u k) x)
          atTop (𝓝 0)

/-- Tightened perturbation requirements, including the original integral class invariant.
The witness `N` is the node family to be used when discharging the weighted boundary card. -/
def PerturbationCoherence (N : BoundaryNodeData D) : Prop :=
  V2.PerturbationCore D ∧ SmoothDomainDependence D ∧
    ForgetfulCompatibleBoundaryNodes D N ∧ BoundaryNodeConsistency D N ∧ D.ClassInvariant

end JainFirst.Floer.V3
