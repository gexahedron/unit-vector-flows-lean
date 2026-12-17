module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.FloerTensor
public import JainFirst.LocalizedMirrorObjects
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData

/-!
# Localized objects from geometric counts

Specializing the same class-refined geometric counts to a coefficient ring
provides the mixed complexes used by the localized mirror functor. We use
this over the Laurent ring and over its critical completion.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  {R : Type} [CommRing R] [CharP R 2]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Rˣ)) (TopCat.of M)}

/-- The geometric counts at a family of lifts with values in the unit group
of a characteristic-two coefficient ring. -/
def ringWeightedCategory (lift : ∀ j,
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Rˣ)) χ)
    (hdegree : D.CountParity) (hboundary : D.CountBoundary) :
    CurvedAInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree) :=
  let weight : PolygonClass (TopCat.of M) L →+ Additive Rˣ :=
    (PolygonClass.evaluate (X := TopCat.of M) L lift).toAddMonoidHom
  let φ := AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl 2) R)
    ((Units.coeHom R).comp weight.toMultiplicativeLeft) (fun _ _ ↦ mul_comm _ _)
  (D.counts.map φ).toCurvedAInfinityCategory D.degree
    (D.counts.respectsParity_map φ hdegree) (D.counts.boundaryIdentity_map φ hboundary)

variable (lift : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
  (ModuleCat.of ℤ (Additive Rˣ)) χ)
  (hdegree : D.CountParity) (hboundary : D.CountBoundary)

local notation "C" => D.ringWeightedCategory lift hdegree hboundary
local notation "Q₀" => FloerCountData.cochainQuiver (R := R) D.degree

/-- The universal Clifford-torus curvature in §3.2 is the superpotential
times the chosen cochain unit. Smith, Definition 2.10 and Proposition C.7. -/
def CliffordCurvature (torus : O) (potential : R) (unit : (Q₀).hom torus torus) :
    Prop :=
  (C).m.curvature torus = potential • unit

/-- Strict left unitality on the mixed count cochains in §3.2.
This is the cochain unit condition of Smith's localized functor,
Definition 2.10, with the source brane the universal Clifford torus. -/
def CliffordLeftUnit (torus P : O) (unit : (Q₀).hom torus torus) : Prop :=
  ∀ a, (C).m.comp torus torus P unit a = a

/-- Strict right unitality on the universal torus self-cochains in §3.2,
in the strictly unital model of Smith §2.4 and Definition 2.10. -/
def CliffordRightUnit (torus : O) (unit : (Q₀).hom torus torus) : Prop :=
  ∀ a, (C).m.comp torus torus torus a unit = a

/-- The torus self-differential squares to zero when the scalar curvature
acts through a strict two-sided unit. -/
theorem cliffordDifferentialSquare (torus : O) (potential : R)
    (unit : (Q₀).hom torus torus)
    (hT : D.CliffordCurvature lift hdegree hboundary torus potential unit)
    (hLeft : D.CliffordLeftUnit lift hdegree hboundary torus torus unit)
    (hRight : D.CliffordRightUnit lift hdegree hboundary torus unit)
    (a : (Q₀).hom torus torus) :
    (C).m.differential torus torus ((C).m.differential torus torus a) = 0 := by
  have hs := (C).differential_square torus torus a
  change (C).m.curvature torus = potential • unit at hT
  have hl : (C).m.comp torus torus torus (potential • unit) a = potential • a := by
    rw [LinearMap.map_smul₂, hLeft a]
  have hr : (C).m.comp torus torus torus a (potential • unit) = potential • a := by
    rw [map_smul, hRight a]
  rw [hT, hl, hr, add_assoc, ← two_smul R, CharTwo.two_eq_zero, zero_smul, add_zero] at hs
  exact hs

/-- The universal torus self-complex, built from the geometric `m₁` counts.
The two scalar curvature contributions cancel in characteristic two. -/
def cliffordSelfComplex (torus : O) (potential : R) (unit : (Q₀).hom torus torus)
    (hT : D.CliffordCurvature lift hdegree hboundary torus potential unit)
    (hLeft : D.CliffordLeftUnit lift hdegree hboundary torus torus unit)
    (hRight : D.CliffordRightUnit lift hdegree hboundary torus unit) :
    CochainComplex (ModuleCat R) (ZMod 2) :=
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  CochainComplex.of (fun p ↦ ModuleCat.of R ((Q.grading torus torus).piece p))
    (fun p ↦ ModuleCat.ofHom (((C).m.differential torus torus).restrict
      (p := (Q.grading torus torus).piece p) (q := (Q.grading torus torus).piece (p + 1))
      fun _ hx ↦ (C).differential_mem_grade torus torus hx))
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦
      Subtype.ext (cliffordDifferentialSquare D lift hdegree hboundary torus potential unit hT
        hLeft hRight a.val)))

/-- The object part of the completed localized mirror functor of §3.2.
Its differential is `m₁` of the geometric counts from the universal torus to
the brane. The curvature and strict unit laws are explicit inputs. -/
def localizedMirrorObject (torus P : O) (potential : R) (unit : (Q₀).hom torus torus)
    (hT : D.CliffordCurvature lift hdegree hboundary torus potential unit)
    (hP : (C).m.curvature P = 0)
    (hUnit : D.CliffordLeftUnit lift hdegree hboundary torus P unit) :
    TauCeti.MatrixFactorization R potential :=
  FloerCountData.localizedFactorization D.degree (C) torus P potential unit hT hP hUnit

end JainFirst.Floer.FloerGeometry
