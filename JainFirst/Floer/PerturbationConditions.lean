module

public import JainFirst.Floer.GeometricCounts

/-!
# Coherence conditions for geometric perturbations

These conditions concern the actual one-form and complex structure on each
polygon. They specify the cylindrical ends and the vanishing boundary
restriction of the one-form.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- The prescribed time-dependent data at each puncture in a path. -/
def stripDataAtEnd {n : ℕ} (X : Fin (n + 1) → O) : Fin (n + 1) → StripData form :=
  Fin.cases (D.pairData (X 0) (X (Fin.last n)))
    (fun i ↦ D.pairData (X i.castSucc) (X i.succ))

/-- The perturbation pullback on the strip-like ends in §3. Smith §2.4 and
Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8. The pulled-back
Hamiltonian form is exactly the time-dependent chord Hamiltonian times `dt`. -/
def MatchesEnds : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O) (d : PolygonDomain n) (i : Fin (n + 1)),
    let aux := D.polygonData n X d
    let pair := D.stripDataAtEnd X i
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    ∀ z ∈ U, ∀ x : M,
      (∀ v : ℝ × ℝ,
        let w := fderivWithin ℝ e.toFun U z v
        w.re * aux.hamiltonianReal (e.toFun z) x +
          w.im * aux.hamiltonianImag (e.toFun z) x =
          v.2 * pair.hamiltonian (z.2, x)) ∧
      (aux.complexStructure (e.toFun z)).toEndomorphism x =
        pair.complexStructure.tangentEndomorphism (z.2, x)

/-- Vanishing of the Hamiltonian one-form on the tangents to the polygon sides.
This is part of the Floer data of §3 in the convention of Smith §2.4 and Seidel §8. -/
def ZeroBoundaryPerturbation : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O) (d : PolygonDomain n) (i : Fin (n + 1)),
    ∀ z ∈ d.side i, ∀ x : M,
      let aux := D.polygonData n X d
      let v := Complex.I * z
      v.re * aux.hamiltonianReal z x + v.im * aux.hamiltonianImag z x = 0

end JainFirst.Floer.FloerGeometry
