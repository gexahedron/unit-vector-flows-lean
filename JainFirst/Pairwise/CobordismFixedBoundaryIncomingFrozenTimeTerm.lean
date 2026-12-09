module

public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingFrozenTube
public import JainFirst.Pairwise.NativeCylindricalDiagonalFrozenStrips
public import JainFirst.Floer.StripCore

/-! Agreement of the full physical residual near a fixed incoming fibre. -/

@[expose] public noncomputable section

open Set Metric Manifold TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "PairModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "CylModel" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) PairModel)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {form : SmoothTwoForm (ModelWithCorners.prod CylModel I) (CobordismFixedBoundaryAmbient N)}
  {A B : StripData form}

local notation "Ambient" => CobordismFixedBoundaryAmbient N
local notation "Sq" => ChordInterval × ChordInterval

/-- All nearby maps, not just solutions, have the same Hamiltonian-adjusted time term for the
two equations. This is the pointwise prerequisite for comparing the
Fréchet derivatives of their realized weighted sections. -/
theorem exists_cobordismFixedBoundary_frozenTimeTerm
    {C B₀ H₀ a : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ) (hBH : B₀ < H₀)
    (hFlat : ∀ x ≥ -C - 1, σ x = -H₀)
    {c : ℂ} (hc : c.im = σ c.re)
    (hHam : A.hamiltonian = B.hamiltonian)
    (hFreeze : ∀ q : ℝ × Ambient,
      q ∉ cobordismFixedBoundary_upperGraphClearWindow N C B₀ H₀ a →
      A.complexStructure.tangentEndomorphism q = B.complexStructure.tangentEndomorphism q) :
    ∃ ε > (0 : ℝ), ∀ (m : C(Sq, Ambient)) (z : ℝ × ℝ),
      dist (stripMap m z).1.1 c < ε →
      A.complexStructure.tangentEndomorphism (z.2, stripMap m z)
          (stripTimeDerivative A m z) =
        B.complexStructure.tangentEndomorphism (z.2, stripMap m z)
          (stripTimeDerivative B m z) := by
  obtain ⟨ε,hε,hTube⟩ :=
    exists_cobordismFixedBoundary_frozenPlanarTube
      (N := N) (a := a) hσ hBH hFlat hc
  refine ⟨ε,hε,?_⟩
  intro m z hz
  have hJ := hFreeze (z.2,stripMap m z) (fun h ↦ hTube (z.2,stripMap m z) hz (subset_closure h))
  unfold stripTimeDerivative
  rw [hJ,hHam]

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_frozenTimeTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cobordismFixedBoundary_frozenTimeTerm
