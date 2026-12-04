module

public import JainFirst.Pairwise.NativeCylindricalDiagonalLowerRegion

/-! An incoming diagonal strip in the graph-clear perturbation has the
same map, complete ends and energy for the reference equation. This is
a comparison of the strip carriers, not of their linearizations. -/

@[expose] public noncomputable section

open Set TauCeti MeasureTheory
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer GraphTrace NativePlanarProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "π" => cobordismFixedBoundary_planarProjection (N := N) (I := I)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {P' : Set (Pair × N)} {rest : Set N} {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)}
  {A B : StripData form} (a : ℝ) (hHam : B.hamiltonian = A.hamiltonian)
  (hA : ∀ t x, A.hamiltonian (t,x) = 0)
  (hFreeze : ∀ (t : ℝ) (x : (CobordismFixedBoundaryAmbient N)),
    (t,x) ∉ cobordismFixedBoundary_upperGraphClearWindow N W.C W.B W.H a →
    A.complexStructure.tangentEndomorphism (t,x) = B.complexStructure.tangentEndomorphism (t,x))
  (hBase : ∀ (t : ℝ) (x : (CobordismFixedBoundaryAmbient N)), (cobordismFixedBoundary_planarProjection (N := N) (I := I)) x ∈
      cobordismFixedBoundary_incomingFrozenPlanar W.incomingProfile W.B W.H →
    ∀ v : TangentSpace (ModelWithCorners.prod Iₜ I) x,
      mvfderiv (ModelWithCorners.prod Iₜ I) (cobordismFixedBoundary_planarProjection (N := N) (I := I)) x (B.complexStructure.tangentEndomorphism (t,x) v) =
        Complex.I * mvfderiv (ModelWithCorners.prod Iₜ I) (cobordismFixedBoundary_planarProjection (N := N) (I := I)) x v)
  {input output : HamiltonianChord A
    (cobordismFixedBoundaryLower W.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)}

local notation "L₀" => cobordismFixedBoundaryLower W.incomingProfile P'
local notation "L₁" => cobordismFixedBoundaryUpper hR rest

/-- Preserve the entire compactified chord map when changing only J. -/
def graphClearReferenceChord (u : HamiltonianChord A L₀ L₁) : HamiltonianChord B L₀ L₁ :=
  ⟨u.val,u.property.1,u.property.2.1,u.property.2.2.1,by
    intro t ht
    rw [hHam]
    exact u.property.2.2.2 t ht⟩

include hA hBase hFreeze in
private theorem frozen_point
    (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re)
    (z : ℝ × ℝ) :
    A.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) =
      B.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) := by
  apply hFreeze
  have hc : (stripMap u.map z).1.1 = (output.val chordStart).1.1 :=
    incoming_same_end_constant_projection_of_graphClear W P' rest A hA u a B hFreeze hBase he
      (stripParameter z.1,chordParameter z.2)
  have hc' : (output.val chordStart).1.1.im =
      W.incomingProfile (output.val chordStart).1.1.re := by
    obtain ⟨r, hr⟩ := output.property.1.1
    change cobordismFixedPlanarParam W.incomingProfile r = (output.val chordStart).1.1 at hr
    rw [← hr,cobordismFixedPlanarParam_re,cobordismFixedPlanarParam_im]
  have hn := cobordismFixedBoundary_upperGraphClearWindow_avoids_lower
    (N := N) (C := W.C) (B := W.B) (H₀ := W.H) (a := a) W.band_lt_H (σ := W.incomingProfile)
    (q := (z.2,stripMap u.map z))
    (fun x hx ↦ cylindricalTestProfile_right W.H (-W.C-2) (x := x) (by linarith only [hx]))
    (by change (stripMap u.map z).1.1.im = _; rw [hc]; exact hc')
  exact fun h ↦ hn (subset_closure h)

/-- The selected same-fibre strip solves the exact reference equation;
all four faces and the energy density retain their original definitions. -/
def graphClearReferenceStrip (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    Strip B (graphClearReferenceChord W hHam input) (graphClearReferenceChord W hHam output) where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz := by
    have htime : stripTimeDerivative B u.map z = stripTimeDerivative A u.map z := by
      unfold stripTimeDerivative
      rw [hHam]
    rw [htime, ← frozen_point W a hA hFreeze hBase u he z]
    exact u.equation z hz
  finiteEnergy := by
    have hdensity : stripDensity B u.map = stripDensity A u.map := by
      funext z
      unfold stripDensity stripTimeDerivative
      rw [hHam]
    rw [hdensity]
    exact u.finiteEnergy

theorem graphClearReferenceStrip_energy (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    (graphClearReferenceStrip W a hHam hA hFreeze hBase u he).energy = u.energy := by
  unfold Strip.energy
  change (∫ z in openStrip, stripDensity B u.map z) = (∫ z in openStrip, stripDensity A u.map z)
  have hdensity : stripDensity B u.map = stripDensity A u.map := by
    funext z
    unfold stripDensity stripTimeDerivative
    rw [hHam]
  rw [hdensity]

end JainFirst.Pairwise.NativeCylindricalDiagonal
