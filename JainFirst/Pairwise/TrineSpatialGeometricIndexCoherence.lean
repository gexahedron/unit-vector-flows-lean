module

public import JainFirst.Pairwise.TrineSpatialGeometricIndexData

/-!
# Coherence of the actual chord correction

At two ends carrying the same original height chord, the physical round
gauges agree throughout the whole chord face. The transported determinant
phases therefore have the same end prism. The prescribed determinant
section paths and the extending determinant frames agree as well. These
two comparisons identify every term of the geometric index correction,
without comparing the indices or windings of the two strips.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient.TrineSpatialGeometricIndexData

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "side" out:max => (if out then (0 : I) else 1)
local notation "edge" b:max => (if b then (1 : I) else 0)

variable {ε : ℝ} {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} {C : TrineChordEndNormalization ε}
  {form : SymplecticForm H} {hform : ∀ v w, (inner ℂ v w).im = form v w}
  {R : TrineSpatialHeightModelReadout u T k} {index : ℤ}
  (G : TrineSpatialGeometricIndexData C form hform R index)
  {input' output' : HamiltonianChord D globalTrine globalEquators}
  {v : Strip D input' output'} {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {l : Bool → Bool × Bool} {R' : TrineSpatialHeightModelReadout v S l} {index' : ℤ}
  (G' : TrineSpatialGeometricIndexData C form hform R' index')
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)

include hH in
/-- The literal round-phase prisms agree on any paired physical chord
face. Equality of their actual planes suffices; no equality of the chosen
boundary-frame bases is required. -/
theorem prism_eq_at_matched_ends
    (out out' : Bool) (hkl : k out = l out') (τ : I) :
    G.prism (τ, side out) = G'.prism (τ, side out') := by
  have hGauge (a t : I) :
      R.roundGauge form hform (a, (edge (!out), t)) =
        R'.roundGauge form hform (a, (edge (!out'), t)) := by
    have he := R.roundGauge_eq_at_matched_ends form hform R' ε hH hH
      G.endPoint G'.endPoint out out' hkl a t
    cases out <;> cases out' <;> exact he
  have hPlane (b : Bool) :
      trineMaslovFramePlane (G.frame b (edge (!out))) =
        trineMaslovFramePlane (G'.frame b (edge (!out'))) := by
    have hEnd : R.endPlanes out b = R'.endPlanes out' b := by
      rw [← C.planes_eq D hH input output u T k G.endPoint R out b,
        ← C.planes_eq D hH input' output' v S l G'.endPoint R' out' b, hkl]
    have he := (G.endPlane out b).trans (hEnd.trans (G'.endPlane out' b).symm)
    cases out <;> cases out' <;> exact he
  have he := trineRoundPhasePrism_eq_at_ends form hform
    (R.roundGauge form hform) (R.roundGauge_continuous form hform)
    (R.roundGauge_area form hform) G.frame G.continuous G.isotropic
    (R'.roundGauge form hform) (R'.roundGauge_continuous form hform)
    (R'.roundGauge_area form hform) G'.frame G'.continuous G'.isotropic
    (!out) (!out') hGauge hPlane τ
  cases out <;> cases out' <;> exact he

include hH in
/-- The actual scalar coefficient paths agree on arbitrary matched chord
faces, using the prescribed section paths and the physical extending
determinant frames on those entire faces. -/
theorem endPhase_eq_at_matched_ends
    (out out' : Bool) (hkl : k out = l out') :
    G.endPhase out = G'.endPhase out' := by
  have hSection (t : I) :
      TopPair.Hom.fst G.square (edge (!out), t) =
        TopPair.Hom.fst G'.square (edge (!out'), t) := by
    have he : TopPair.Hom.fst G.square (side out, t) =
        TopPair.Hom.fst G'.square (side out', t) := by
      rw [G.endSection, G'.endSection, hkl]
    cases out <;> cases out' <;> exact he
  have hFrame (t : I) :
      R.roundDeterminantFrame form hform (edge (!out), t) =
        R'.roundDeterminantFrame form hform (edge (!out'), t) := by
    have he := R.roundDeterminantFrame_eq_at_matched_ends form hform R' ε hH hH
      G.endPoint G'.endPoint out out' hkl t
    cases out <;> cases out' <;> exact he
  exact framedSquareEndPhase_eq (X := TopCat.of (Fin 3 → UnitSphere))
    blockDeterminantSquareCore G.square G'.square
    (R.roundDeterminantFrame form hform) (R'.roundDeterminantFrame form hform)
    (R.roundDeterminantFrame_ne_zero form hform) (R'.roundDeterminantFrame_ne_zero form hform)
    G.projection G'.projection (!out) (!out') hSection hFrame

include hH in
/-- Every geometric correction term is intrinsic to the common original
chord. The identity applies equally to paired inputs, paired outputs, or
an input and an output in a broken strip chain. -/
theorem correction_eq_at_matched_ends
    (out out' : Bool) (hkl : k out = l out') :
    G.correction out = G'.correction out' := by
  have hPrism :
      G.prism.comp ⟨fun t ↦ (t, side out), continuous_id.prodMk continuous_const⟩ =
        G'.prism.comp ⟨fun t ↦ (t, side out'), continuous_id.prodMk continuous_const⟩ :=
    ContinuousMap.ext fun t ↦ G.prism_eq_at_matched_ends G' hH out out' hkl t
  have hEnd := G.endPhase_eq_at_matched_ends G' hH out out' hkl
  unfold correction
  rw [hkl, hPrism, hEnd]

end JainFirst.Pairwise.TrineAmbient.TrineSpatialGeometricIndexData
