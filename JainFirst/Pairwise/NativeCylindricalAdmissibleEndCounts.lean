module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreCounts

/-!
# Original diagonal end counts throughout the admissible family

Every member of the constructed supported family has the same full compact
end equations and the same original native diagonal strips as its compact
ends. Literal insertion and projection preserve the full real-translation
quotients, their topology, isolated points and the geometrically restricted
common labelled evaluation.

Only finiteness of the original compact isolated carrier is assumed when
forming a sum. The ambient finiteness is derived from the homeomorphism.
Regularity, continuation maps and off-diagonal compactification are separate.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalAdmissibleEnds

open Floer Floer.SplitProduct GraphTrace NativeCylindricalOriginalEnds
  NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxErrors 1

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Rest" => (RD → UnitSphere)
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Irest" => sphereProductModel RD
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) Irest)
local notation "Ambient" => CobordismFixedBoundaryAmbient Rest

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance : IsManifold Irest ∞ Rest :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

variable {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge hRef upper hUpper s a)
  (b : JainFirst.Analysis.HilbertParameters)
  (P' : Set (NativeCylindricalReindex.Compact edge))
  (rest : Set (NativeCylindricalReindex.RemainingDart edge → UnitSphere))

local notation "A" => F.data b
local notation "Q" => actualCompactEnds edge hRef upper hUpper s a
local notation "hA" => ActualFamily.hamiltonian_zero F b
local notation "hQ" => NativeCylindricalActualEnds.compactEnd_hamiltonian edge hRef upper hUpper s a
local notation "hπ" => ActualFamily.exterior_J F b

/-- The entire original vertical end equation is retained at every real
transverse time by every member of the same supported family. -/
theorem shared_vertical_J (i : Fin 3) (t : ℝ) (p : Compact)
    (v : TangentSpace Icompact p) :
    (F.data b).complexStructure.tangentEndomorphism
        (t, ((nativeCylindricalSelectedEndPoint W i, p.1), p.2)) ((0, v.1), v.2) =
      ((0, ((Q i).complexStructure.tangentEndomorphism (t, p) v).1),
        ((Q i).complexStructure.tangentEndomorphism (t, p) v).2) :=
  ActualFamily.vertical_J F b i t p v

section Outgoing

local notation "c" => cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing
local notation "Upper" => NativeCylindricalDiagonal.Fibre.compactUpper hR rest c
local notation "EndChord" => HamiltonianChord (Q 0) P' Upper
local notation "AmbientChord" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.outgoingProfile P') (cobordismFixedBoundaryUpper hR rest)

theorem outgoing_vertical_J (t : ℝ) (p : Compact)
    (v : TangentSpace Icompact p) :
    (A).complexStructure.tangentEndomorphism
        (t, NativeCylindricalDiagonal.Fibre.compactInsertion c p) ((0, v.1), v.2) =
      ((0, ((Q 0).complexStructure.tangentEndomorphism (t, p) v).1),
        ((Q 0).complexStructure.tangentEndomorphism (t, p) v).2) :=
  shared_vertical_J F b 0 t p v

local notation "hEnd" => outgoing_vertical_J F b

/-- Insert an actual compact outgoing chord into the unique constructed
outgoing fibre of the same original cylindrical datum. -/
def outgoingChord (x : EndChord) : AmbientChord :=
  NativeCylindricalDiagonal.Fibre.insertChord hR W.outgoingProfile W.outgoingCrossing
    P' rest A (Q 0) hA (hQ 0) x

/-- All original outgoing generators are obtained; this is the complete
ambient Hamiltonian-chord carrier. -/
def outgoingChordEquiv : EndChord ≃ AmbientChord :=
  NativeCylindricalDiagonal.Fibre.outgoingChordEquiv W P' rest A (Q 0) hA (hQ 0)

variable {input output : HamiltonianChord
    (actualCompactEnds edge hRef upper hUpper s a 0) P'
    (NativeCylindricalDiagonal.Fibre.compactUpper hR rest
      (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing))}

local notation "ia" => outgoingChord F b P' rest input
local notation "ib" => outgoingChord F b P' rest output

/-- Original outgoing finite-energy strips correspond under literal
projection and insertion for the same permitted family member, with no supplied split premise. -/
def outgoingStripHomeomorph : Strip (Q 0) input output ≃ₜ Strip A ia ib :=
  NativeCylindricalDiagonal.Fibre.outgoingStripHomeomorph W P' rest A (Q 0)
    hA (hQ 0) hπ hEnd

/-- The same original real-translation quotient is retained. -/
def outgoingModuliHomeomorph : StripModuli input output ≃ₜ StripModuli ia ib :=
  NativeCylindricalDiagonal.Fibre.outgoingModuliHomeomorph W P' rest A (Q 0)
    hA (hQ 0) hπ hEnd

/-- All original isolated outgoing strips are retained, without a
regularity hypothesis or a selected representative subspace. -/
def outgoingIsolatedHomeomorph : IsolatedStrip input output ≃ₜ IsolatedStrip ia ib :=
  NativeCylindricalDiagonal.Fibre.outgoingIsolatedStripHomeomorph W P' rest A (Q 0)
    hA (hQ 0) hπ hEnd

theorem outgoing_finite_iff : Finite (IsolatedStrip input output) ↔
    Finite (IsolatedStrip ia ib) :=
  (outgoingIsolatedHomeomorph F b P' rest).toEquiv.finite_iff

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (eval : PolygonClass
    (TopCat.of (CobordismFixedBoundaryAmbient
      (NativeCylindricalReindex.RemainingDart edge → UnitSphere)))
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

/-- The complete original ambient outgoing count, with ambient finiteness
derived from the finite compact isolated carrier. -/
def outgoingWeightedCount [Fintype (IsolatedStrip input output)] : K :=
  NativeCylindricalDiagonal.Fibre.outgoingWeightedCount
    (a := input) (b := output) W P' rest A (Q 0) hA (hQ 0) hπ hEnd eval χ

/-- The actual perturbed outgoing count equals the original compact
end count for the geometrically restricted common evaluation. -/
theorem outgoingWeightedCount_eq [Fintype (IsolatedStrip input output)] :
    outgoingWeightedCount (input := input) (output := output)
      F b P' rest eval χ =
      ∑ q : IsolatedStrip input output,
        (χ (Multiplicative.ofAdd
          ((NativeCylindricalDiagonal.Fibre.restrictedEvaluation hR
            W.outgoingProfile W.outgoingCrossing P' rest eval) q.val.polygonClass)) : K) :=
  NativeCylindricalDiagonal.Fibre.outgoingWeightedCount_eq
    (a := input) (b := output) W P' rest A (Q 0) hA (hQ 0) hπ hEnd eval χ

end Outgoing

/-- The actual incoming torus and antidiagonal crossings, in the order
of the same original compact end family. -/
def incomingParameter (W : NativeCylindricalTestWindow hR) (i : Fin 2) : ℝ := ![W.torusCrossing, W.antidiagonalCrossing] i

theorem incomingParameter_point (i : Fin 2) :
    cobordismFixedPlanarParam W.incomingProfile (incomingParameter W i) =
      nativeCylindricalSelectedEndPoint W i.succ := by
  fin_cases i <;> rfl

section Incoming

variable (i : Fin 2)

local notation "x" => incomingParameter W i
local notation "c" => cobordismFixedPlanarParam W.incomingProfile x
local notation "Upper" => NativeCylindricalDiagonal.Fibre.compactUpper hR rest c
local notation "EndChord" => HamiltonianChord (Q i.succ) P' Upper
local notation "AmbientChord" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)

theorem incoming_vertical_J (t : ℝ) (p : Compact)
    (v : TangentSpace Icompact p) :
    (A).complexStructure.tangentEndomorphism
        (t, NativeCylindricalDiagonal.Fibre.compactInsertion c p) ((0, v.1), v.2) =
      ((0, ((Q i.succ).complexStructure.tangentEndomorphism (t, p) v).1),
        ((Q i.succ).complexStructure.tangentEndomorphism (t, p) v).2) := by
  change (A).complexStructure.tangentEndomorphism (t, ((c, p.1), p.2)) ((0, v.1), v.2) = _
  rw [incomingParameter_point]
  exact shared_vertical_J F b i.succ t p v

local notation "hEnd" => incoming_vertical_J F b i

/-- Insert either original compact incoming chord into its actual selected
torus or antidiagonal fibre, retaining the same shared datum. -/
def incomingChord (z : EndChord) : AmbientChord :=
  NativeCylindricalDiagonal.Fibre.insertChord hR W.incomingProfile x
    P' rest A (Q i.succ) hA (hQ i.succ) z

/-- Each original incoming end chord parametrizes the entire original
ambient chord fibre at that exact complex crossing. -/
def incomingChordEquiv : EndChord ≃
    {z : AmbientChord // (z.val chordStart).1.1 = c} :=
  NativeCylindricalDiagonal.Fibre.chordFibreEquiv hR W.incomingProfile x
    P' rest A (Q i.succ) hA (hQ i.succ)

variable {input output : HamiltonianChord
    (actualCompactEnds edge hRef upper hUpper s a i.succ) P'
    (NativeCylindricalDiagonal.Fibre.compactUpper hR rest
      (cobordismFixedPlanarParam W.incomingProfile (incomingParameter W i)))}

local notation "ia" => incomingChord F b P' rest i input
local notation "ib" => incomingChord F b P' rest i output

/-- Literal compact-end projection identifies the entire incoming
diagonal strip carrier for the same permitted family member. -/
def incomingStripHomeomorph : Strip (Q i.succ) input output ≃ₜ Strip A ia ib :=
  NativeCylindricalDiagonal.Fibre.incomingStripHomeomorph W P' rest A (Q i.succ)
    hA (hQ i.succ) hπ x hEnd

/-- This diagonal identification retains the original native translation
quotient and its unchanged quotient topology. -/
def incomingModuliHomeomorph : StripModuli input output ≃ₜ StripModuli ia ib :=
  NativeCylindricalDiagonal.Fibre.incomingModuliHomeomorph W P' rest A (Q i.succ)
    hA (hQ i.succ) hπ x hEnd

/-- The whole original isolated incoming diagonal carrier corresponds to
its actual compact end, with no imposed count identity. -/
def incomingIsolatedHomeomorph : IsolatedStrip input output ≃ₜ IsolatedStrip ia ib :=
  NativeCylindricalDiagonal.Fibre.incomingIsolatedStripHomeomorph W P' rest A (Q i.succ)
    hA (hQ i.succ) hπ x hEnd

theorem incoming_finite_iff : Finite (IsolatedStrip input output) ↔
    Finite (IsolatedStrip ia ib) :=
  (incomingIsolatedHomeomorph F b P' rest i).toEquiv.finite_iff

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (eval : PolygonClass
    (TopCat.of (CobordismFixedBoundaryAmbient
      (NativeCylindricalReindex.RemainingDart edge → UnitSphere)))
    (stripLabels (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

/-- The complete incoming diagonal count for the same permitted family member,
requiring only finiteness of the corresponding compact isolated carrier. -/
def incomingWeightedCount [Fintype (IsolatedStrip input output)] : K :=
  NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount
    (a := input) (b := output) W P' rest A (Q i.succ)
    hA (hQ i.succ) hπ x hEnd eval χ

/-- Both original incoming diagonal counts equal their actual compact
end counts with the same restricted ambient labelled evaluation. -/
theorem incomingWeightedCount_eq [Fintype (IsolatedStrip input output)] :
    incomingWeightedCount (input := input) (output := output)
      F b P' rest i eval χ =
      ∑ q : IsolatedStrip input output,
        (χ (Multiplicative.ofAdd
          ((NativeCylindricalDiagonal.Fibre.restrictedEvaluation hR
            W.incomingProfile x P' rest eval) q.val.polygonClass)) : K) :=
  NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount_eq
    (a := input) (b := output) W P' rest A (Q i.succ) hA (hQ i.succ) hπ x hEnd eval χ

end Incoming

end JainFirst.Pairwise.NativeCylindricalAdmissibleEnds
