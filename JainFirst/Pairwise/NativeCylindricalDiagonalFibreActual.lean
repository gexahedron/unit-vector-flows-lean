module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli

/-!
# Actual cylindrical end-strip and isolated-fibre identifications

The original strip equation and actual test-profile geometry prove the
constant-fibre hypothesis used by the explicit restriction/insertion maps.
Consequently the full original outgoing strip carrier, and each diagonal
incoming strip carrier, are homeomorphic to their native compact-end strip
carriers. The same holds for the genuine translation quotients and their
isolated points. The end upper branes are the exact full fibres identified
with the surgery sphere, torus and antidiagonal in `FibreStrips`.

The geometric premises are zero Hamiltonians, projection splitting outside
the concrete central rectangle, and agreement with the chosen compact-end
structure on vertical tangents in the specified fibre. No correspondence of
strips, equations, energies, quotients, or isolated points is assumed.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)
  {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN)) (B : StripData (compactForm formN))
  (hA : ∀ t p, A.hamiltonian (t, p) = 0)
  (hB : ∀ t p, B.hamiltonian (t, p) = 0)
  (hπ : ∀ (t : ℝ) (p : CobordismFixedBoundaryAmbient N),
    cobordismFixedBoundary_planarProjection (N := N) (I := I) p ∈ exteriorRegion W →
    ∀ v : TangentSpace (ModelWithCorners.prod Iₜ I) p,
      mvfderiv (ModelWithCorners.prod Iₜ I)
        (cobordismFixedBoundary_planarProjection (N := N) (I := I)) p
        (A.complexStructure.tangentEndomorphism (t, p) v) =
        Complex.I * mvfderiv (ModelWithCorners.prod Iₜ I)
          (cobordismFixedBoundary_planarProjection (N := N) (I := I)) p v)

section Outgoing

local notation "c" => cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing
local notation "EndChord" => HamiltonianChord B P' (compactUpper hR rest c)
local notation "AmbientChord" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.outgoingProfile P') (cobordismFixedBoundaryUpper hR rest)

include hA in
/-- The complete original outgoing chord has the exact constructed complex
coordinate, not just its real coordinate. -/
theorem outgoing_chord_point (a : AmbientChord) : (a.val chordStart).1.1 = c := by
  obtain ⟨r, hr⟩ := a.property.1.1
  have hre : (a.val chordStart).1.1.re = r := by
    simpa using congrArg Complex.re hr.symm
  have hrc : r = W.outgoingCrossing := hre.symm.trans
    (outgoing_chord_crossing W P' rest A hA a)
  rw [hrc] at hr
  exact hr.symm

include hA hB in
/-- All original outgoing generators are represented by the native compact
end chords. The surjectivity follows from actual chord incidence. -/
def outgoingChordEquiv : EndChord ≃ AmbientChord :=
  (chordFibreEquiv hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB).trans
    { toFun := Subtype.val
      invFun a := ⟨a, outgoing_chord_point W P' rest A hA a⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }

variable
  (hEnd : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism
        (t, compactInsertion (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing) p)
        ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P'
    (compactUpper hR rest (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing))}

local notation "ia" => insertChord hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB a
local notation "ib" => insertChord hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB b

include hπ in
/-- The actual outgoing geometry discharges confinement for every strip
between the original inserted end chords. -/
theorem outgoing_all_constant (u : Strip A ia ib) : ∀ p, (u.map p).1.1 = c := by
  intro p
  exact (outgoing_constant_projection W P' rest A hA hπ u p).trans rfl

include hπ hEnd in
/-- Full actual outgoing native strips are homeomorphic to the compact-end
strips under the explicit insertion and projection. -/
def outgoingStripHomeomorph : Strip B a b ≃ₜ Strip A ia ib :=
  stripHomeomorph hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB hEnd
    (outgoing_all_constant W P' rest A B hA hB hπ)

include hπ hEnd in
def outgoingModuliHomeomorph : StripModuli a b ≃ₜ StripModuli ia ib :=
  moduliHomeomorph hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB hEnd
    (outgoing_all_constant W P' rest A B hA hB hπ)

include hπ hEnd in
/-- The outgoing identification retains the actual original isolated
translation quotient; no regularity or finiteness is assumed. -/
def outgoingIsolatedStripHomeomorph : IsolatedStrip a b ≃ₜ IsolatedStrip ia ib :=
  isolatedStripHomeomorph hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB hEnd
    (outgoing_all_constant W P' rest A B hA hB hπ)

include hπ hEnd in
theorem outgoing_finite_isolated_iff : Finite (IsolatedStrip a b) ↔ Finite (IsolatedStrip ia ib) :=
  (outgoingIsolatedStripHomeomorph W P' rest A B hA hB hπ hEnd).toEquiv.finite_iff

end Outgoing

section Incoming

variable (x : ℝ)
  (hEnd : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism
        (t, compactInsertion (cobordismFixedPlanarParam W.incomingProfile x) p)
        ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P'
    (compactUpper hR rest (cobordismFixedPlanarParam W.incomingProfile x))}

local notation "c" => cobordismFixedPlanarParam W.incomingProfile x
local notation "ia" => insertChord hR W.incomingProfile x P' rest A B hA hB a
local notation "ib" => insertChord hR W.incomingProfile x P' rest A B hA hB b

include hπ in
/-- Equal-end incoming confinement is proved for every original strip;
the chosen fibre is not supplied as an image constraint. -/
theorem incoming_all_constant (u : Strip A ia ib) : ∀ p, (u.map p).1.1 = c := by
  intro p
  exact (incoming_same_end_constant_projection W P' rest A hA hπ u rfl p).trans rfl

include hπ hEnd in
/-- Each actual diagonal incoming strip carrier is homeomorphic to its
native compact-end carrier. At the two crossing parameters, `compactUpper`
is exactly the full torus or full antidiagonal times the remaining brane. -/
def incomingStripHomeomorph : Strip B a b ≃ₜ Strip A ia ib :=
  stripHomeomorph hR W.incomingProfile x P' rest A B hA hB hEnd
    (incoming_all_constant W P' rest A B hA hB hπ x)

include hπ hEnd in
def incomingModuliHomeomorph : StripModuli a b ≃ₜ StripModuli ia ib :=
  moduliHomeomorph hR W.incomingProfile x P' rest A B hA hB hEnd
    (incoming_all_constant W P' rest A B hA hB hπ x)

include hπ hEnd in
/-- Actual isolated points of either diagonal incoming quotient correspond
under the derived whole-strip end identification. -/
def incomingIsolatedStripHomeomorph : IsolatedStrip a b ≃ₜ IsolatedStrip ia ib :=
  isolatedStripHomeomorph hR W.incomingProfile x P' rest A B hA hB hEnd
    (incoming_all_constant W P' rest A B hA hB hπ x)

include hπ hEnd in
theorem incoming_finite_isolated_iff : Finite (IsolatedStrip a b) ↔ Finite (IsolatedStrip ia ib) :=
  (incomingIsolatedStripHomeomorph W P' rest A B hA hB hπ x hEnd).toEquiv.finite_iff

end Incoming

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
