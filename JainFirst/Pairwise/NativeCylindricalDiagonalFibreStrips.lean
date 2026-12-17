module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps
import all JainFirst.Floer.StripCore

/-!
# Actual native chords and finite-energy strips in one cylindrical end fibre

The compact upper boundary is the literal fibre of the full completed trace.
At the constructed crossings it is proved equal to the full outgoing surgery
sphere, incoming torus, or incoming antidiagonal, with every remaining factor.
Constant-fibre insertion and projection then construct inverse maps on actual
native chords and finite-energy strips. The equations and energies follow
from the concrete derivative and product-form identities in `FibreMaps`.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

/-- The literal compact upper boundary in one fixed planar fibre of the
original completed cylindrical trace, retaining the remaining upper brane. -/
def compactUpper {N : Type} {R : ℝ} (hR : 0 < R) (rest : Set N) (c : ℂ) :
    Set (Pair × N) := {p | (c, p.1) ∈ cylindricalTrace hR ∧ p.2 ∈ rest}

theorem compactUpper_outgoing {N : Type} {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (rest : Set N) :
    compactUpper hR rest (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing) =
      nativeSmoothedSurgerySphere R ×ˢ rest := by
  ext p
  simp only [compactUpper, mem_ofPred_eq, W.outgoing_incidence, true_and, mem_prod, eq_self]

theorem compactUpper_torus {N : Type} {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (rest : Set N) :
    compactUpper hR rest (cobordismFixedPlanarParam W.incomingProfile W.torusCrossing) =
      {p : Pair | (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0} ×ˢ rest := by
  ext p
  simp only [compactUpper, mem_ofPred_eq, W.incoming_incidence,
    W.incoming_crossing_order.ne.symm, false_and, or_false, true_and, mem_prod, eq_self]

theorem compactUpper_antidiagonal {N : Type} {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (rest : Set N) :
    compactUpper hR rest
        (cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing) =
      {p : Pair | p.1 = -p.2} ×ˢ rest := by
  ext p
  simp only [compactUpper, mem_ofPred_eq, W.incoming_incidence,
    W.incoming_crossing_order.ne, false_and, false_or, true_and, mem_prod, eq_self]

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "C" => (Pair × N)
local notation "IC" => ModelWithCorners.prod Iₚ I

variable {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (x : ℝ)
  (P' : Set (Pair × N)) (rest : Set N)
  {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN)) (B : StripData (compactForm formN))
  (hA : ∀ t p, A.hamiltonian (t, p) = 0)
  (hB : ∀ t p, B.hamiltonian (t, p) = 0)

local notation "c" => cobordismFixedPlanarParam σ x
local notation "EndChord" => HamiltonianChord B P' (compactUpper hR rest c)
local notation "AmbientChord" => HamiltonianChord A
  (cobordismFixedBoundaryLower σ P') (cobordismFixedBoundaryUpper hR rest)

include hA hB x in
/-- Insert a complete original compact-end chord into the actual cylindrical
intersection. Both Hamiltonians are zero, so the resulting path is the same
literal constant chord at every time. -/
def insertChord (a : EndChord) : AmbientChord :=
  Native.Gluing.constantChord A hA ⟨compactInsertion c (a.val chordStart),
    ⟨⟨x, rfl⟩, a.property.1⟩, by
      have h := a.property.2.1
      rw [Native.Gluing.chord_constant_of_zeroHamiltonian B hB a chordFinish] at h
      exact h⟩

@[simp] theorem insertChord_val (a : EndChord) (t : ChordInterval) :
    (insertChord hR σ x P' rest A B hA hB a).val t = compactInsertion c (a.val t) := by
  change compactInsertion c (a.val chordStart) = compactInsertion c (a.val t)
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian B hB a t]

include hA hB in
/-- Project every complete original chord in the fixed fibre to the literal
compact-end problem; no finite or selected generator carrier is substituted. -/
def projectChord (a : AmbientChord) (hc : (a.val chordStart).1.1 = c) : EndChord :=
  Native.Gluing.constantChord B hB ⟨compactProjection (a.val chordStart), a.property.1.2, by
    have h := a.property.2.1
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hA a chordFinish] at h
    change (c, (a.val chordStart).1.2) ∈ cylindricalTrace hR ∧ (a.val chordStart).2 ∈ rest
    rw [← hc]
    exact h⟩

@[simp] theorem projectChord_val (a : AmbientChord)
    (hc : (a.val chordStart).1.1 = c) (t : ChordInterval) :
    (projectChord hR σ x P' rest A B hA hB a hc).val t = compactProjection (a.val t) := by
  change compactProjection (a.val chordStart) = compactProjection (a.val t)
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hA a t]

theorem projectChord_insertChord (a : EndChord) :
    projectChord hR σ x P' rest A B hA hB
      (insertChord hR σ x P' rest A B hA hB a) (by rfl) = a := by
  apply Subtype.ext
  ext t : 1
  rw [projectChord_val, insertChord_val]
  rfl

theorem insertChord_projectChord (a : AmbientChord)
    (hc : (a.val chordStart).1.1 = c) :
    insertChord hR σ x P' rest A B hA hB
      (projectChord hR σ x P' rest A B hA hB a hc) = a := by
  apply Subtype.ext
  ext t : 1
  rw [insertChord_val, projectChord_val,
    Native.Gluing.chord_constant_of_zeroHamiltonian A hA a t]
  exact Prod.ext (Prod.ext hc.symm rfl) rfl

/-- Every original compact-end chord corresponds to exactly one complete
original cylindrical chord in that fibre. -/
def chordFibreEquiv : EndChord ≃ {a : AmbientChord // (a.val chordStart).1.1 = c} where
  toFun a := ⟨insertChord hR σ x P' rest A B hA hB a, rfl⟩
  invFun a := projectChord hR σ x P' rest A B hA hB a.val a.property
  left_inv := projectChord_insertChord hR σ x P' rest A B hA hB
  right_inv a := Subtype.ext (insertChord_projectChord hR σ x P' rest A B hA hB a.val a.property)

variable (hJ : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism (t, compactInsertion (cobordismFixedPlanarParam σ x) p)
      ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P' (compactUpper hR rest (cobordismFixedPlanarParam σ x))}

local notation "ia" => insertChord hR σ x P' rest A B hA hB a
local notation "ib" => insertChord hR σ x P' rest A B hA hB b

include hJ in
/-- Insertion constructs a genuine finite-energy strip for the original
cylindrical branes, with the original native equation and end chords. -/
def insertStrip (u : Strip B a b) : Strip A ia ib where
  map := insertMap c u.map
  atOutput t := by
    change compactInsertion c (u.map (chordStart, t)) = _
    rw [u.atOutput, insertChord_val]
  atInput t := by
    change compactInsertion c (u.map (chordFinish, t)) = _
    rw [u.atInput, insertChord_val]
  atLower s := ⟨⟨x, rfl⟩, u.atLower s⟩
  atUpper s := u.atUpper s
  smooth := insertMap_smooth c u.smooth
  equation z hz := (insertMap_equation_iff A B hA hB c hJ u.smooth hz).mpr (u.equation z hz)
  finiteEnergy := u.finiteEnergy.congr_fun
    (fun z hz ↦ (insertMap_density A B hA hB c u.smooth hz).symm)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

include hJ in
/-- Restriction of an actual cylindrical strip in the fixed fibre is a
genuine native end strip, including its finite geometric energy. -/
def projectStrip (u : Strip A ia ib) (hc : ∀ p, (u.map p).1.1 = c) : Strip B a b where
  map := projectMap u.map
  atOutput t := by
    change compactProjection (u.map (chordStart, t)) = _
    rw [u.atOutput, insertChord_val]
    rfl
  atInput t := by
    change compactProjection (u.map (chordFinish, t)) = _
    rw [u.atInput, insertChord_val]
    rfl
  atLower s := (u.atLower s).2
  atUpper s := by
    change (c, (u.map (s, chordFinish)).1.2) ∈ cylindricalTrace hR ∧
      (u.map (s, chordFinish)).2 ∈ rest
    rw [← hc (s, chordFinish)]
    exact u.atUpper s
  smooth := projectMap_smooth u.smooth
  equation z hz := by
    apply (insertMap_equation_iff A B hA hB c hJ (projectMap_smooth u.smooth) hz).mp
    rw [insertMap_projectMap c u.map hc]
    exact u.equation z hz
  finiteEnergy := u.finiteEnergy.congr_fun (fun z hz ↦ by
    have h := insertMap_density A B hA hB c (projectMap_smooth u.smooth) hz
    rwa [insertMap_projectMap c u.map hc] at h)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

private theorem strip_ext_map {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {form : SmoothTwoForm I' M'} {D : StripData form}
    {L₀ L₁ : Set M'} {p q : HamiltonianChord D L₀ L₁} {u v : Strip D p q}
    (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

theorem projectStrip_insertStrip (u : Strip B a b) :
    projectStrip hR σ x P' rest A B hA hB hJ
      (insertStrip hR σ x P' rest A B hA hB hJ u) (fun _ ↦ rfl) = u :=
  strip_ext_map (projectMap_insertMap c u.map)

theorem insertStrip_projectStrip (u : Strip A ia ib) (hc : ∀ p, (u.map p).1.1 = c) :
    insertStrip hR σ x P' rest A B hA hB hJ
      (projectStrip hR σ x P' rest A B hA hB hJ u hc) = u :=
  strip_ext_map (insertMap_projectMap c u.map hc)

/-- An equivalence constructed on the actual finite-energy native strip
carriers in the constant fibre, not a supplied correspondence. -/
def stripFibreEquiv : Strip B a b ≃ {u : Strip A ia ib // ∀ p, (u.map p).1.1 = c} where
  toFun u := ⟨insertStrip hR σ x P' rest A B hA hB hJ u, fun _ ↦ rfl⟩
  invFun u := projectStrip hR σ x P' rest A B hA hB hJ u.val u.property
  left_inv := projectStrip_insertStrip hR σ x P' rest A B hA hB hJ
  right_inv u := Subtype.ext (insertStrip_projectStrip hR σ x P' rest A B hA hB hJ u.val u.property)

theorem insertStrip_energy (u : Strip B a b) :
    (insertStrip hR σ x P' rest A B hA hB hJ u).energy = u.energy := by
  exact setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
    (fun z hz ↦ insertMap_density A B hA hB c u.smooth hz)

theorem projectStrip_energy (u : Strip A ia ib) (hc : ∀ p, (u.map p).1.1 = c) :
    (projectStrip hR σ x P' rest A B hA hB hJ u hc).energy = u.energy := by
  have h := insertStrip_energy hR σ x P' rest A B hA hB hJ
    (projectStrip hR σ x P' rest A B hA hB hJ u hc)
  rw [insertStrip_projectStrip] at h
  exact h.symm

theorem insertStrip_nonstationary_iff (u : Strip B a b) :
    (insertStrip hR σ x P' rest A B hA hB hJ u).Nonstationary ↔ u.Nonstationary := by
  constructor
  · rintro ⟨s, s', t, h⟩
    exact ⟨s, s', t, fun he ↦ h (congrArg (compactInsertion c) he)⟩
  · rintro ⟨s, s', t, h⟩
    exact ⟨s, s', t, fun he ↦ h (congrArg compactProjection he)⟩

/-- Once actual geometric confinement puts all original strips in the
fibre, the same explicit maps identify the whole native strip carriers. -/
def stripEquiv (hc : ∀ u : Strip A ia ib, ∀ p, (u.map p).1.1 = c) : Strip B a b ≃ Strip A ia ib where
  toFun := insertStrip hR σ x P' rest A B hA hB hJ
  invFun u := projectStrip hR σ x P' rest A B hA hB hJ u (hc u)
  left_inv := projectStrip_insertStrip hR σ x P' rest A B hA hB hJ
  right_inv u := insertStrip_projectStrip hR σ x P' rest A B hA hB hJ u (hc u)

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
