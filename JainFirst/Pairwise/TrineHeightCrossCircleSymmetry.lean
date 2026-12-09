module

public import JainFirst.Pairwise.TrineHeightFamilyParity
public import JainFirst.Pairwise.TrineHeightIsolatedSymmetries
public import JainFirst.Native.StripReversalIndexEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Native.StripReversalIsolated

/-!
# Original isolated strips between the two clean circles

The physical factor swap reverses the endpoints of a strip joining the
two circles at the same height bit. It preserves the full geometric
energy and isolation in the original translation quotient. At a uniform
small weight, actual isolated regularity supplies an original index-one
representative for every such quotient point.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

/-- The literal factor swap on the original global-label chord carrier. -/
def trineHeightSwappedChord (c : HamiltonianChord D globalTrine globalEquators) :
    HamiltonianChord D globalTrine globalEquators :=
  (prescribedHeightSwapReversal ε D hH hρ hP).chord
    ((prescribedHeightReversal ε D hH hρ).chord c)

/-- The factor swap changes precisely the clean-circle label. -/
@[simp] theorem trineHeightSwappedChord_prescribed (other bit : Bool) :
    trineHeightSwappedChord ε D hH hρ hP (prescribedHeightChord D ε hH other bit) =
      prescribedHeightChord D ε hH (!other) bit := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  rw [trineHeightSwappedChord, prescribedHeightSwap_chord_apply]
  change swapLast (globalArcEndPoint other bit) = globalArcEndPoint (!other) bit
  exact swapLast_globalArcEndPoint other bit

/-- The actual factor-swap homeomorphism preserves the original quotient energy. -/
theorem trineHeightSwapIsolated_energy
    {input output : HamiltonianChord D globalTrine globalEquators}
    (q : IsolatedStrip input output) :
    (prescribedHeightSwapIsolated ε D hH hρ hP q).val.energy = q.val.energy := by
  change ((prescribedHeightSwapReversal ε D hH hρ hP).stripModuliHomeomorph
    ((prescribedHeightReversal ε D hH hρ).stripModuliHomeomorph q.val)).energy = _
  rw [StripAntiSymmetry.stripModuliHomeomorph_energy,
    StripAntiSymmetry.stripModuliHomeomorph_energy]

include hρ hP in
/-- Every original isolated cross-circle orbit has an original isolated
orbit in the reverse endpoint fibre with exactly the same full energy. -/
theorem exists_trineHeight_crossCircle_reverse_isolated
    (other bit : Bool)
    (q : IsolatedStrip (prescribedHeightChord D ε hH other bit)
      (prescribedHeightChord D ε hH (!other) bit)) :
    ∃ r : IsolatedStrip (prescribedHeightChord D ε hH (!other) bit)
      (prescribedHeightChord D ε hH other bit), r.val.energy = q.val.energy := by
  have h : ∃ r : IsolatedStrip
      (trineHeightSwappedChord ε D hH hρ hP (prescribedHeightChord D ε hH other bit))
      (trineHeightSwappedChord ε D hH hρ hP (prescribedHeightChord D ε hH (!other) bit)),
      r.val.energy = q.val.energy :=
    ⟨prescribedHeightSwapIsolated ε D hH hρ hP q,
      trineHeightSwapIsolated_energy ε D hH hρ hP q⟩
  have hx := trineHeightSwappedChord_prescribed ε D hH hρ hP other bit
  have hy := trineHeightSwappedChord_prescribed ε D hH hρ hP (!other) bit
  simp only [Bool.not_not] at hy
  rw [hx, hy] at h
  exact h

/-- Opposite endpoint parity forces equal height bits between different circles. -/
theorem trineHeight_crossCircle_bits_eq_of_parity
    (hε : 0 < ε) (hπ : ε < Real.pi) (other b c : Bool)
    (hParity : trineHeightChordDegree ε hε hπ hH
        (prescribedHeightChord D ε hH other b) =
      trineHeightChordDegree ε hε hπ hH
        (prescribedHeightChord D ε hH (!other) c) + 1) : b = c := by
  simp only [trineHeightChordDegree_prescribed] at hParity
  revert hParity
  cases other <;> cases b <;> cases c <;> decide

/-- At one weight interval before the datum, every original isolated
regular orbit has an actual certified representative of full index one. -/
theorem exists_trineHeight_family_uniform_isolated_indexOne_representative
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ → TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (q : IsolatedStrip input output),
        ∃ (u : Strip D input output) (hu : u.Nonstationary)
          (T : StripProductTransport (trineSpatialIndexedMap u.map)),
          stripPoint D input output ⟨u, hu⟩ = q.val ∧ u.energy = q.val.energy ∧
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex u T δ 1 := by
  obtain ⟨κI, hκI, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨κF, hκF, hForward⟩ :=
    exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated ε hε hπ
  refine ⟨min κI κF, lt_min hκI hκF,
    fun D hH hRound δ hδ hδκ hRegular input output q ↦ ?_⟩
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  have hPoint : stripPoint D input output u = q.val := hu
  have hIso : IsOpen ({stripPoint D input output u} : Set (StripModuli input output)) := by
    rw [hPoint]
    exact q.property
  obtain ⟨T, hCert, hOnto⟩ := hRegular input output u.val u.property hIso
  obtain ⟨m, _, hm, _, _, _⟩ :=
    hRelative D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _))
      input output u.val u.val T T hCert hCert
  have hmOne := hForward D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
    input output u.val u.property T hCert m hm hOnto hIso
  have hEnergy : u.val.energy = q.val.energy := by
    rw [← hu, StripModuli.energy_mk]
  exact ⟨u.val, u.property, T, hPoint, hEnergy, hCert, hmOne ▸ hm⟩

end JainFirst.Pairwise.TrineAmbient
