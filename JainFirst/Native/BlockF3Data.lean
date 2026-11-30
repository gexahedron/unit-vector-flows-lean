module

public import JainFirst.Native.BlockF2Spectral
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Native.BlockF2Spectral
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.NativeInterface.V2.Strips

/-!
# Corner-fixed, zero-Hamiltonian data for the vertex block

The strip structure may vary with time and target. Its values at both boundary
times are fixed on the entire target, and its values near every corner are fixed
at every time. These are conditions on actual native data, not a regularity
certificate. The constant path satisfies them; regularity of a selected path is
a separate theorem.

The actual four chord maps, the smooth identity flow and the common spectral
bound survive this change of datum. In particular, none of the endpoint results
below requires the new strip equation to agree with the old equation away from
the frozen corner neighbourhood.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open NativeInterface.V2

/-- Actual smooth strip data for the round three-sphere product. -/
abbrev BlockPairData := NativeInterface.PairData (form := sphereProductForm (Fin 3))

/-- The global endpoint and relative corner constraints on a native smooth path.
Compatibility and independence of the longitudinal coordinate are already part of
`BlockPairData`. No surjectivity assertion occurs in this predicate. -/
def RelativeConditions (U : Set (Fin 3 → UnitSphere)) (A : BlockPairData) : Prop :=
  (∀ r x, A.hamiltonian (r, x) = 0) ∧
    (∀ x, A.complexStructure.tangentEndomorphism (0, x) =
      (potentialProductStructure (Fin 3)).toEndomorphism x) ∧
    (∀ x, A.complexStructure.tangentEndomorphism (1, x) =
      (potentialProductStructure (Fin 3)).toEndomorphism x) ∧
    ∀ r x, x ∈ U → A.complexStructure.tangentEndomorphism (r, x) =
      (potentialProductStructure (Fin 3)).toEndomorphism x

/-- The prescribed constant path satisfies the relative conditions on every set. -/
theorem stripData_relativeConditions (U : Set (Fin 3 → UnitSphere)) :
    RelativeConditions U stripData := by
  refine ⟨stripData_hamiltonian, ?_, ?_, ?_⟩ <;>
    intros <;> ext v <;> rw [stripData_complexStructure]

variable (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)

include hH

/-- Chords of every zero-Hamiltonian datum are the same actual constant corner maps. -/
@[expose] def cornerChordEquiv (t : ℝ) :
    Corner t ≃ HamiltonianChord A (vertexTorus t) trine where
  toFun := Native.Gluing.constantChord A hH
  invFun x := ⟨x.val chordStart, x.property.1,
    (Native.Gluing.chord_constant_of_zeroHamiltonian A hH x chordFinish) ▸ x.property.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    exact (Native.Gluing.chord_constant_of_zeroHamiltonian A hH x r).symm

/-- The corner equivalence preserves the literal path at every chord time. -/
@[simp] theorem cornerChordEquiv_apply_val {t : ℝ} (c : Corner t) (r : ChordInterval) :
    (cornerChordEquiv A hH t c).val r = c.val := rfl

/-- Varying only the compatible strip structure preserves the four-chord count. -/
theorem card_chord {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    Nat.card (HamiltonianChord A (vertexTorus t) trine) = 4 :=
  (Nat.card_congr (cornerChordEquiv A hH t).symm).trans (card_vertex_inter ht0 ht)

/-- Actual chord finiteness is independent of the permitted compatible path. -/
theorem finite_chord {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    Finite (HamiltonianChord A (vertexTorus t) trine) :=
  Nat.finite_of_card_ne_zero (by rw [card_chord A hH ht0 ht]; norm_num)

/-- The transverse embedded branes remain nondegenerate for every zero-Hamiltonian path. -/
theorem nondegeneratePair {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    NondegeneratePair A blockNondegenerate
      (I₀ := LowerModel) (I₁ := UpperModel) (lowerParam t) upperParam
      (fun _ x ↦ x) := by
  obtain ⟨h₀, h₁, _, hT⟩ := block_nondegeneratePair_v2 ht0 ht
  exact ⟨h₀, h₁, hamiltonianFlow_zero A hH, hT⟩

/-- Fixing the path at a corner preserves its entire actual asymptotic operator. -/
theorem corner_endSpectralRealization {t : ℝ} (c : Corner t)
    (hJ : ∀ r, A.complexStructure.tangentEndomorphism (r, c.val) =
      (potentialProductStructure (Fin 3)).toEndomorphism c.val)
    {gap : ℝ}
    (hgap : EndSpectralRealization stripData (lowerBrane t) upperBrane
      (fun _ x ↦ x) (Block.cornerChord c) gap) :
    EndSpectralRealization A (lowerBrane t) upperBrane
      (fun _ x ↦ x) (cornerChordEquiv A hH t c) gap := by
  obtain ⟨hpath, frame, J, F₀, F₁, hframe, hcomplex, hlower, hupper, hbound⟩ := hgap
  refine ⟨hpath, frame, J, F₀, F₁, hframe, ?_, hlower, hupper, hbound⟩
  intro r hr v
  have h := hcomplex r hr v
  change J r (frame r v) = frame r
    (A.complexStructure.tangentEndomorphism (r, c.val) v)
  change J r (frame r v) = frame r
    (stripData.complexStructure.tangentEndomorphism (r, c.val) v) at h
  rw [hJ]
  rw [stripData_complexStructure] at h
  exact h

/-- One common SLF2 weight and spectral gap work for every permitted relative datum.
The neighbourhood and path are fixed before quantifying over all native chords. -/
theorem exists_endSpectralRealization {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    {U : Set (Fin 3 → UnitSphere)} (hU : (vertexTorus t ∩ trine : Set _) ⊆ U)
    (hA : RelativeConditions U A) :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      ∀ x : HamiltonianChord A (vertexTorus t) trine,
        EndSpectralRealization A (lowerBrane t) upperBrane (fun _ y ↦ y) x gap := by
  obtain ⟨gap, δ, hadm, hspectral⟩ := exists_block_endSpectralRealization ht0 ht
  refine ⟨gap, δ, hadm, fun x ↦ ?_⟩
  let c := (cornerChordEquiv A hH t).symm x
  have hx := (cornerChordEquiv A hH t).apply_symm_apply x
  rw [← hx]
  exact corner_endSpectralRealization A hH c
    (fun r ↦ hA.2.2.2 r c.val (hU c.property)) (hspectral (Block.cornerChord c))

end JainFirst.Native.Slice.Block.F3
