module

public import JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Unconditional.PSS.NaryFilteredCounts

/-!
# Actual index and energy of the original base product

Restrict each original graph strip and each complete chord path to its
literal vertex blocks. Its base index is the sum of the actual local
full spatial indices retained by `LocalIndexSystem`; its physical energy
is the sum of the corresponding actual local energies.

Summing the constructed local source-minus-matched-chain identities gives
the exact base-product energy deficit. The selected family, original local
datum, positive weight, transports, complete chord paths and every source
and principal map are unchanged. No limiting energy or class conservation
is assumed. The product derivative identification is separate.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 TrineAmbient TrineReindex NativeBaseStage NativeInterface.V2
open GraphCoefficients JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "e" => vertexDartEquiv G φ
local notation "A" => (fun _ : V ↦ piData D)
local notation "H" => baseHamiltonian G φ axes F aL P
local notation "J" => baseComplexStructure G φ axes F aL P
local notation "L" => mem_vertexConstraint_iff G φ
local notation "U" => mem_base_torus G φ
local notation "Chord" => mixedStageChord G (P.data ∅) ∅

omit [DecidableEq V] in
/-- Restriction to an original vertex block preserves the same physical
energy under the tuple regrouping and identity boundary-label change. -/
theorem localBaseStrip_energy {i o : Chord} (u : Strip (P.data ∅) i o) (v : V) :
    (localBaseStrip G φ F aL P v u).energy =
      (blockStrip e A (P.data ∅) H J L U v u).energy := by
  classical
  change (tupleStrip D (blockStrip e A (P.data ∅) H J L U v u)).energy = _
  exact tupleStrip_energy D _

/-- The original Hamiltonian product has exactly the sum of the energies
of its retained literal local strips, including when the vertex set is empty. -/
theorem base_energy_eq_sum_local {i o : Chord} (u : Strip (P.data ∅) i o) :
    u.energy = ∑ v, (localBaseStrip G φ F aL P v u).energy := by
  classical
  rw [strip_energy_eq_sum_blocks e A (P.data ∅) H J L U]
  exact Finset.sum_congr rfl fun v _ ↦ (localBaseStrip_energy G φ P u v).symm

omit [DecidableEq V] in
/-- Original graph nonstationarity is detected by one of the same literal
local strips. No translation or independently selected factor is used. -/
theorem base_nonstationary_iff_exists_local {i o : Chord} (u : Strip (P.data ∅) i o) :
    u.Nonstationary ↔ ∃ v, (localBaseStrip G φ F aL P v u).Nonstationary := by
  classical
  rw [nonstationary_iff_exists_block e A (P.data ∅) H J L U]
  apply exists_congr
  intro v
  change (blockStrip e A (P.data ∅) H J L U v u).Nonstationary ↔
    (tupleStrip D (blockStrip e A (P.data ∅) H J L U v u)).Nonstationary
  exact (tupleStrip_nonstationary_iff D _).symm

/-- The sum of the actual retained full local operator indices. Its
identification with the original normalized product derivative is proved
separately using precisely these local `hasIndex` witnesses. -/
def baseIndex {δ : ℝ} (S : LocalIndexSystem D δ)
    {i o : Chord} (u : Strip (P.data ∅) i o) : ℤ :=
  ∑ v, S.index (localBaseStrip G φ F aL P v u)

omit [DecidableEq V] in
/-- Every actual base-product index is nonnegative. -/
theorem baseIndex_nonneg {δ : ℝ} (S : LocalIndexSystem D δ)
    {i o : Chord} (u : Strip (P.data ∅) i o) : 0 ≤ baseIndex G φ P S u := by
  classical
  exact Finset.sum_nonneg fun v _ ↦ S.index_nonneg (localBaseStrip G φ F aL P v u)

omit [DecidableEq V] in
/-- Every original nonstationary base strip has positive actual total
index, because at least one of its original local factors is nonstationary. -/
theorem baseIndex_pos {δ : ℝ} (S : LocalIndexSystem D δ)
    {i o : Chord} (u : Strip (P.data ∅) i o) (hu : u.Nonstationary) :
    1 ≤ baseIndex G φ P S u := by
  classical
  obtain ⟨v, hv⟩ := (base_nonstationary_iff_exists_local G φ P u).1 hu
  exact (S.index_pos (localBaseStrip G φ F aL P v u) hv).trans
    (Finset.single_le_sum
      (fun w _ ↦ S.index_nonneg (localBaseStrip G φ F aL P w u)) (Finset.mem_univ v))

omit [DecidableEq V] in
/-- A stationary original base strip has zero actual total index. -/
theorem baseIndex_zero {δ : ℝ} (S : LocalIndexSystem D δ)
    {i o : Chord} (u : Strip (P.data ∅) i o) (hu : ¬u.Nonstationary) :
    baseIndex G φ P S u = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v _
  apply S.index_zero
  intro hv
  exact hu ((base_nonstationary_iff_exists_local G φ P u).2 ⟨v, hv⟩)

/-- The original base physical energy deficit is pi times the deficit of
the same actual full local indices. Every complete chord match is transported
by the literal block restriction; no class or energy conservation input occurs. -/
theorem base_energy_sub_sum_eq_pi_mul_index_defect
    {δ : ℝ} (S : LocalIndexSystem D δ)
    {input output : Chord} (source : Strip (P.data ∅) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → Chord)
    (u : ∀ i, Strip (P.data ∅) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    source.energy - (∑ i, (u i).energy) =
      Real.pi * ((baseIndex G φ P S source - ∑ i, baseIndex G φ P S (u i) : ℤ) : ℝ) := by
  classical
  have hLocal (v : V) := S.relative_energy (localBaseStrip G φ F aL P v source)
    (fun i ↦ localBaseChord G φ F aL P v (inputs i))
    (fun i ↦ localBaseChord G φ F aL P v (outputs i))
    (fun i ↦ localBaseStrip G φ F aL P v (u i))
    (congrArg (localBaseChord G φ F aL P v) hOut)
    (fun i ↦ congrArg (localBaseChord G φ F aL P v) (hMatch i))
    (congrArg (localBaseChord G φ F aL P v) hIn)
  calc
    source.energy - (∑ i, (u i).energy) =
        (∑ v, (localBaseStrip G φ F aL P v source).energy) -
          (∑ i, ∑ v, (localBaseStrip G φ F aL P v (u i)).energy) := by
      rw [base_energy_eq_sum_local G φ P source]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ base_energy_eq_sum_local G φ P (u i)
    _ = ∑ v, ((localBaseStrip G φ F aL P v source).energy -
        ∑ i, (localBaseStrip G φ F aL P v (u i)).energy) := by
      rw [Finset.sum_comm, Finset.sum_sub_distrib]
    _ = ∑ v, Real.pi *
        ((S.index (localBaseStrip G φ F aL P v source) -
          ∑ i, S.index (localBaseStrip G φ F aL P v (u i)) : ℤ) : ℝ) :=
      Finset.sum_congr rfl fun v _ ↦ hLocal v
    _ = Real.pi *
        ((baseIndex G φ P S source - ∑ i, baseIndex G φ P S (u i) : ℤ) : ℝ) := by
      simp only [baseIndex, Int.cast_sub, Int.cast_sum, mul_sub,
        Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]

/-- Equal actual total indices at the same original full chord ends give
equal physical energy. This supplies a uniform bound for each fixed-index
base sequence before its ordered principal extraction. -/
theorem base_fixedIndex_energy_eq {δ : ℝ} (S : LocalIndexSystem D δ)
    {input output : Chord} (u v : Strip (P.data ∅) input output)
    (hIndex : baseIndex G φ P S u = baseIndex G φ P S v) : u.energy = v.energy := by
  have h := base_energy_sub_sum_eq_pi_mul_index_defect G φ P S u
    (fun _ : Fin 1 ↦ input) (fun _ : Fin 1 ↦ output) (fun _ : Fin 1 ↦ v)
    rfl (fun i : Fin 0 ↦ i.elim0) rfl
  apply sub_eq_zero.mp
  simpa [hIndex] using h

end JainFirst.Pairwise.NativeBaseStageLimiting
