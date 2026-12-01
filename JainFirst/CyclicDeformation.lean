module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.FinCases

/-!
# A cyclic-vector detector for a first-order differential deformation

An endomorphism commuting with Q and killing a cyclic vector vanishes.
The basis criterion uses only the unit leading coefficients of Q.
-/

@[expose] public section

namespace CyclicDeformation

/-- The first-order coefficient of a square-zero dual-number element says
that its scalar and infinitesimal parts commute in characteristic two.
This applies in particular to a ring of linear endomorphisms. -/
theorem commute_of_dual_square_zero {A : Type*} [Ring A] [CharP A 2]
    (z : DualNumber A) (hz : z * z = 0) : z.fst * z.snd = z.snd * z.fst := by
  apply CharTwo.add_eq_zero.mp
  simpa using congrArg TrivSqZeroExt.snd hz

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A commuting endomorphism killing one vector kills its entire Q-orbit. -/
theorem kill_iterates (D Q : V →ₗ[K] V) (v : V)
    (hcomm : ∀ w, D (Q w) = Q (D w)) (hv : D v = 0) :
    ∀ n : ℕ, D ((Q : V → V)^[n] v) = 0 := by
  intro n
  induction n with
  | zero => simpa using hv
  | succ n ih =>
      rw [Function.iterate_succ_apply', hcomm, ih, map_zero]

/-- A commuting endomorphism killing a cyclic vector is the zero map. -/
theorem eq_zero_of_cyclic (D Q : V →ₗ[K] V) (v : V)
    (hcomm : ∀ w, D (Q w) = Q (D w)) (hv : D v = 0)
    (hcyclic : Submodule.span K (Set.range fun n : ℕ => (Q : V → V)^[n] v) = ⊤) :
    D = 0 := by
  have hspan : Submodule.span K
      (Set.range fun n : ℕ => (Q : V → V)^[n] v) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    exact kill_iterates D Q v hcomm hv n
  have hker : LinearMap.ker D = ⊤ := by
    apply le_antisymm le_top
    simpa [hcyclic] using hspan
  exact LinearMap.ker_eq_top.mp hker

/-- A commuting map kills the whole basis if the raising coefficients are units. -/
theorem eq_zero_of_unit_raising_basis {n : ℕ} (b : Module.Basis (Fin (n + 1)) K V)
    (D Q : V →ₗ[K] V) (c : Fin n → Kˣ) (hcomm : ∀ w, D (Q w) = Q (D w))
    (hzero : D (b 0) = 0)
    (hraise : ∀ i : Fin n, Q (b i.castSucc) - (c i : K) • b i.succ ∈
      Submodule.span K (b '' {j : Fin (n + 1) | j.val ≤ i.val})) :
    D = 0 := by
  have hkill : ∀ k (hk : k < n + 1), D (b ⟨k, hk⟩) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => simpa using hzero
      | succ k =>
        let i : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hlower : Submodule.span K
            (b '' {j : Fin (n + 1) | j.val ≤ i.val}) ≤ LinearMap.ker D := by
          apply Submodule.span_le.mpr
          rintro w ⟨j, hj, rfl⟩
          exact ih j.val (Nat.lt_succ_of_le hj) j.isLt
        have hm := hlower (hraise i)
        change D (Q (b i.castSucc) - (c i : K) • b i.succ) = 0 at hm
        have hprev : D (b i.castSucc) = 0 := by
          simpa [i] using ih k (Nat.lt_succ_self k) i.castSucc.isLt
        rw [map_sub, hcomm, hprev, map_zero, map_smul, zero_sub] at hm
        exact (c i).isUnit.smul_left_cancel.mp ((neg_eq_zero.mp hm).trans (smul_zero (c i : K)).symm)
  apply b.ext
  intro i
  exact hkill i.val i.isLt

/-- A commuting map is zero when it kills the first element of a basis and
`Q` raises each basis vector to the next modulo earlier basis vectors.
This arbitrary-rank version requires no matrix coordinates or field assumption. -/
theorem eq_zero_of_raising_basis {n : ℕ} (b : Module.Basis (Fin (n + 1)) K V)
    (D Q : V →ₗ[K] V) (hcomm : ∀ w, D (Q w) = Q (D w))
    (hzero : D (b 0) = 0)
    (hraise : ∀ i : Fin n, Q (b i.castSucc) - b i.succ ∈
      Submodule.span K (b '' {j : Fin (n + 1) | j.val ≤ i.val})) :
    D = 0 := by
  exact eq_zero_of_unit_raising_basis b D Q (fun _ => 1) hcomm hzero (by simpa using hraise)

/-- The four-chord triangular-raising bridge.  The lower term in Q(x₂) is
allowed to contain x₀ as well, although the Floer parity excludes that term.
Only D(x₀), commutation, and the three leading raising coefficients are used. -/
theorem eq_zero_of_four_chord_raise (b : Module.Basis (Fin 4) K V)
    (D Q : V →ₗ[K] V) (a c e : K)
    (hcomm : ∀ w, D (Q w) = Q (D w)) (hzero : D (b 0) = 0)
    (hQ0 : Q (b 0) = b 1)
    (hQ1 : Q (b 1) = b 2 + a • b 0)
    (hQ2 : Q (b 2) = b 3 + c • b 0 + e • b 1) :
    D = 0 := by
  have h1 : D (b 1) = 0 := by
    rw [← hQ0, hcomm, hzero, map_zero]
  have h2 : D (b 2) = 0 := by
    have h := hcomm (b 1)
    simpa [hQ1, hzero, h1] using h
  have h3 : D (b 3) = 0 := by
    have h := hcomm (b 2)
    simpa [hQ2, hzero, h1, h2] using h
  apply b.ext
  intro i
  fin_cases i
  · simpa using hzero
  · simpa using h1
  · simpa using h2
  · simpa using h3
