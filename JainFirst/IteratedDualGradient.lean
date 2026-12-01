module

public import JainFirst.IteratedDualSocle

/-!
# A function cannot divide all its squarefree partials

We reuse the repository's actual iterated dual-number algebra.  The recursive
coefficient functions below agree with partial differentiation on the
square-zero polynomial quotient in characteristic two.  The elementary
vanishing theorem itself works over every commutative coefficient ring.
-/

@[expose] public section

namespace IteratedDualNumbers

universe u

variable (K : Type u) [CommRing K]

/-- Residue ring map on the same tower used for the quantum socle. -/
def constantHom : (n : ℕ) → Tower K n →+* K
  | 0 => RingHom.id K
  | n + 1 => (constantHom n).comp
      { toFun := TrivSqZeroExt.fst, map_zero' := rfl, map_one' := rfl,
        map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }

/-- Evaluation at zero in every dual-number direction. -/
def constant (n : ℕ) (p : Tower K n) : K := constantHom K n p

theorem unit_of_constant {k : Type u} [Field k] (n : ℕ) (p : Tower k n)
    (hp : constantHom k n p ≠ 0) : IsUnit p := by
  induction n with
  | zero => exact isUnit_iff_ne_zero.mpr hp
  | succ n ih => exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (ih p.fst hp)

/-- The squarefree coefficient partials. The newest direction is indexed by
zero; an older partial is applied to both coefficients of the newest dual
extension. No quotient presentation or differentiation machinery is used. -/
def coefficientPartial : (n : ℕ) → Fin n → Tower K n → Tower K n
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, p => Fin.cases (TrivSqZeroExt.inl p.snd)
      (fun j => ⟨coefficientPartial n j p.fst, coefficientPartial n j p.snd⟩) i

/-- An augmentation-zero element whose squarefree partials are all multiples
of itself is zero. At a successor step write `p = a + ε b`. Reducing the
older relations modulo `ε` kills `a` by induction, then the scalar part of
the newest relation kills `b`. -/
theorem eq_zero_of_partials_mul (n : ℕ) (p : Tower K n)
    (hp : constant K n p = 0)
    (hpartial : ∀ i : Fin n, ∃ q : Tower K n, coefficientPartial K n i p = p * q) :
    p = 0 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      change DualNumber (Tower K n) at p
      have hfst : p.fst = 0 := by
        apply ih p.fst hp
        intro j
        obtain ⟨q, hq⟩ := hpartial j.succ
        refine ⟨q.fst, ?_⟩
        exact congrArg TrivSqZeroExt.fst hq
      have hsnd : p.snd = 0 := by
        obtain ⟨q, hq⟩ := hpartial 0
        have h : p.snd = p.fst * q.fst := congrArg TrivSqZeroExt.fst hq
        simpa [hfst] using h
      exact TrivSqZeroExt.ext hfst hsnd

end IteratedDualNumbers
