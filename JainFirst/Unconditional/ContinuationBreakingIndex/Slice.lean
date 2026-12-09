module

public import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Full index of an operator with an invertible one-phase restriction

The continuation breaking slice removes one physical phase.  Bijectivity of
the actual operator on that same kernel identifies the kernel of the full
operator with the real phase line.  In particular the full operator is
Fredholm of index one; neither Fredholmness nor a kernel-dimension premise is
needed.

The equivalence is the restriction of the original phase covector itself.
The right-inverse consumer retains the supplied inverse and its literal
range, and the isomorphism consumer retains the supplied slice isomorphism.
-/

@[expose] public noncomputable section

open Function Module

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restriction of the original phase to the actual full kernel is
bijective whenever the operator restricted to the phase kernel is. -/
theorem phaseOnKernel_bijective (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (hPhase : Surjective phase)
    (hSlice : Bijective (D.comp phase.ker.subtypeL)) :
    Bijective (phase.toLinearMap.domRestrict D.ker) := by
  constructor
  · intro u v huv
    have hPhaseSub : phase ((u : X) - (v : X)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr huv
    let w : phase.ker := ⟨(u : X) - (v : X), hPhaseSub⟩
    have hu0 : D (u : X) = 0 := u.property
    have hv0 : D (v : X) = 0 := v.property
    have hDw : (D.comp phase.ker.subtypeL) w =
        (D.comp phase.ker.subtypeL) 0 := by
      change D ((u : X) - (v : X)) = D 0
      rw [map_sub, hu0, hv0, map_zero, sub_zero]
    have hw := congrArg (fun z : phase.ker ↦ (z : X)) (hSlice.injective hDw)
    apply Subtype.ext
    exact sub_eq_zero.mp hw
  · intro r
    obtain ⟨x, hx⟩ := hPhase r
    obtain ⟨k, hk⟩ := hSlice.surjective (D x)
    refine ⟨⟨x - (k : X), ?_⟩, ?_⟩
    · change D (x - (k : X)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hk.symm
    · change phase (x - (k : X)) = r
      have hk0 : phase (k : X) = 0 := k.property
      rw [map_sub, hx, hk0, sub_zero]

/-- The original covector identifies the full equation kernel with its
one-dimensional physical phase, without choosing a new slice. -/
def kernelPhaseEquiv (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (hPhase : Surjective phase)
    (hSlice : Bijective (D.comp phase.ker.subtypeL)) : D.ker ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (phase.toLinearMap.domRestrict D.ker)
    (phaseOnKernel_bijective D phase hPhase hSlice)

theorem kernelPhaseEquiv_apply (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (hPhase : Surjective phase)
    (hSlice : Bijective (D.comp phase.ker.subtypeL)) (v : D.ker) :
    kernelPhaseEquiv D phase hPhase hSlice v = phase (v : X) := rfl

/-- Invertibility on the one-phase slice gives surjectivity of the full
operator and the exact dimension of its actual kernel. -/
theorem surjective_finrank_ker_one_of_slice (D : X →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (hSlice : Bijective (D.comp phase.ker.subtypeL)) :
    Surjective D ∧ FiniteDimensional ℝ D.ker ∧ finrank ℝ D.ker = 1 := by
  let e := kernelPhaseEquiv D phase hPhase hSlice
  refine ⟨?_, e.symm.finiteDimensional, ?_⟩
  · intro y
    obtain ⟨v, hv⟩ := hSlice.surjective y
    exact ⟨v, hv⟩
  · simpa only [finrank_self] using e.finrank_eq

/-- The full derivative has index one, derived from the exact invertible
restriction to the kernel of the nonzero phase. -/
theorem fredholm_index_one_of_slice [CompleteSpace X] [CompleteSpace Y]
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (hSlice : Bijective (D.comp phase.ker.subtypeL)) :
    D.IsFredholm ∧ D.index = 1 := by
  obtain ⟨hOnto, hKer, hDim⟩ := surjective_finrank_ker_one_of_slice D phase hPhase hSlice
  have hCoker : FiniteDimensional ℝ (Y ⧸ D.range) := by
    rw [LinearMap.range_eq_top.mpr hOnto]
    infer_instance
  refine ⟨ContinuousLinearMap.IsFredholm.of_finite_ker_coker D hKer hCoker, ?_⟩
  rw [D.index_of_surjective hOnto, hDim, Nat.cast_one]

/-- A supplied slice isomorphism is applied to the literal same
restriction; the full Fredholm conclusion is not an added hypothesis. -/
theorem fredholm_index_one_of_sliceIso [CompleteSpace X] [CompleteSpace Y]
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (S : phase.ker ≃L[ℝ] Y) (hS : ∀ v : phase.ker, D v.val = S v) :
    D.IsFredholm ∧ D.index = 1 := by
  apply fredholm_index_one_of_slice D phase hPhase
  have hEq : D.comp phase.ker.subtypeL = S.toContinuousLinearMap := by
    ext v
    exact hS v
  rw [hEq]
  exact S.bijective

/-- An actual right inverse whose range is exactly the one-phase slice
already makes the restricted derivative bijective. -/
theorem slice_bijective_of_rightInverse_range (D : X →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (Q : Y →L[ℝ] X)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker) :
    Bijective (D.comp phase.ker.subtypeL) := by
  have hRight (y : Y) : D (Q y) = y := DFunLike.congr_fun hDQ y
  constructor
  · intro u v huv
    obtain ⟨a, ha⟩ := hRange.symm.le u.property
    obtain ⟨b, hb⟩ := hRange.symm.le v.property
    have hab : a = b := by
      calc
        a = D (Q a) := (hRight a).symm
        _ = D u.val := congrArg D ha
        _ = D v.val := huv
        _ = D (Q b) := congrArg D hb.symm
        _ = b := hRight b
    apply Subtype.ext
    rw [← ha, ← hb, hab]
  · intro y
    refine ⟨⟨Q y, hRange.le ⟨y, rfl⟩⟩, hRight y⟩

/-- The range form used by a retained correction family gives the same
full index, without replacing its inverse, phase or completion. -/
theorem fredholm_index_one_of_rightInverse_range [CompleteSpace X] [CompleteSpace Y]
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (Q : Y →L[ℝ] X) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker) :
    D.IsFredholm ∧ D.index = 1 :=
  fredholm_index_one_of_slice D phase hPhase
    (slice_bijective_of_rightInverse_range D phase Q hDQ hRange)

end JainFirst.Unconditional.ContinuationBreakingIndex
