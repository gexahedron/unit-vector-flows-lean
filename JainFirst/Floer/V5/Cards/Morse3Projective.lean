module

public import TauCeti.Geometry.Manifold.Morse.Projectivization
public import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum

/-!
# The explicit quadratic Morse function on real projective space

For increasing weights the minimum is the first coordinate line, and it is the only
critical point of index zero. The specialization to four coordinates is the RP³
factor required by MOR3. These statements use the actual projective smooth structure.
They do not assert Morse--Smale transversality or a smooth comparison with `TrineLevel`.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.Floer.V5.Morse3

variable {n : ℕ} {w : Fin (n + 1) → ℝ}

/-- The coordinate line at `k` in real projective `n`-space. -/
def coordinateLine (k : Fin (n + 1)) : ℙ ℝ (Fin (n + 1) → ℝ) :=
  mk ℝ (Pi.single k 1) (by simp)

/-- Increasing weights give exactly the first coordinate line at critical index zero. -/
theorem projectiveMoment_unique_index_zero (hw : StrictMono w)
    (p : ℙ ℝ (Fin (n + 1) → ℝ))
    (hp : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) p = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin n → ℝ) (projectiveMomentFunction ℝ w) p = 0) :
    p = coordinateLine 0 := by
  apply subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw.injective 0
    ⟨hp, hi⟩
  refine ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1
    (mk_single_mem_criticalPoints_projectiveMomentFunction w 0), ?_⟩
  simp only [coordinateLine, manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw,
    Fin.val_zero, mul_zero]

/-- The first coordinate line is the strict global minimum of the explicit function. -/
theorem projectiveMoment_strict_minimum (hw : StrictMono w)
    (p : ℙ ℝ (Fin (n + 1) → ℝ)) (hp : p ≠ coordinateLine 0) :
    projectiveMomentFunction ℝ w (coordinateLine 0) < projectiveMomentFunction ℝ w p := by
  have hlo : ∀ q, w 0 ≤ projectiveMomentFunction ℝ w q :=
    fun q ↦ (projectiveMomentFunction_mem_Icc hw.monotone q).1
  rw [coordinateLine, projectiveMomentFunction_mk_single]
  refine lt_of_le_of_ne (hlo p) fun h ↦ hp ?_
  have hmin : IsLocalMin (projectiveMomentFunction ℝ w) p := by
    apply IsMinOn.isLocalMin (s := univ) _ (by simp)
    intro q _
    rw [← h]
    exact hlo q
  have hc := hmin.mem_criticalPoints (I := 𝓘(ℝ, Fin n → ℝ))
  rw [criticalPoints_projectiveMomentFunction hw.injective] at hc
  obtain ⟨k, rfl⟩ := hc
  rw [projectiveMomentFunction_mk_single] at h
  rw [hw.injective h.symm]
  rfl

/-- The function `Σ i, i * xᵢ²` on unit representatives of RP³. -/
def rp3Function : ℙ ℝ (Fin 4 → ℝ) → ℝ :=
  projectiveMomentFunction ℝ fun i ↦ ((i : ℕ) : ℝ)

/-- The four coordinate critical points of the RP³ model. -/
theorem rp3_criticalPoints :
    criticalPoints 𝓘(ℝ, Fin 3 → ℝ) rp3Function = range (coordinateLine (n := 3)) :=
  criticalPoints_projectiveMomentFunction
    (Nat.strictMono_cast.comp Fin.val_strictMono).injective

/-- Nondegeneracy of all four critical points of the RP³ function. -/
theorem rp3_isMorse : IsMorse 𝓘(ℝ, Fin 3 → ℝ) rp3Function :=
  isMorse_projectiveMomentFunction
    (Nat.strictMono_cast.comp Fin.val_strictMono).injective

/-- The indices of the four coordinate points are respectively `0, 1, 2, 3`. -/
theorem rp3_index (k : Fin 4) :
    manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function (coordinateLine k) = k := by
  simpa only [rp3Function, coordinateLine, Module.finrank_self, one_mul] using
    manifoldMorseIndex_projectiveMomentFunction_natCast (𝕜 := ℝ) k

/-- The RP³ model has a single index-zero critical point. -/
theorem rp3_unique_index_zero (p : ℙ ℝ (Fin 4 → ℝ))
    (hp : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function p = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function p = 0) :
    p = coordinateLine 0 :=
  projectiveMoment_unique_index_zero (Nat.strictMono_cast.comp Fin.val_strictMono) p hp hi

/-- Its single index-zero critical point is also its strict global minimum. -/
theorem rp3_strict_minimum (p : ℙ ℝ (Fin 4 → ℝ)) (hp : p ≠ coordinateLine 0) :
    rp3Function (coordinateLine 0) < rp3Function p :=
  projectiveMoment_strict_minimum (Nat.strictMono_cast.comp Fin.val_strictMono) p hp

/-- The RP³ function is the stated quotient of quadratic forms in homogeneous coordinates. -/
theorem rp3Function_mk (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    rp3Function (mk ℝ x hx) = (∑ i : Fin 4, ((i : ℕ) : ℝ) * x i ^ 2) /
      ∑ i, x i ^ 2 := by
  simpa only [rp3Function, Real.norm_eq_abs, sq_abs] using
    projectiveMomentFunction_mk (𝕜 := ℝ) (fun i ↦ ((i : ℕ) : ℝ)) x hx

/-- On unit representatives the quotient is the quadratic expression in the task. -/
theorem rp3Function_mk_of_sum_sq_eq_one (x : Fin 4 → ℝ) (hx : x ≠ 0)
    (hunit : ∑ i, x i ^ 2 = 1) :
    rp3Function (mk ℝ x hx) = ∑ i : Fin 4, ((i : ℕ) : ℝ) * x i ^ 2 := by
  rw [rp3Function_mk, hunit, div_one]

/-- The unique-index-zero premise is discharged for RP³. Adaptedness and the
Morse--Smale condition are explicit remaining hypotheses of this slice count. -/
theorem rp3_two_trajectories_of_morseSmale
    {A : (p : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p}
    (hA : IsAdaptedPseudoGradient rp3Function A) (hs : hA.IsMorseSmale)
    {q : ℙ ℝ (Fin 4 → ℝ)} (hq : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function q = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function q = 1) :
    (hA.morseTrajectorySlice q (coordinateLine 0)).ncard = 2 :=
  hs.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero rp3_isMorse hq hi
    rp3_unique_index_zero

end JainFirst.Floer.V5.Morse3
