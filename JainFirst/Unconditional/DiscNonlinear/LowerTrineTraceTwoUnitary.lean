module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrineTraceTwoCoordinates
public import TauCeti.RepresentationTheory.SU2.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The real locus of the trace-normalized Möbius comparison. The complex
coordinate maps never choose a complex square root. A positive real square
root appears only to certify SU(2) membership of a real-locus representative. -/

@[expose] public noncomputable section

open Complex Matrix TauCeti
open scoped MatrixGroups ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

/-- Linear coordinates in which the skew-Hermitian traceless matrices are
precisely the triples of real numbers. -/
def axes (v : C3) : C3 :=
  (-I*v.1, (v.2.1-v.2.2)/2, (-I/2)*(v.2.1+v.2.2))

def ofAxes (v : C3) : C3 := (I*v.1,v.2.1+I*v.2.2,-v.2.1+I*v.2.2)

theorem axes_ofAxes (v : C3) : axes (ofAxes v) = v := by
  obtain ⟨x,y,z⟩ := v
  apply Prod.ext
  · dsimp [axes,ofAxes]; ring_nf; simp [Complex.I_sq]
  · apply Prod.ext
    · dsimp [axes,ofAxes]; ring
    · dsimp [axes,ofAxes]; ring_nf; simp [Complex.I_sq]

theorem ofAxes_axes (v : C3) : ofAxes (axes v) = v := by
  obtain ⟨a,b,c⟩ := v
  apply Prod.ext
  · dsimp [axes,ofAxes]; ring_nf; simp [Complex.I_sq]
  · apply Prod.ext <;> dsimp [axes,ofAxes] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem smooth_axes : ContDiff ℂ ∞ axes := by unfold axes; fun_prop

theorem smooth_ofAxes : ContDiff ℂ ∞ ofAxes := by unfold ofAxes; fun_prop

def realAxes (q : C3) : Prop := ∃ x y z : ℝ, q = ((x:ℂ),(y:ℂ),(z:ℂ))

def isRealSlice (v : C3) : Prop := realAxes (axes v)

private theorem isRealSlice_iff (v : C3) : isRealSlice v ↔
    ∃ x y z : ℝ, v = ofAxes ((x:ℂ),(y:ℂ),(z:ℂ)) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨x,y,z,(ofAxes_axes v).symm.trans (congrArg ofAxes h)⟩
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨x,y,z,axes_ofAxes _⟩

private theorem raw_real_sum (x y z : ℝ) :
    let M := mat (ofAxes ((x:ℂ),(y:ℂ),(z:ℂ)))
    M + star M = (2:ℂ) • (1:M2) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,ofAxes,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] <;> ring


private theorem raw_real_det (x y z : ℝ) :
    (mat (ofAxes ((x:ℂ),(y:ℂ),(z:ℂ)))).det = ((1+x^2+y^2+z^2:ℝ):ℂ) := by
  simp [mat,ofAxes,Matrix.det_fin_two]; ring_nf; simp [Complex.I_sq]; ring

/-- Equality M+M*=2I is exactly anti-Hermiticity of M−I. -/
theorem isRealSlice_iff_hermitianPart (v : C3) :
    isRealSlice v ↔ mat v + star (mat v) = (2:ℂ) • (1:M2) := by
  constructor
  · intro h
    obtain ⟨x,y,z,rfl⟩ := (isRealSlice_iff _).1 h
    exact raw_real_sum _ _ _
  · intro h
    have h₀ := congrArg (fun N : M2 ↦ N 0 0) h
    have h₁ := congrArg (fun N : M2 ↦ N 1 0) h
    have hd : 1+v.1+(1+star v.1) = (2:ℂ) := by
      simpa [mat,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply] using h₀
    have hc : v.2.2 + star v.2.1 = 0 := by
      simpa [mat,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply] using h₁
    have ha : v.1.re = 0 := by
      have hh := congrArg Complex.re hd
      simp [Complex.add_re] at hh
      linarith
    have hc' : v.2.2 = -star v.2.1 := by linear_combination hc
    apply (isRealSlice_iff _).2
    refine ⟨v.1.im,v.2.1.re,v.2.1.im,?_⟩
    apply Prod.ext
    · apply Complex.ext <;> simp [ofAxes,Complex.mul_re,Complex.mul_im,ha]
    · apply Prod.ext
      · apply Complex.ext <;> simp [ofAxes,Complex.mul_re,Complex.mul_im]
      · change v.2.2 = -(v.2.1.re:ℂ) + I*(v.2.1.im:ℂ)
        rw [hc']
        apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- A nonzero scalar multiple in GL gives the precise trace-normalized
representative, without fixing any phase or lift of a nearby family. -/
theorem normalize_trace_of_proportional {v : C3} {U : M2} {l : ℂ}
    (h : mat v = l • U) : U.trace ≠ 0 ∧ mat v = (2/U.trace) • U := by
  have ht : l * U.trace = 2 := by
    simpa [Matrix.trace_smul] using (congrArg Matrix.trace h).symm.trans (trace_mat v)
  have hn : U.trace ≠ 0 := by intro hh; rw [hh,mul_zero] at ht; norm_num at ht
  have hdiv : 2/U.trace = l := (div_eq_iff hn).2 ht.symm
  exact ⟨hn,by simpa only [hdiv] using h⟩

private theorem normalized_SU2_real {v : C3} (U : SU2)
    (ht : (U : M2).trace ≠ 0) (h : mat v = (2/(U:M2).trace) • (U:M2)) :
    isRealSlice v := by
  let τ := (U:M2).trace
  have hs : star τ = τ := SU2.isSelfAdjoint_trace U
  have hl : star ((2:ℂ)/τ) = 2/τ := by simp [hs]
  apply (isRealSlice_iff_hermitianPart v).2
  calc
    mat v + star (mat v) = (2/τ) • ((U:M2)+star (U:M2)) := by
      rw [h,smul_add,star_smul]
      change (2/τ) • (U:M2) + star ((2:ℂ)/τ) • star (U:M2) = _
      rw [hl]
    _ = (2:ℂ) • (1:M2) := by
      rw [SU2.coe_add_star,smul_smul]; congr 1; exact div_mul_cancel₀ _ ht

private theorem exists_SU2_of_real {v : C3} (hv : isRealSlice v) :
    ∃ (U : SU2) (l : ℂ), l ≠ 0 ∧ mat v = l • (U:M2) := by
  obtain ⟨x,y,z,rfl⟩ := (isRealSlice_iff _).1 hv
  let v : C3 := ofAxes ((x:ℂ),(y:ℂ),(z:ℂ))
  let M := mat v
  let n : ℝ := 1+x^2+y^2+z^2
  have hn : 0 < n := by dsimp only [n]; positivity
  let t : ℂ := (Real.sqrt n : ℂ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hn).ne'
  have ht₂ : t^2 = (n:ℂ) := by
    change ((Real.sqrt n:ℝ):ℂ)^2 = (n:ℂ)
    exact_mod_cast Real.sq_sqrt hn.le
  let l := t⁻¹
  have hl : l * t = 1 := inv_mul_cancel₀ ht
  have hstar : star l = l := by simp [l,t]
  have hscalar : l*(l*(n:ℂ)) = 1 := by rw [← ht₂]; dsimp only [l]; field_simp [ht]
  have hdet : M.det = (n:ℂ) := raw_real_det _ _ _
  have htrace : M.trace = 2 := trace_mat _
  have hadj : star M = M.adjugate := by
    have adjForm (N : M2) : N.adjugate = N.trace • (1:M2) - N := by
      rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [adjForm,htrace,
      ← show M + star M = (2:ℂ) • (1:M2) from raw_real_sum x y z]
    abel
  have hunit : M*star M = (n:ℂ) • (1:M2) := by rw [hadj,Matrix.mul_adjugate,hdet]
  have hmem : (l • M : M2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩
    · calc
        (l • M) * star (l • M) = l • (l • (M*star M)) := by
          rw [star_smul,hstar,smul_mul_assoc,mul_smul_comm]
        _ = l • (l • ((n:ℂ) • (1:M2))) := by rw [hunit]
        _ = (l * (l * (n:ℂ))) • (1:M2) := by simp only [smul_smul]
        _ = 1 := by rw [hscalar,one_smul]
    · rw [Matrix.det_smul,hdet]
      simpa only [Fintype.card_fin,pow_two,mul_assoc] using hscalar
  let U : SU2 := ⟨l • M,hmem⟩
  refine ⟨U,t,ht,?_⟩
  change M = t • (l • M)
  rw [smul_smul,mul_comm t l,hl,one_smul]

/-- In a trace-two chart the REAL coordinate locus is precisely the locus
of matrices with a genuine projectively special-unitary representative.
No hypothetical comparison disc or arbitrary flattening is an input. -/
theorem isRealSlice_iff_projectively_SU2 (v : C3) :
    isRealSlice v ↔ ∃ (U : SU2) (l : ℂ), l ≠ 0 ∧ mat v = l • (U:M2) := by
  refine ⟨exists_SU2_of_real,?_⟩
  rintro ⟨U,l,_,h⟩
  obtain ⟨ht,hn⟩ := normalize_trace_of_proportional h
  exact normalized_SU2_real U ht hn

/-- The projective real condition on the LITERAL interpolant for the canonical
trine, rather than a matrix lifted from a hypothetical disc comparison. -/
theorem isRealSlice_read_iff_projectively_SU2 {w : C3} (hd : den trineDiscScale w ≠ 0) :
    isRealSlice (read trineDiscScale w) ↔ ∃ (U : SU2) (l : ℂ),
      l ≠ 0 ∧ interpolant trineDiscScale w = l • (U:M2) := by
  let k := (2:ℂ)/den trineDiscScale w
  have hk : k ≠ 0 := div_ne_zero (by norm_num) hd
  rw [isRealSlice_iff_projectively_SU2,mat_read hd]
  constructor
  · rintro ⟨U,l,hl,h⟩
    refine ⟨U,k⁻¹*l,mul_ne_zero (inv_ne_zero hk) hl,?_⟩
    change k • interpolant trineDiscScale w = l • (U:M2) at h
    have hh := congrArg (fun M : M2 ↦ k⁻¹ • M) h
    simpa only [smul_smul,inv_mul_cancel₀ hk,one_smul] using hh
  · rintro ⟨U,l,hl,h⟩
    refine ⟨U,k*l,mul_ne_zero hk hl,?_⟩
    change k • interpolant trineDiscScale w = (k*l) • (U:M2)
    rw [h,smul_smul]

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.isRealSlice_iff_projectively_SU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.isRealSlice_iff_projectively_SU2

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.isRealSlice_read_iff_projectively_SU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.isRealSlice_read_iff_projectively_SU2
