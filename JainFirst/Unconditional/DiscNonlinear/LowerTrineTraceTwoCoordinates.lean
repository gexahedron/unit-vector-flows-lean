module

public import JainFirst.J0ProjectiveInterpolation
public import JainFirst.TrineAffineDisc
import all JainFirst.J0ProjectiveInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! Local trace-two coordinates based on the actual ordered triangle
`(∞,r,−r)`. The first output uses the genuine OnePoint inverted chart.
The rational formulas are defined everywhere by field division; inverse
claims below are only on the indicated neighborhoods of the base. -/

@[expose] public noncomputable section

open Complex Filter Function Matrix Set TauCeti
open scoped MatrixGroups Topology ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

abbrev C3 := ℂ × ℂ × ℂ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Entries of `I+Z`, with three free traceless complex coordinates. -/
def mat (v : C3) : M2 := !![1+v.1, v.2.1; v.2.2, 1-v.1]

def base (r : ℂ) : C3 := (0,r,-r)

def den (r : ℂ) (w : C3) : ℂ :=
  w.2.1-w.2.2+r*(2-w.1*(w.2.1+w.2.2))

def good (r : ℂ) (v : C3) : Prop :=
  1+v.1 ≠ 0 ∧ 1-v.1+v.2.2*r ≠ 0 ∧ 1-v.1-v.2.2*r ≠ 0

def act (r : ℂ) (v : C3) : C3 :=
  (v.2.2/(1+v.1), ((1+v.1)*r+v.2.1)/(1-v.1+v.2.2*r),
    (-(1+v.1)*r+v.2.1)/(1-v.1-v.2.2*r))

def read (r : ℂ) (w : C3) : C3 :=
  let A := 2*(w.2.1-w.2.2)/den r w
  (A-1, (2-A+w.1*A*r)*w.2.1-A*r, w.1*A)

private def system (r : ℂ) (v w : C3) : Prop :=
  v.2.2 = w.1*(1+v.1) ∧
  (1-v.1+v.2.2*r)*w.2.1 = (1+v.1)*r+v.2.1 ∧
  (1-v.1-v.2.2*r)*w.2.2 = -(1+v.1)*r+v.2.1

theorem trace_mat (v : C3) : (mat v).trace = 2 := by
  simp [mat,Matrix.trace_fin_two]; ring

private theorem read_system (r : ℂ) (w : C3) (hd : den r w ≠ 0) :
    system r (read r w) w := by
  let A := 2*(w.2.1-w.2.2)/den r w
  have he : A * den r w = 2 * (w.2.1-w.2.2) := div_mul_cancel₀ _ hd
  change w.1*A = w.1*(1+(A-1)) ∧
    (1-(A-1)+w.1*A*r)*w.2.1 = (1+(A-1))*r+((2-A+w.1*A*r)*w.2.1-A*r) ∧
    (1-(A-1)-w.1*A*r)*w.2.2 = -(1+(A-1))*r+((2-A+w.1*A*r)*w.2.1-A*r)
  refine ⟨by ring,by ring,?_⟩
  dsimp only [den] at he
  linear_combination he

private theorem read_eq_of_system {r : ℂ} {v w : C3} (hd : den r w ≠ 0)
    (hs : system r v w) : read r w = v := by
  obtain ⟨hc,hy,hz⟩ := hs
  rw [hc] at hy hz
  have he : (1+v.1)*den r w = 2*(w.2.1-w.2.2) := by
    dsimp only [den]
    linear_combination hz - hy
  have hA : 2*(w.2.1-w.2.2)/den r w = 1+v.1 := (div_eq_iff hd).2 he.symm
  dsimp only [read]
  rw [hA]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext
    · dsimp; linear_combination hy
    · exact hc.symm

private theorem act_eq_of_system {r : ℂ} {v w : C3} (hg : good r v)
    (hs : system r v w) : act r v = w := by
  obtain ⟨h0,h1,h2⟩ := hg
  obtain ⟨hu,hy,hz⟩ := hs
  apply Prod.ext
  · exact (div_eq_iff h0).2 hu
  · apply Prod.ext
    · exact (div_eq_iff h1).2 (hy.symm.trans (mul_comm _ _))
    · exact (div_eq_iff h2).2 (hz.symm.trans (mul_comm _ _))

private theorem act_system {r : ℂ} {v : C3} (hg : good r v) : system r v (act r v) := by
  obtain ⟨h0,h1,h2⟩ := hg
  change v.2.2 = v.2.2 / (1+v.1)*(1+v.1) ∧ _ ∧ _
  refine ⟨(div_mul_cancel₀ _ h0).symm,?_,?_⟩
  · dsimp only [act]; rw [mul_comm]; exact div_mul_cancel₀ _ h1
  · dsimp only [act]; rw [mul_comm]; exact div_mul_cancel₀ _ h2

theorem read_act {r : ℂ} {v : C3} (hg : good r v) (hd : den r (act r v) ≠ 0) :
    read r (act r v) = v := read_eq_of_system hd (act_system hg)

theorem act_read {r : ℂ} {w : C3} (hd : den r w ≠ 0) (hg : good r (read r w)) :
    act r (read r w) = w := act_eq_of_system hg (read_system r w hd)

theorem den_base (r : ℂ) : den r (base r) = 4*r := by simp [den,base]; ring

theorem act_zero (r : ℂ) : act r 0 = base r := by simp [act,base]

theorem good_zero (r : ℂ) : good r 0 := by simp [good]

theorem read_base {r : ℂ} (hr : r ≠ 0) : read r (base r) = 0 := by
  have hd : den r (act r 0) ≠ 0 := by rw [act_zero,den_base]; exact mul_ne_zero (by norm_num) hr
  simpa only [act_zero] using read_act (good_zero r) hd

theorem smoothAt_act {r : ℂ} {v : C3} (hv : good r v) : ContDiffAt ℂ ∞ (act r) v := by
  obtain ⟨h0,h1,h2⟩ := hv
  unfold act
  fun_prop (disch := assumption)

theorem smoothAt_read {r : ℂ} {w : C3} (hd : den r w ≠ 0) : ContDiffAt ℂ ∞ (read r) w := by
  unfold read den at *
  fun_prop (disch := assumption)

private theorem open_good (r : ℂ) : IsOpen {v : C3 | good r v} := by
  have h₀ : IsOpen {v : C3 | 1+v.1 ≠ 0} := isOpen_ne.preimage (show Continuous (fun v : C3 ↦ 1+v.1) by fun_prop)
  have h₁ : IsOpen {v : C3 | 1-v.1+v.2.2*r ≠ 0} := isOpen_ne.preimage (show Continuous (fun v : C3 ↦ 1-v.1+v.2.2*r) by fun_prop)
  have h₂ : IsOpen {v : C3 | 1-v.1-v.2.2*r ≠ 0} := isOpen_ne.preimage (show Continuous (fun v : C3 ↦ 1-v.1-v.2.2*r) by fun_prop)
  exact h₀.inter (h₁.inter h₂)

/-- The hypotheses on the rational denominators really hold around the given
points, not as extra hypotheses on an eventual geometric caller. -/
theorem inverse_germs (r : ℂ) (hr : r ≠ 0) :
    (∀ᶠ v : C3 in 𝓝 0, read r (act r v) = v) ∧
      (∀ᶠ w : C3 in 𝓝 (base r), act r (read r w) = w) := by
  have hg := good_zero r
  have hd : den r (base r) ≠ 0 := by rw [den_base]; exact mul_ne_zero (by norm_num) hr
  have HO : IsOpen {w : C3 | den r w ≠ 0} :=
    isOpen_ne.preimage (show Continuous (den r) by unfold den; fun_prop)
  have HN : {w : C3 | den r w ≠ 0} ∈ 𝓝 (base r) := HO.mem_nhds hd
  have GN : {v : C3 | good r v} ∈ 𝓝 (0:C3) := (open_good r).mem_nhds hg
  have HA : Tendsto (act r) (𝓝 (0:C3)) (𝓝 (base r)) := by
    simpa only [act_zero] using (smoothAt_act hg).continuousAt.tendsto
  have HR : Tendsto (read r) (𝓝 (base r)) (𝓝 (0:C3)) := by
    simpa only [read_base hr] using (smoothAt_read hd).continuousAt.tendsto
  constructor
  · filter_upwards [GN,HA HN] with v hv hden
    exact read_act hv hden
  · filter_upwards [HN,HR GN] with w hden hv
    exact act_read hden hv

/-- The project interpolation polynomial ALREADY sends the canonical ordered
trine to these three genuine OnePoint coordinates; its trace is our denominator. -/
def interpolant (r : ℂ) (w : C3) : M2 :=
  collisionInterpolationMatrix r 1 w.1 w.2.1 w.2.2 (w.2.1-w.2.2)

theorem trace_interpolant (r : ℂ) (w : C3) : (interpolant r w).trace = den r w := by
  simp [interpolant,collisionInterpolationMatrix,Matrix.trace_fin_two,den]

theorem mat_read {r : ℂ} {w : C3} (hd : den r w ≠ 0) :
    mat (read r w) = (2 / den r w) • interpolant r w := by
  obtain ⟨u,y,z⟩ := w
  change den r (u,y,z) ≠ 0 at hd
  dsimp [den] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,read,den,interpolant,collisionInterpolationMatrix,Matrix.smul_apply] <;>
    field_simp [hd] <;> ring

/-- These algebraic chart hypotheses contain the actual trine base point. -/
def goodImage (w : C3) : Prop :=
  w.2.1-w.2.2 ≠ 0 ∧ 1-w.1*w.2.1 ≠ 0 ∧ 1-w.1*w.2.2 ≠ 0

theorem goodImage_base {r : ℂ} (hr : r ≠ 0) : goodImage (base r) := by
  refine ⟨?_,by simp [base],by simp [base]⟩
  change r - -r ≠ 0
  rw [show r - -r = 2*r by ring]
  exact mul_ne_zero (by norm_num) hr

theorem det_interpolant_ne {r : ℂ} (hr : r ≠ 0) {w : C3} (hw : goodImage w) :
    (interpolant r w).det ≠ 0 := by
  obtain ⟨hD,h₁,h₂⟩ := hw
  rw [interpolant,det_collisionInterpolationMatrix]
  simpa only [one_mul] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hr) hD) h₁) h₂

/-- The first coordinate uses `invChart` even AT infinity. No excluded denominator
`u≠0` is introduced. The two affine readings are equalities in OnePoint itself. -/
theorem canonical_actions {w : C3} (hw : goodImage w) :
    let r := trineDiscScale
    let A := GeneralLinearGroup.mkOfDetNeZero (interpolant r w)
      (det_interpolant_ne trineDiscScale_ne_zero hw)
    OnePoint.invChart (A • (OnePoint.infty : OnePoint ℂ)) = w.1 ∧
      A • (r : OnePoint ℂ) = (w.2.1 : OnePoint ℂ) ∧
      A • ((-r : ℂ) : OnePoint ℂ) = (w.2.2 : OnePoint ℂ) := by
  dsimp only
  let r := trineDiscScale
  let N := collisionInterpolationMatrix r 1 w.1 w.2.1 w.2.2 (w.2.1-w.2.2)
  have hdet : N.det ≠ 0 := det_interpolant_ne trineDiscScale_ne_zero hw
  let A := GeneralLinearGroup.mkOfDetNeZero N hdet
  change OnePoint.invChart (A • (OnePoint.infty : OnePoint ℂ)) = w.1 ∧
    A • (r : OnePoint ℂ) = (w.2.1 : OnePoint ℂ) ∧
    A • ((-r : ℂ) : OnePoint ℂ) = (w.2.2 : OnePoint ℂ)
  have hxy : (![1,w.1] : Fin 2 → ℂ) ≠ 0 := by
    intro e
    have := congrFun e 0
    exact one_ne_zero (by simpa only [Matrix.cons_val_zero,Pi.zero_apply] using this)
  have hinf : A • (OnePoint.infty : OnePoint ℂ) =
      (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![1,w.1] hxy) :=
    collisionInterpolationMatrix_smul_infty r 1 w.1 w.2.1 w.2.2
      (w.2.1-w.2.2) hw.1 hxy hdet
  have hp : A • ((r*1 : ℂ) : OnePoint ℂ) = (w.2.1 : OnePoint ℂ) :=
    collisionInterpolationMatrix_smul_pos r 1 w.1 w.2.1 w.2.2 (w.2.1-w.2.2) 1
      trineDiscScale_ne_zero (mul_one _) hw.2.2 hdet
  have hm : A • ((-(r*1) : ℂ) : OnePoint ℂ) = (w.2.2 : OnePoint ℂ) :=
    collisionInterpolationMatrix_smul_neg r 1 w.1 w.2.1 w.2.2 (w.2.1-w.2.2) 1
      trineDiscScale_ne_zero (mul_one _) hw.2.1 hdet
  refine ⟨?_,by simpa only [mul_one] using hp,by simpa only [mul_one] using hm⟩
  rw [hinf,OnePoint.invChart_equivProjectivization_symm_mk]
  simp

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.inverse_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.inverse_germs

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.canonical_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.canonical_actions
