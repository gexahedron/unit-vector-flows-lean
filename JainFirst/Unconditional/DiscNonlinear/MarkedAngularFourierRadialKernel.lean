module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact radial Hölder exponents for the nonconstant reflected Fourier modes.
This is the positive radial difference s=|t-x|, not the signed native strip
coordinate. The factor exp(s/2) comes from removing the physical lower
density ε⁻¹ exp(-2|t|)/9 before taking the fourth root. -/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- After compensating the quarter power of the physical density, the
square root of the squared one-sided geometric sum is this scalar kernel
for positive s. Its totalized value at zero is irrelevant. -/
def markedAngularWeightedRadialKernel (s : ℝ) : ℝ :=
  Real.exp (s / 2) / Real.sqrt (Real.exp (2*s) - 1)

local notation "K" => markedAngularWeightedRadialKernel
local notation "pH" => ENNReal.ofReal (4 / 3 : ℝ)
local notation "M" => (fun s : ℝ => K s ^ (4 / 3 : ℝ))
local notation "Ctail" => (1 - Real.exp (-2)) ^ ((-2) / 3 : ℝ)

/-- Literal coefficient from the previously proved half-packet after
putting r=exp(-s); hence no comparison with a substitute kernel. -/
theorem markedAngularWeightedRadialKernel_eq_packet {s : ℝ} (hs : 0 < s) :
    Real.exp (s/2) * Real.sqrt ((Real.exp (-s))^2 * (1-(Real.exp (-s))^2)⁻¹) = K s := by
  let b := Real.exp (2*s)
  have hb : 0 < b := Real.exp_pos _
  have hb1 : 0 < b-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hz : (Real.exp (-s))^2 = b⁻¹ := by
    rw [pow_two,←Real.exp_add]
    change Real.exp (-s + -s) = (Real.exp (2*s))⁻¹
    rw [←Real.exp_neg]
    congr 1
    ring
  have hn : 1-b⁻¹ = (b-1)/b := by field_simp [hb.ne']
  have hp : (Real.exp (-s))^2 * (1-(Real.exp (-s))^2)⁻¹ = (b-1)⁻¹ := by
    rw [hz,hn]
    field_simp [hb.ne',hb1.ne']
  simp only [hp,Real.sqrt_inv,markedAngularWeightedRadialKernel,div_eq_mul_inv,b]

private theorem markedAngularKernel_nonneg (s : ℝ) : 0 ≤ K s :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

private theorem markedAngularKernel_power {s : ℝ} (hs : 0 < s) :
    M s = (Real.exp s - Real.exp (-s)) ^ ((-2) / 3 : ℝ) := by
  have hD : 0 < Real.exp (2*s) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hd : 0 < Real.exp s - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h2 : (Real.exp (s/2))^2 = Real.exp s := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  have hE : Real.exp s * (Real.exp s - Real.exp (-s)) = Real.exp (2*s) - 1 := by
    rw [mul_sub,← Real.exp_add,← Real.exp_add,add_neg_cancel,Real.exp_zero,two_mul]
  have hK : (K s)^2 = (Real.exp s - Real.exp (-s))⁻¹ := by
    rw [markedAngularWeightedRadialKernel,div_pow,Real.sq_sqrt hD.le,h2,←hE]
    field_simp [hd.ne', (Real.exp_pos s).ne']
  calc
    _ = ((K s)^2)^(2/3:ℝ) := by
      rw [← Real.rpow_natCast_mul (markedAngularKernel_nonneg s) 2 (2/3:ℝ)]
      norm_num
    _ = _ := by
      rw [hK,← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring

private theorem markedAngularKernel_near {s : ℝ} (hs : 0 < s) :
    M s ≤ s ^ ((-2)/3:ℝ) := by
  rw [markedAngularKernel_power hs]
  apply Real.rpow_le_rpow_of_nonpos hs _ (by norm_num)
  linarith [Real.add_one_le_exp s, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)]

private theorem markedAngularKernel_tail {s : ℝ} (hs : 1 ≤ s) :
    M s ≤ Ctail * Real.exp (((-2)/3:ℝ)*s) := by
  have hc : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hm : Real.exp ((-2)*s) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp s - Real.exp (-s) = Real.exp s * (1-Real.exp ((-2)*s)) := by
    rw [mul_sub,mul_one,←Real.exp_add]
    congr 2
    ring
  rw [markedAngularKernel_power (by linarith),he]
  calc
    _ ≤ (Real.exp s * (1-Real.exp (-2))) ^ ((-2)/3:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos s) hc)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) (Real.exp_pos s).le) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (Real.exp_pos s).le hc.le,←Real.exp_mul]
      rw [mul_comm s ((-2)/3:ℝ),mul_comm]

private theorem markedAngularKernel_measurable : Measurable K := by
  unfold markedAngularWeightedRadialKernel
  fun_prop

private theorem markedAngularKernel_tail_majorant (a : ℝ) :
    IntegrableOn (fun s => Ctail * Real.exp (((-2)/3:ℝ)*s)) (Ioi a) :=
  (integrableOn_exp_mul_Ioi (by norm_num : ((-2)/3:ℝ) < 0) a).const_mul Ctail

private theorem markedAngularKernel_tail_integrable {a : ℝ} (ha : 1 ≤ a) : IntegrableOn M (Ioi a) := by
  apply (markedAngularKernel_tail_majorant a).mono'
  · exact (markedAngularKernel_measurable.pow_const (4/3:ℝ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (markedAngularKernel_nonneg s) _)]
    exact markedAngularKernel_tail (ha.trans (le_of_lt hs))

private theorem markedAngularKernel_tail_integral {a : ℝ} (ha : 1 ≤ a) :
    (∫ s in Ioi a, M s) ≤ ((3/2:ℝ)*Ctail)*Real.exp (((-2)/3:ℝ)*a) := by
  calc
    _ ≤ ∫ s in Ioi a, Ctail * Real.exp (((-2)/3:ℝ)*s) :=
      setIntegral_mono_on (markedAngularKernel_tail_integrable ha) (markedAngularKernel_tail_majorant a)
        measurableSet_Ioi (fun _ hs => markedAngularKernel_tail (ha.trans (le_of_lt hs)))
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : ((-2)/3:ℝ) < 0) a]
      ring

private theorem markedAngularKernel_head_integrable : IntegrableOn M (Ioc 0 1) := by
  have hMaj : IntegrableOn (fun s:ℝ => s^((-2)/3:ℝ)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)<(-2)/3)).1
  apply hMaj.mono'
  · exact (markedAngularKernel_measurable.pow_const (4/3:ℝ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (markedAngularKernel_nonneg s) _)]
    exact markedAngularKernel_near hs.1

private theorem markedAngularKernel_head_integral : (∫ s in Ioc (0:ℝ) 1, M s) ≤ 3 := by
  have hMaj : IntegrableOn (fun s:ℝ => s^((-2)/3:ℝ)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)<(-2)/3)).1
  calc
    _ ≤ ∫ s in Ioc (0:ℝ) 1, s^((-2)/3:ℝ) :=
      setIntegral_mono_on markedAngularKernel_head_integrable hMaj measurableSet_Ioc
        (fun _ hs => markedAngularKernel_near hs.1)
    _ = 3 := by
      rw [←intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ) < (-2)/3))]
      norm_num

private theorem markedAngularKernel_lp {A : Set ℝ} (hA : IntegrableOn M A) :
    MemLp K pH (volume.restrict A) ∧
      eLpNorm K pH (volume.restrict A) = ENNReal.ofReal ((∫ s in A, M s) ^ (3/4:ℝ)) := by
  have p0 : pH ≠ 0 := by norm_num
  have pinf : pH ≠ ⊤ := ENNReal.ofReal_ne_top
  have pp : (pH).toReal = (4/3:ℝ) := ENNReal.toReal_ofReal (by norm_num)
  have he : (fun s:ℝ => ‖K s‖ ^ (pH).toReal) = M := by
    funext s
    rw [pp,Real.norm_of_nonneg (markedAngularKernel_nonneg s)]
  have hm : MemLp K pH (volume.restrict A) := (integrable_norm_rpow_iff
    markedAngularKernel_measurable.aestronglyMeasurable p0 pinf).mp (by rwa [he])
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm p0 pinf, he, pp]
  norm_num

/-- Both estimates in the actual 4/3 angular-dual exponent. No scale in the
constant. For L=R/2 the only variable exponential in the last bound is
exp(-R/4). The real coefficient estimates still have to be integrated
against the original fourth-power data, and the original frame must
actually identify the two real traces before angular reflection. -/
theorem markedAngularWeightedRadialKernel_holder_bounds :
    MemLp K pH (volume.restrict (Ioi 0)) ∧
    eLpNorm K pH (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal ((3 + ((3/2:ℝ)*Ctail)*Real.exp ((-2)/3)) ^ (3/4:ℝ)) ∧
    ∀ L : ℝ, 2 ≤ L → eLpNorm K pH (volume.restrict (Ioi (L-1))) ≤
      ENNReal.ofReal (((3/2:ℝ)*Ctail)^(3/4:ℝ) * Real.exp (1/2:ℝ) * Real.exp (-L/2)) := by
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext s
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (hs|hs)
      · exact hs.1
      · linarith
    · intro hs
      rcases le_or_gt s 1 with h|h
      · exact Or.inl ⟨hs,h⟩
      · exact Or.inr h
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'
  have ht := markedAngularKernel_tail_integrable (a:=1) le_rfl
  have hi := markedAngularKernel_head_integrable.union ht
  rw [hu] at hi
  have hfull : (∫ s in Ioi (0:ℝ), M s) ≤ 3 + ((3/2:ℝ)*Ctail)*Real.exp ((-2)/3) := by
    rw [←hu,setIntegral_union hd measurableSet_Ioi markedAngularKernel_head_integrable ht]
    exact add_le_add markedAngularKernel_head_integral (by simpa using markedAngularKernel_tail_integral (a:=1) le_rfl)
  have nn (a : ℝ) : 0 ≤ ∫ s in Ioi a, M s := integral_nonneg fun s =>
    Real.rpow_nonneg (markedAngularKernel_nonneg s) _
  have full := markedAngularKernel_lp hi
  refine ⟨full.1,?_,?_⟩
  · rw [full.2]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (nn 0) hfull (by norm_num))
  · intro L hL
    have ha : 1 ≤ L-1 := by linarith
    rw [(markedAngularKernel_lp (markedAngularKernel_tail_integrable ha)).2]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (((3/2:ℝ)*Ctail)*Real.exp (((-2)/3:ℝ)*(L-1)))^(3/4:ℝ) :=
        Real.rpow_le_rpow (nn _) (markedAngularKernel_tail_integral ha) (by norm_num)
      _ = _ := by
        have hC : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
        have hA : 0 ≤ (3/2:ℝ)*Ctail := mul_nonneg (by norm_num) (Real.rpow_nonneg hC.le _)
        rw [Real.mul_rpow hA (Real.exp_pos _).le, ←Real.exp_mul]
        rw [mul_assoc (((3/2:ℝ)*Ctail)^(3/4:ℝ)) (Real.exp (1/2:ℝ)) (Real.exp (-L/2)),
          ←Real.exp_add]
        congr 2
        ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngularWeightedRadialKernel_eq_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngularWeightedRadialKernel_eq_packet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngularWeightedRadialKernel_holder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngularWeightedRadialKernel_holder_bounds
