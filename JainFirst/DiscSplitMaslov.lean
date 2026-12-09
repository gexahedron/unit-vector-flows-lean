module

public import JainFirst.DiscSplit
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The Maslov index of the split disc boundary condition

The determinant of the diagonal half-turn frame is the exponential of the sum of its angle
functions. This identifies the numerical index of the weak split operator with rank plus the
Maslov index of its boundary loop.
-/

public noncomputable section

open Module Real TauCeti
open scoped BigOperators ENNReal NNReal unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

private def splitRealPlane (ι : Type*) : Submodule ℝ (ι → ℂ) :=
  Submodule.pi Set.univ fun _ ↦ Submodule.span ℝ {(1 : ℂ)}

omit [Fintype ι] in
private theorem splitRealPlane_maximal :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (ι → ℂ) Complex.I).restrictScalars ℝ)
      (splitRealPlane ι) := by
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hu ⟨v, hv, rfl⟩
    funext i
    exact (Submodule.disjoint_def.1 isMaximalTotallyReal_span_one.disjoint) _
      (Submodule.mem_pi.1 hu i (Set.mem_univ i))
      ⟨v i, Submodule.mem_pi.1 hv i (Set.mem_univ i), rfl⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    have hreal (v : ι → ℝ) : (fun i ↦ (v i : ℂ)) ∈ splitRealPlane ι := by
      exact Submodule.mem_pi.2 fun i _ ↦ Submodule.mem_span_singleton.2 ⟨v i, by simp⟩
    refine Submodule.mem_sup.2 ⟨_, hreal (fun i ↦ (u i).re), _,
      ⟨_, hreal (fun i ↦ (u i).im), rfl⟩, funext fun i ↦ ?_⟩
    change ((u i).re : ℂ) + (Complex.I * (u i).im) = u i
    rw [mul_comm Complex.I, Complex.re_add_im]

private def splitPhase (k : ι → ℤ) (t : I) (i : ι) : ℂ :=
  Complex.exp ((π * k i * t : ℝ) * Complex.I)

private def splitFrame (k : ι → ℤ) (t : I) : (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.smulOfNeZero ℂ ℂ (splitPhase k t i)
      (Complex.exp_ne_zero _)).toContinuousLinearEquiv

private theorem splitFrame_continuous (k : ι → ℤ) :
    Continuous fun t ↦ (splitFrame k t : (ι → ℂ) →L[ℂ] (ι → ℂ)) := by
  classical
  let P (i : ι) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    (ContinuousLinearMap.single ℂ (fun _ ↦ ℂ) i).comp (ContinuousLinearMap.proj i)
  have hP (t : I) : (splitFrame k t : (ι → ℂ) →L[ℂ] (ι → ℂ)) =
      ∑ i, splitPhase k t i • P i := by
    ext1 u
    funext i
    simp [splitFrame, P, Finset.sum_apply, Pi.single_apply]
  simp_rw [hP]
  exact continuous_finsetSum _ fun i _ ↦ (by unfold splitPhase; fun_prop :
    Continuous fun t : I ↦ splitPhase k t i).smul continuous_const

omit [Fintype ι] in
private theorem splitRotatingPlanes_eq_map (k : ι → ℤ) (t : I) :
    splitRotatingPlanes k (Circle.expLoop t) =
      (splitRealPlane ι).map (LinearMap.restrictScalars ℝ
        ((splitFrame k t).toLinearEquiv : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) := by
  classical
  have hline (i : ι) : rotatingLine (k i) (Circle.expLoop t) =
      (Submodule.span ℝ {(1 : ℂ)}).map
        ((LinearMap.lsmul ℂ ℂ (splitPhase k t i)).restrictScalars ℝ) :=
    rotatingLine_expLoop_eq_map (k i) t
  ext u
  constructor
  · intro hu
    have h (i : ι) : ∃ x ∈ Submodule.span ℝ {(1 : ℂ)}, splitPhase k t i * x = u i := by
      have hi := Submodule.mem_pi.1 hu i (Set.mem_univ i)
      rw [hline] at hi
      exact Submodule.mem_map.1 hi
    choose v hv hv' using h
    exact ⟨v, Submodule.mem_pi.2 (fun i _ ↦ hv i), funext hv'⟩
  · rintro ⟨v, hv, rfl⟩
    apply Submodule.mem_pi.2
    intro i _
    rw [hline]
    exact ⟨v i, Submodule.mem_pi.1 hv i (Set.mem_univ i), rfl⟩

/-- The finite direct sum of the `k i` half-turns of the coordinate real lines. -/
def splitRotatingLoop (k : ι → ℤ) : TotallyRealLoop (ι → ℂ) where
  toFun t := splitRotatingPlanes k (Circle.expLoop t)
  exists_frame := ⟨splitRealPlane ι, splitRealPlane_maximal, splitFrame k, splitFrame_continuous k,
    splitRotatingPlanes_eq_map k⟩
  toFun_zero_eq_toFun_one := congrArg (splitRotatingPlanes k)
    (Circle.expLoop.source.trans Circle.expLoop.target.symm)

/-- The sum of the partial twists is the Maslov index of the split loop. -/
theorem maslovIndex_splitRotatingLoop (k : ι → ℤ) :
    (splitRotatingLoop k).maslovIndex = ∑ i, k i := by
  let θ (t : I) : ℝ := ∑ i, π * (k i : ℝ) * t
  have hθ : Continuous θ := continuous_finsetSum _ fun i _ ↦ by fun_prop
  have he (t : I) : LinearMap.det
      ((splitFrame k t).toLinearEquiv : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
        Complex.exp (θ t * Complex.I) := by
    change (LinearMap.piMap fun i ↦ ((LinearEquiv.smulOfNeZero ℂ ℂ (splitPhase k t i)
      (Complex.exp_ne_zero _)) : ℂ →ₗ[ℂ] ℂ)).det = _
    rw [LinearMap.det_piMap]
    have h (i : ι) : ((LinearEquiv.smulOfNeZero ℂ ℂ (splitPhase k t i)
          (Complex.exp_ne_zero _)) : ℂ →ₗ[ℂ] ℂ) = splitPhase k t i • LinearMap.id := by ext; simp
    simp_rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_self, pow_one]
    have hcast : (θ t : ℂ) = ∑ i, ((π * (k i : ℝ) * t : ℝ) : ℂ) := by
      change Complex.ofRealHom (∑ i, π * (k i : ℝ) * t) =
        ∑ i, Complex.ofRealHom (π * (k i : ℝ) * t)
      exact map_sum _ _ _
    simp only [hcast, Finset.sum_mul, Complex.exp_sum, splitPhase]
  have hμ := (splitRotatingLoop k).sub_eq_maslovIndex_mul_pi
    (fun t ↦ (splitFrame k t).toLinearEquiv) (splitRotatingPlanes_eq_map k) hθ
      (fun t ↦ by rw [he]; simp)
  have hs : θ 1 - θ 0 = (↑(∑ i, k i) : ℝ) * π := by
    have heq : (∑ i, π * (k i : ℝ)) = (∑ i, (k i : ℝ)) * π := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simpa [θ, Int.cast_sum] using heq
  rw [hs] at hμ
  exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero hμ.symm)

/-- The split loop evaluated at `t` gives the split planes at the corresponding circle point. -/
@[simp]
theorem splitRotatingLoop_apply (k : ι → ℤ) (t : I) :
    splitRotatingLoop k t = splitRotatingPlanes k (Circle.expLoop t) :=
  (rfl)

/-- The split disc operator is Fredholm with index equal to rank plus Maslov index. -/
theorem splitBoundaryDbarL_isFredholm_index_maslov
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (k : ι → ℤ) :
    (splitBoundaryDbarL hp k).IsFredholm ∧
      (splitBoundaryDbarL hp k).index = Fintype.card ι + (splitRotatingLoop k).maslovIndex := by
  rw [maslovIndex_splitRotatingLoop]
  exact splitBoundaryDbarL_isFredholm_index hp k

end JainFirst.DiscSobolev
