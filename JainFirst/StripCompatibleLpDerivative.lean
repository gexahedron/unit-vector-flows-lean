module

public import JainFirst.StripParameterApproximation
public import TauCeti.Analysis.Calculus.FDeriv.Remainder
import all JainFirst.StripParameterApproximation

/-!
# The actual compatible parameter derivative in `Lᵖ`

At a fixed strip and fixed `Lᵖ` derivative factor, the nonlinear compatible family gives
an actual `Lᵖ` map. Its Fréchet derivative is UREG2's `compatibleParameterAction`.
The uniform remainder is proved on the compact parameter support before composition
with the strip, so no pointwise-to-`Lᵖ` differentiation assumption is used.
-/

public noncomputable section

open Asymptotics Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ENNReal

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {S X V : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {K : Compacts X}
  (σ : SymplecticForm V) (J : X → AlmostComplexStructure V)
  (hJ : ContDiff ℝ k (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap))

/-- The genuine compatible structure increment as a supported `Cᵏ` field.
This definition alone does not assert smoothness into the `Cᵏ` norm. -/
def compatibleFieldIncrement (Y : compatibleDirections (k := k) (K := K) σ J) :
    NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K :=
  NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
    ⟨fun x ↦ LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y x).toLinearMap -
        LinearMap.toContinuousLinearMap (J x).toLinearMap,
      ((contDiff_supportedCompatibleFamily σ J hJ).comp
        (contDiff_const.prodMk contDiff_id)).sub hJ,
      fun x hx ↦ by
        simp only [supportedCompatibleFamily_eq_of_notMem σ J Y hx, sub_self,
          Pi.zero_apply]⟩

/-- Pointwise formula for the supported nonlinear structure increment. -/
theorem compatibleFieldIncrement_apply
    (Y : compatibleDirections (k := k) (K := K) σ J) (x : X) :
    compatibleFieldIncrement σ J hJ Y x =
      LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y x).toLinearMap -
        LinearMap.toContinuousLinearMap (J x).toLinearMap := by
  simp only [compatibleFieldIncrement,
    NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn]
  rfl

/-- The base parameter has zero structure increment. -/
@[simp]
theorem compatibleFieldIncrement_zero :
    compatibleFieldIncrement (k := k) (K := K) σ J hJ 0 = 0 := by
  ext x
  simp only [compatibleFieldIncrement_apply, supportedCompatibleFamily_zero, sub_self,
    NormedContDiffMapSupportedIn.coe_zero, Pi.zero_apply]

variable {u : S → X} (hu : Continuous u) {w : S → V} (hw : MemLp w p μ)

/-- The actual nonlinear compatible parameter term at a fixed map and derivative factor. -/
def nonlinearCompatibleAction (Y : compatibleDirections (k := k) (K := K) σ J) :
    Lp V p μ :=
  supportedAction hu hw (compatibleFieldIncrement σ J hJ Y)

/-- The nonlinear term is exactly the structure increment applied to the derivative factor. -/
theorem nonlinearCompatibleAction_ae
    (Y : compatibleDirections (k := k) (K := K) σ J) :
    nonlinearCompatibleAction σ J hJ hu hw Y =ᵐ[μ] fun z ↦
      (LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y (u z)).toLinearMap -
        LinearMap.toContinuousLinearMap (J (u z)).toLinearMap) (w z) := by
  simpa only [nonlinearCompatibleAction, compatibleFieldIncrement_apply] using
    coeFn_supportedAction hu hw (compatibleFieldIncrement σ J hJ Y)

/-- The parameter term vanishes at its base point. -/
@[simp]
theorem nonlinearCompatibleAction_zero :
    nonlinearCompatibleAction (k := k) (K := K) σ J hJ hu hw 0 = 0 := by
  simp only [nonlinearCompatibleAction, compatibleFieldIncrement_zero, map_zero]

/-- The actual nonlinear `Lᵖ` parameter map has exactly UREG2's bounded compatible
parameter action as its Fréchet derivative. Compact support supplies a uniform
Taylor remainder; no smooth density or integral differentiation premise is assumed. -/
theorem hasFDerivAt_nonlinearCompatibleAction (hk : 1 ≤ k) :
    HasFDerivAt (nonlinearCompatibleAction (k := k) (K := K) σ J hJ hu hw)
      (compatibleParameterAction hu hw σ J) 0 := by
  let P := compatibleDirections (k := k) (K := K) σ J
  let H : X → P → V →L[ℝ] V := fun x Y ↦
    LinearMap.toContinuousLinearMap (supportedCompatibleFamily σ J Y x).toLinearMap
  have hH : ContDiff ℝ 1 (uncurry H) :=
    ((contDiff_supportedCompatibleFamily σ J hJ).of_le (by exact_mod_cast hk)).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hD (x : X) : fderiv ℝ (H x) 0 =
      (supportedEval x).comp (compatibleDirections σ J).subtypeL :=
    (hasFDerivAt_supportedCompatibleFamily σ J hk hJ x).fderiv
  have hDEval (x : X) (Y : P) : fderiv ℝ (H x) 0 Y = Y.val x := by
    rw [hD x, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, supportedEval_apply]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  let η := ε / (‖hw.toLp w‖ + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hrem⟩ := K.isCompact.exists_pos_forall_norm_sub_sub_fderiv_le
    (F := H) (x := fun _ ↦ (0 : P)) (fun _ _ ↦ hH.contDiffAt) continuousOn_const hη
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with Y hY
  have hYn : ‖Y‖ ≤ δ :=
    (show ‖Y‖ < δ by simpa only [Metric.mem_ball, dist_zero_right] using hY).le
  have hbound (x : X) : ‖compatibleFieldIncrement σ J hJ Y x - Y.val x‖ ≤ η * ‖Y‖ := by
    by_cases hx : x ∈ K
    · have hr := hrem x hx Y hYn
      rw [zero_add, hDEval x Y] at hr
      simpa [H, compatibleFieldIncrement_apply] using hr
    · rw [(compatibleFieldIncrement σ J hJ Y).zero_on_compl hx, Y.val.zero_on_compl hx]
      simp only [Pi.zero_apply, sub_self, norm_zero]
      positivity
  have heq : nonlinearCompatibleAction σ J hJ hu hw (0 + Y) -
      nonlinearCompatibleAction σ J hJ hu hw (0 : P) - compatibleParameterAction hu hw σ J Y =
      supportedAction hu hw (compatibleFieldIncrement σ J hJ Y - Y.val) := by
    simp [nonlinearCompatibleAction, compatibleParameterAction]
  rw [heq]
  have hn : ‖supportedAction hu hw (compatibleFieldIncrement σ J hJ Y - Y.val)‖ ≤
      (η * ‖Y‖) * ‖hw.toLp w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coeFn_supportedAction hu hw (compatibleFieldIncrement σ J hJ Y - Y.val),
      hw.coeFn_toLp] with z hz hwz
    rw [hz, hwz]
    simp only [NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply]
    exact ((compatibleFieldIncrement σ J hJ Y (u z) - Y.val (u z)).le_opNorm (w z)).trans
      (mul_le_mul_of_nonneg_right (hbound (u z)) (norm_nonneg _))
  refine hn.trans ?_
  have hc : η * ‖hw.toLp w‖ ≤ ε := by
    dsimp [η]
    have hden : 0 < ‖hw.toLp w‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [norm_nonneg (hw.toLp w)]
  nlinarith [norm_nonneg Y]

end JainFirst.UREG
