module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.HostMaps
import all JainFirst.Unconditional.Polygon.Caps.InputCapData

/-!
# The host transports T-k and T-ι of the cap operators (package A)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11: the half-plane
operator `D_{H,λ}` does not depend on where the cap is attached ("two copies" of the base cap, and
the move of a cap from one end of the host to another). For an affine host `R : AffineEndRadii d hn`
every cap is the half-plane read in one of two half-plane charts, and the caps are related by EXACT
changes of variables `ψ = W⁻¹ ∘ A ∘ U` with `A` real affine:

* **T-k** (`inputCap_transport`): the input cap operators at any two ends `i`, `j` (same path, same
  depth `L`, same weight `δ`, same constant structure `K`, `K² = −1`) have the same Fredholm status
  and the same index. Host map: `W ↦ c_j + (r_j/r_i)(W − c_i)` in the output half-plane coordinate.
* **T-ι** (`outputCap_transport`): the output cap operator with path `γ` and the input cap operator
  at any end `j` with the same path. Host map: `V ↦ c_j + r_j r₀ V` from the output cap coordinate
  `V = −1/(W − c₀)` to `W` (for `j = 1` the involution exchanging `ζ₀` and `ζ₁`).

Both come from the continuous linear equivalences `ConformalPullback.equivW1p`, `equivLp` of the
literal completions intertwining the literal `capOperator`s (`capSobolevData_capOperator_*`); no
deformation and no compact perturbation is used. No hypothesis on `L`, `δ` or the path is needed.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Coordinates

/-- The boundary parameter of a cap read in a half-plane chart: `exp (π L) (Re U − c)/r`. -/
@[expose] def chartCoordinate {m : ℕ} {e : Domain m} (U : CapChart e) (c r L : ℝ) (z : ℂ) : ℝ :=
  Real.exp (Real.pi * L) * (((U.toFun z).re - c) / r)

/-- **The host maps preserve the boundary parameter exactly.** -/
theorem chartCoordinate_capHostMap {m k : ℕ} {e : Domain m} {e' : Domain k} (W : CapChart e)
    (U : CapChart e') {c c' r r' L : ℝ} (hr : 0 < r) (hr' : 0 < r') {z : ℂ} (hz : z ∈ e'.surface) :
    chartCoordinate W c r L (capHostMap W U c c' (r / r') z) = chartCoordinate U c' r' L z := by
  rw [chartCoordinate, chartCoordinate, toFun_capHostMap W U (div_pos hr hr').le hz, capAffine_re]
  congr 1
  field_simp
  ring

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

theorem inputCapCoordinate_eq_chart (i : Fin (n + 1)) (L : ℝ) (z : ℂ) :
    inputCapCoordinate R i L z =
      chartCoordinate (halfPlaneChart (inputCapDomain d)) (R.center i) (R.radius i) L z := by
  rw [inputCapCoordinate, chartCoordinate, halfPlaneChart_toFun,
    outputHalfPlaneCoordinate_inputCapDomain]

theorem outputCapCoordinate_eq_chart (L : ℝ) (z : ℂ) :
    outputCapCoordinate R L z = chartCoordinate (outputCapChart d hn) 0 (R.output)⁻¹ L z := by
  rw [outputCapCoordinate, chartCoordinate, outputCapChart_toFun, sub_zero, div_inv_eq_mul,
    mul_comm (outputCapCoord d hn z).re]

theorem output_pos' : 0 < R.output := by
  have h := R.radius_pos 0
  rwa [radius_zero] at h

theorem inputCapSobolevData_eq_chart (i : Fin (n + 1)) (L δ : ℝ) :
    inputCapSobolevData R i L δ =
      capSobolevData (halfPlaneChart (inputCapDomain d)).toFun
        (fun z ↦ cylindricalFactor (inputCapDomain d) (outputHalfPlaneCoordinate (inputCapDomain d) z))
        (R.center i) (R.radius i) L δ (inputCapDomain d).surface := by
  unfold inputCapSobolevData
  rfl

theorem outputCapSobolevData_eq_chart (L δ : ℝ) :
    outputCapSobolevData R L δ =
      capSobolevData (outputCapChart d hn).toFun (outputCapFactor d hn) 0 (R.output)⁻¹ L δ
        (outputCapDomain d hn).surface := rfl

end Coordinates

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- **T-k: moving an input cap from end `i` to end `j`.** For every cap path `γ`, every pair of ends
`i`, `j`, every depth `L`, weight `δ` and every constant structure `K` with `K² = −1`, the literal
input cap operators at end `i` and at end `j` have the same Fredholm status and the same index (an
exact change of variables of the completions, `ψ = W⁻¹ ∘ (w ↦ c_j + (r_j/r_i)(w − c_i)) ∘ W`). -/
theorem inputCap_transport (γ : CapPath Ω J Λs Λe) (i j : Fin (n + 1)) (L δ : ℝ) {K : V →L[ℝ] V}
    (hK : K * K = -1) :
    ((capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) K).IsFredholm ↔
      (capOperator (inputCapSobolevData R j L δ) (inputCapDomain d) (inputCapPlanes R γ j L)
        K).IsFredholm) ∧
    (capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) K).index =
      (capOperator (inputCapSobolevData R j L δ) (inputCapDomain d) (inputCapPlanes R γ j L) K).index := by
  set e := inputCapDomain d
  set W := halfPlaneChart e
  have hj := R.radius_pos j
  have hi := R.radius_pos i
  have hdz : ∀ z ∈ openDisc, (fun z ↦ cylindricalFactor e (outputHalfPlaneCoordinate e z)) z *
      W.deriv z = -(Real.pi : ℂ) := fun z hz ↦ halfPlaneChart_factor e hz
  have hF : ∀ i' j' z, z ∈ e.side i' → capHostMap W W (R.center j) (R.center i)
      (R.radius j / R.radius i) z ∈ e.side j' →
      inputCapPlanes R γ j L j' (capHostMap W W (R.center j) (R.center i) (R.radius j / R.radius i) z) ≤
        inputCapPlanes R γ i L i' z := by
    intro i' j' z hz _
    have hzs := side_subset_surface' e i' hz
    change γ.plane (inputCapCoordinate R j L _) ≤ γ.plane (inputCapCoordinate R i L z)
    rw [inputCapCoordinate_eq_chart, inputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap W W hj hi hzs]
  have hF' : ∀ i' j' w, w ∈ e.side i' → capHostMap W W (R.center i) (R.center j)
      (R.radius i / R.radius j) w ∈ e.side j' →
      inputCapPlanes R γ i L j' (capHostMap W W (R.center i) (R.center j) (R.radius i / R.radius j) w) ≤
        inputCapPlanes R γ j L i' w := by
    intro i' j' w hw _
    have hws := side_subset_surface' e i' hw
    change γ.plane (inputCapCoordinate R i L _) ≤ γ.plane (inputCapCoordinate R j L w)
    rw [inputCapCoordinate_eq_chart, inputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap W W hi hj hws]
  rw [inputCapSobolevData_eq_chart R i, inputCapSobolevData_eq_chart R j]
  exact ⟨(capSobolevData_capOperator_isFredholm_iff W W hj hi hdz hdz hF hF' hK).symm,
    (capSobolevData_capOperator_index_eq W W hj hi hdz hdz hF hF' hK).symm⟩

/-- **T-ι: the output cap is the input cap of end `j` with the same path.** For every cap path `γ`
(read on the output cap from its side `t' = 0`, which is the polygon side `t = 1`), every end `j`,
every depth `L`, weight `δ` and every `K` with `K² = −1`, the literal output cap operator and the
literal input cap operator at end `j` with the same path have the same Fredholm status and the same
index (an exact change of variables, `ψ = W⁻¹ ∘ (v ↦ c_j + r_j r₀ v) ∘ V`; for `j = 1` it exchanges
`ζ₀` and `ζ₁`). For a transverse model `c` and `K = c.principal 0 = (swapModel c).principal 0` this
is the comparison of the output cap of `(c, γ)` with the input cap of `(swapModel c, γ)`. -/
theorem outputCap_transport (γ : CapPath Ω J Λs Λe) (j : Fin (n + 1)) (L δ : ℝ) {K : V →L[ℝ] V}
    (hK : K * K = -1) :
    ((capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L)
        K).IsFredholm ↔
      (capOperator (inputCapSobolevData R j L δ) (inputCapDomain d) (inputCapPlanes R γ j L)
        K).IsFredholm) ∧
    (capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L) K).index =
      (capOperator (inputCapSobolevData R j L δ) (inputCapDomain d) (inputCapPlanes R γ j L) K).index := by
  set e := inputCapDomain d
  set e' := outputCapDomain d hn
  set W := halfPlaneChart e
  set U := outputCapChart d hn
  have hj := R.radius_pos j
  have h0 : 0 < (R.output)⁻¹ := inv_pos.2 (output_pos' R)
  have hdz : ∀ z ∈ openDisc, (fun z ↦ cylindricalFactor e (outputHalfPlaneCoordinate e z)) z *
      W.deriv z = -(Real.pi : ℂ) := fun z hz ↦ halfPlaneChart_factor e hz
  have hdz' : ∀ z ∈ openDisc, outputCapFactor d hn z * U.deriv z = -(Real.pi : ℂ) :=
    fun z hz ↦ outputCapChart_factor d hn hz
  have hF : ∀ i' j' z, z ∈ e'.side i' → capHostMap W U (R.center j) 0
      (R.radius j / (R.output)⁻¹) z ∈ e.side j' →
      inputCapPlanes R γ j L j' (capHostMap W U (R.center j) 0 (R.radius j / (R.output)⁻¹) z) ≤
        outputCapPlanes R γ L i' z := by
    intro i' j' z hz _
    have hzs := side_subset_surface' e' i' hz
    change γ.plane (inputCapCoordinate R j L _) ≤ γ.plane (outputCapCoordinate R L z)
    rw [inputCapCoordinate_eq_chart, outputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap W U hj h0 hzs]
  have hF' : ∀ i' j' w, w ∈ e.side i' → capHostMap U W 0 (R.center j)
      ((R.output)⁻¹ / R.radius j) w ∈ e'.side j' →
      outputCapPlanes R γ L j' (capHostMap U W 0 (R.center j) ((R.output)⁻¹ / R.radius j) w) ≤
        inputCapPlanes R γ j L i' w := by
    intro i' j' w hw _
    have hws := side_subset_surface' e i' hw
    change γ.plane (outputCapCoordinate R L _) ≤ γ.plane (inputCapCoordinate R j L w)
    rw [inputCapCoordinate_eq_chart, outputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap U W h0 hj hws]
  rw [inputCapSobolevData_eq_chart R j, outputCapSobolevData_eq_chart R]
  exact ⟨(capSobolevData_capOperator_isFredholm_iff W U hj h0 hdz hdz' hF hF' hK).symm,
    (capSobolevData_capOperator_index_eq W U hj h0 hdz hdz' hF hF' hK).symm⟩

end JainFirst.Unconditional.Polygon.Caps.Degree
