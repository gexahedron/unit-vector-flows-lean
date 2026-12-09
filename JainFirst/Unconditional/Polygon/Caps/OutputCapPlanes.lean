module

public import JainFirst.Unconditional.Polygon.Caps.OutputCapData
public import JainFirst.Unconditional.Polygon.Caps.InputCapPlanes

/-!
# The Lagrangian boundary condition of the cap of the output end

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (Lemma 11.11) and (11.39), for the
output end of a polygon with end radii `R`, with the REVERSED convention: the output cap end
`outputCapEnd R` reads the polygon output chart backwards, `(s, t) ↦ R.strip 0 (-s, 1 - t)`, so the
cap side `t = 0` is the polygon side `t = 1` (upper plane) and the cap path runs from the upper to the
lower end plane. The boundary parameter is

  `outputCapCoordinate R L z = exp (π L) · R.output · Re (outputCapCoord z)`,

smooth on `D̄ \ {ζ₁}` (through the filled point `ζ₀`), equal to `-exp (π (L - s)) cos (π t)` at the cap
end point `R.strip 0 (-s, 1 - t)` (the same formula as for the input caps, in cap coordinates).

* `outputCapPlanes_isLagrangian`, `outputCapPlanes_isMaximalTotallyReal`, `outputCapFrame_contDiffAt`,
  `outputCapFrameInv_contDiffAt`;
* `outputCapPlanes_strip_model`, `outputCapPlanes_end`: for `s ≤ L` the planes at the cap point
  `(s, t_b)` are `c.planes (!b) s`;
* `outputCapPlanes_trace` (**realization**): on the overlap with the deep part of the polygon output end
  (`start < -s ≤ L`) the cap condition is the polygon's linearized boundary condition `F` read in the
  source frame `C` of the end model.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping
open AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- **The boundary parameter of the output cap at depth `L`.** -/
@[expose] def outputCapCoordinate (L : ℝ) (z : ℂ) : ℝ :=
  Real.exp (Real.pi * L) * (R.output * (outputCapCoord d hn z).re)

/-- The frame of the output cap planes. -/
@[expose] def outputCapFrame (γ : CapPath Ω J Λs Λe) (L : ℝ) (z : ℂ) : V →L[ℝ] V :=
  γ.frame (outputCapCoordinate R L z)

/-- The inverse frame. -/
@[expose] def outputCapFrameInv (γ : CapPath Ω J Λs Λe) (L : ℝ) (z : ℂ) : V →L[ℝ] V :=
  γ.frameInv (outputCapCoordinate R L z)

/-- **The Lagrangian boundary condition of the output cap.** -/
@[expose] def outputCapPlanes (γ : CapPath Ω J Λs Λe) (L : ℝ) : Fin 1 → ℂ → Submodule ℝ V :=
  fun _ z ↦ γ.plane (outputCapCoordinate R L z)

theorem outputCapPlanes_eq_map (γ : CapPath Ω J Λs Λe) (L : ℝ) (k : Fin 1) (z : ℂ) :
    outputCapPlanes R γ L k z = Λs.map (outputCapFrame R γ L z : V →ₗ[ℝ] V) := rfl

theorem outputCapPlanes_isLagrangian (γ : CapPath Ω J Λs Λe) (L : ℝ) (k : Fin 1) (z : ℂ) :
    Ω.IsLagrangian (outputCapPlanes R γ L k z) :=
  γ.plane_isLagrangian _

theorem outputCapPlanes_isMaximalTotallyReal [FiniteDimensional ℝ V] (hJ : Ω.Compatible J)
    (γ : CapPath Ω J Λs Λe) (L : ℝ) (k : Fin 1) (z : ℂ) :
    IsMaximalTotallyReal J.toLinearMap (outputCapPlanes R γ L k z) :=
  (outputCapPlanes_isLagrangian R γ L k z).isMaximalTotallyReal_of_compatible hJ

theorem outputCapFrame_inv (γ : CapPath Ω J Λs Λe) (L : ℝ) (z : ℂ) (v : V) :
    outputCapFrameInv R γ L z (outputCapFrame R γ L z v) = v ∧
      outputCapFrame R γ L z (outputCapFrameInv R γ L z v) = v :=
  ⟨γ.inv_frame _ v, γ.frame_inv _ v⟩

theorem outputCapFrame_complexLinear (γ : CapPath Ω J Λs Λe) (L : ℝ) (z : ℂ) (v : V) :
    outputCapFrame R γ L z (J v) = J (outputCapFrame R γ L z v) :=
  γ.complexLinear _ v

theorem outputCapCoordinate_contDiffAt (L : ℝ) {z : ℂ}
    (hz : z ∈ (outputCapDomain d hn).surface) : ContDiffAt ℝ ∞ (outputCapCoordinate R L) z :=
  contDiffAt_const.mul (contDiffAt_const.mul
    (reCLM.contDiff.contDiffAt.comp z (outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz))))

/-- **The output cap frame is smooth on the output cap surface** (through the filled point `ζ₀`). -/
theorem outputCapFrame_contDiffAt (γ : CapPath Ω J Λs Λe) (L : ℝ) {z : ℂ}
    (hz : z ∈ (outputCapDomain d hn).surface) : ContDiffAt ℝ ∞ (outputCapFrame R γ L) z :=
  γ.smooth.contDiffAt.comp z (outputCapCoordinate_contDiffAt R L hz)

theorem outputCapFrameInv_contDiffAt (γ : CapPath Ω J Λs Λe) (L : ℝ) {z : ℂ}
    (hz : z ∈ (outputCapDomain d hn).surface) : ContDiffAt ℝ ∞ (outputCapFrameInv R γ L) z :=
  γ.smoothInv.contDiffAt.comp z (outputCapCoordinate_contDiffAt R L hz)

/-- The boundary parameter at the cap point `R.strip 0 (-p.1, 1 - p.2)`. -/
theorem outputCapCoordinate_strip (L : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    outputCapCoordinate R L (R.strip 0 (-p.1, 1 - p.2)) =
      -Real.exp (Real.pi * (L - p.1)) * Real.cos (Real.pi * p.2) := by
  have hpos : 0 < R.output := by
    rw [← radius_zero R]
    exact R.radius_pos 0
  rw [outputCapCoordinate, outputCapCoord_strip R hp]
  rw [show ((R.output : ℂ)⁻¹ * stripExp p.1 p.2).re = R.output⁻¹ * (stripExp p.1 p.2).re by
    rw [← ofReal_inv, re_ofReal_mul]]
  rw [stripExp_re, show Real.pi * (L - p.1) = Real.pi * L + -Real.pi * p.1 by ring, Real.exp_add]
  field_simp

/-- **Constancy on the output cap end and neck**: at the cap point `(s, t_b)` with `s ≤ L` the
planes are the start plane (`b = false`, cap side `t = 0`) or the end plane (`b = true`). -/
theorem outputCapPlanes_strip (γ : CapPath Ω J Λs Λe) {L s : ℝ} (hs : s ≤ L) (b : Bool) (k : Fin 1) :
    outputCapPlanes R γ L k (R.strip 0 (-s, 1 - (if b then 1 else 0))) = if b then Λe else Λs := by
  have hp : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ closedStrip := by
    cases b <;> simp [closedStrip]
  have h1 : 1 ≤ Real.exp (Real.pi * (L - s)) :=
    Real.one_le_exp_iff.2 (mul_nonneg Real.pi_pos.le (by linarith))
  change γ.plane _ = _
  rw [outputCapCoordinate_strip R L hp]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.cos_zero, mul_one]
    exact γ.plane_of_le _ (by linarith)
  · simp only [↓reduceIte, mul_one, Real.cos_pi, mul_neg, neg_neg]
    exact γ.plane_of_ge _ h1

/-- The output cap planes for the end planes of a transverse model `c`, with the reversed path from
`c.upperPlane` to `c.lowerPlane`: `c.planes (!b) s` at the cap point `(s, t_b)`, `s ≤ L`. -/
theorem outputCapPlanes_strip_model (c : StripTransverseModel V)
    (γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane) {L s : ℝ} (hs : s ≤ L)
    (b : Bool) (k : Fin 1) :
    outputCapPlanes R γ L k (R.strip 0 (-s, 1 - (if b then 1 else 0))) = c.planes (!b) s := by
  rw [outputCapPlanes_strip R γ hs b k]
  cases b <;> rfl

/-- **The output cap end carries the constant end planes**, with the sides exchanged. -/
theorem outputCapPlanes_end (c : StripTransverseModel V)
    (γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane) {L s : ℝ}
    (hL : 0 ≤ L) (hs : s ≤ 0) (b : Bool) :
    (outputCapEnd R).toFun (s, if b then 1 else 0) ∈ (outputCapDomain d hn).side 0 ∧
      outputCapPlanes R γ L 0 ((outputCapEnd R).toFun (s, if b then 1 else 0)) =
        c.planes (!b) s := by
  have hp : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    refine ⟨by simpa using hs, ?_⟩
    cases b <;> simp
  have hpC : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ closedStrip := hp.2
  refine ⟨mem_capSide_of_mem_surface ((outputCapEnd R).mapsTo_surface hp)
    ((outputCapEnd R).boundary _ hp (by cases b <;> simp)), ?_⟩
  rw [outputCapEnd_apply R hpC]
  exact outputCapPlanes_strip_model R c γ (by linarith) b 0

section Realization

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {δ : ℝ} {F : Fin (n + 1) → ℂ → Submodule ℝ V}

/-- **Realization of the output cap boundary condition.** On the overlap of the output cap with the
deep part of the polygon output end (`start < -s ≤ L`), the polygon boundary points are output cap
boundary points, and the output cap planes are the polygon's linearized boundary planes `F` read in
the source frame `C` of the end model. -/
theorem outputCapPlanes_trace {row : ℂ → (V × V × V) →L[ℝ] V}
    (m : EndFrameModel K R δ F 0 row)
    (γ : CapPath m.c.form m.c.complexStructure m.c.upperPlane m.c.lowerPlane) {L s : ℝ}
    (hstart : m.start < -s) (hsL : -s ≤ L) (b : Bool) :
    (PolygonData.endChart K 0).toFun (s, if b then 1 else 0) ∈ (outputCapDomain d hn).side 0 ∧
      ∀ v, (v ∈ F (m.side b) ((PolygonData.endChart K 0).toFun (s, if b then 1 else 0)) ↔
        m.C (s, if b then 1 else 0) v ∈
          outputCapPlanes R γ L 0 ((PolygonData.endChart K 0).toFun (s, if b then 1 else 0))) := by
  have hs0 : s ≤ 0 := by linarith [m.start_nonneg]
  have hq : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) := by
    refine ⟨by simpa using hs0, ?_⟩
    cases b <;> simp
  have hz : (PolygonData.endChart K 0).toFun (s, if b then 1 else 0) =
      R.strip 0 (s, if b then 1 else 0) := by
    rw [m.end_eq hq, R.chart_apply 0 hq.2]
  have hdepth : m.start < signedStripTailLength (decide ((0 : Fin (n + 1)) = 0))
      (s, if b then 1 else 0) := by
    simpa [signedStripTailLength] using hstart
  refine ⟨?_, fun v ↦ ?_⟩
  · have hside := m.side_mem b s hq
    have h : (PolygonData.endChart K 0).toFun (s, if b then 1 else 0) ∈ ⋃ j, d.side j :=
      mem_iUnion.2 ⟨_, hside⟩
    rw [DiscBoundaryExpansion.originalSides_partition] at h
    refine mem_capSide_of_mem_surface ⟨h.1.1, ?_⟩ h.2
    rintro ⟨j, hj⟩
    exact h.1.2 ⟨_, hj⟩
  · have hpt : R.strip 0 (s, if b then 1 else 0) =
        R.strip 0 (-(-s), 1 - (if (!b) then 1 else 0)) := by
      cases b <;> norm_num
    rw [hz, hpt, outputCapPlanes_strip_model R m.c γ hsL (!b) 0, Bool.not_not, ← hpt, ← hz]
    exact (m.trace b s hq hdepth v).symm

end Realization

end JainFirst.Unconditional.Polygon.Caps
