module

public import JainFirst.Unconditional.Polygon.Caps.InputCapData
public import JainFirst.Unconditional.Polygon.Caps.CapPath
public import JainFirst.Unconditional.Polygon.Capping.DeepReplacement
public import JainFirst.DiscBoundaryExpansionPartition
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# The Lagrangian boundary condition of the cap of an input end

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (the half-plane operator `D_{H,λ}` of
Lemma 11.11, boundary values `λ (ψ (s))` along `∂H`) and (11.39) (orientation operators for a pair of
end planes). The cap of the input end `i` of a polygon with end radii `R` lives on
`inputCapDomain d` (`D̄ \ {ζ₀}`, end `inputCapEnd R i` = `R.strip i` on `s ≤ 0`). Its boundary is the
whole circle minus `ζ₀`; in the half-plane coordinate `W` it is the real line, and the boundary
parameter

  `inputCapCoordinate R i L z = exp (π L) · (Re W(z) - c_i) / r_i`

is smooth on the cap surface, passes through `0` at the filled puncture `ζ_i`, and equals
`∓ exp (π (L - s))` on the side `t = 0` resp. `t = 1` of the extended chart `R.strip i (s, t)`.
For a cap path `γ` from `Λ₀` to `Λ₁` the cap planes are `γ.plane (inputCapCoordinate R i L z)`:

* `inputCapPlanes_isLagrangian`, `inputCapPlanes_isMaximalTotallyReal`: Lagrangian (hence
  maximal totally real) at every point;
* `inputCapFrame_contDiffAt`, `inputCapFrameInv_contDiffAt`: they are the images of `Λ₀` under a
  smooth `J`-linear invertible frame, smooth at every point of the cap surface, through `ζ_i`;
* `inputCapPlanes_strip`, `inputCapPlanes_end`: for `s ≤ L` (the cap end `s ≤ 0` and the neck up to
  depth `L`) they are the constant end planes `c.planes b s`;
* `inputCapPlanes_trace` (**realization**): on the overlap with the polygon end (`start < s ≤ L`)
  the cap condition is the polygon's linearized boundary condition `F` read in the source frame `C`
  of the end model: `v ∈ F (side b) (e q) ↔ C q v ∈ inputCapPlanes … (e q)`, and the polygon
  boundary points there are cap boundary points.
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

theorem stripExp_re (s t : ℝ) :
    (stripExp s t).re = -Real.exp (-Real.pi * s) * Real.cos (Real.pi * t) := by
  simp [stripExp, Floer.stripPoint, Complex.exp_re]

theorem stripExp_re_zero (s : ℝ) : (stripExp s 0).re = -Real.exp (-Real.pi * s) := by
  rw [stripExp_re]
  simp

theorem stripExp_re_one (s : ℝ) : (stripExp s 1).re = Real.exp (-Real.pi * s) := by
  rw [stripExp_re]
  simp

/-- Boundary points of a cap surface are on its single side. -/
theorem mem_capSide_of_mem_surface {θ : ℝ} {h₀ : 0 ≤ θ} {h₁ : θ < 2 * Real.pi} {z : ℂ}
    (hz : z ∈ (capDomain θ h₀ h₁).surface) (hb : z ∈ discBoundary) :
    z ∈ (capDomain θ h₀ h₁).side 0 := by
  have h : z ∈ ⋃ j, (capDomain θ h₀ h₁).side j := by
    rw [DiscBoundaryExpansion.originalSides_partition]
    exact ⟨hz, hb⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
  rwa [hj0] at hj

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- **The boundary parameter of the cap of end `i` at depth `L`.** -/
@[expose] def inputCapCoordinate (i : Fin (n + 1)) (L : ℝ) (z : ℂ) : ℝ :=
  Real.exp (Real.pi * L) * (((outputHalfPlaneCoordinate d z).re - R.center i) / R.radius i)

/-- The frame of the cap planes. -/
@[expose] def inputCapFrame (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (z : ℂ) :
    V →L[ℝ] V :=
  γ.frame (inputCapCoordinate R i L z)

/-- The inverse frame. -/
@[expose] def inputCapFrameInv (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (z : ℂ) :
    V →L[ℝ] V :=
  γ.frameInv (inputCapCoordinate R i L z)

/-- **The Lagrangian boundary condition of the cap of end `i`** (`Fin 1`: the single side). -/
@[expose] def inputCapPlanes (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) :
    Fin 1 → ℂ → Submodule ℝ V :=
  fun _ z ↦ γ.plane (inputCapCoordinate R i L z)

theorem inputCapPlanes_eq_map (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (k : Fin 1)
    (z : ℂ) : inputCapPlanes R γ i L k z = Λs.map (inputCapFrame R γ i L z : V →ₗ[ℝ] V) := rfl

theorem inputCapPlanes_isLagrangian (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (k : Fin 1)
    (z : ℂ) : Ω.IsLagrangian (inputCapPlanes R γ i L k z) :=
  γ.plane_isLagrangian _

theorem inputCapPlanes_isMaximalTotallyReal [FiniteDimensional ℝ V] (hJ : Ω.Compatible J)
    (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (k : Fin 1) (z : ℂ) :
    IsMaximalTotallyReal J.toLinearMap (inputCapPlanes R γ i L k z) :=
  (inputCapPlanes_isLagrangian R γ i L k z).isMaximalTotallyReal_of_compatible hJ

theorem inputCapFrame_inv (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (z : ℂ) (v : V) :
    inputCapFrameInv R γ i L z (inputCapFrame R γ i L z v) = v ∧
      inputCapFrame R γ i L z (inputCapFrameInv R γ i L z v) = v :=
  ⟨γ.inv_frame _ v, γ.frame_inv _ v⟩

theorem inputCapFrame_complexLinear (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) (z : ℂ)
    (v : V) : inputCapFrame R γ i L z (J v) = J (inputCapFrame R γ i L z v) :=
  γ.complexLinear _ v

theorem inputCapCoordinate_contDiffAt (i : Fin (n + 1)) (L : ℝ) {z : ℂ}
    (hz : z ∈ (inputCapDomain d).surface) : ContDiffAt ℝ ∞ (inputCapCoordinate R i L) z := by
  have hW : ContDiffAt ℝ ∞ (outputHalfPlaneCoordinate d) z := by
    have h := outputHalfPlaneCoordinate_contDiffAt (inputCapDomain d) hz
    have he : outputHalfPlaneCoordinate (inputCapDomain d) = outputHalfPlaneCoordinate d :=
      funext (outputHalfPlaneCoordinate_inputCapDomain (d := d))
    rwa [he] at h
  exact contDiffAt_const.mul
    (((reCLM.contDiff.contDiffAt.comp z hW).sub contDiffAt_const).div_const _)

/-- **The cap frame is smooth on the cap surface** (in particular through the filled puncture). -/
theorem inputCapFrame_contDiffAt (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) {z : ℂ}
    (hz : z ∈ (inputCapDomain d).surface) : ContDiffAt ℝ ∞ (inputCapFrame R γ i L) z :=
  γ.smooth.contDiffAt.comp z (inputCapCoordinate_contDiffAt R i L hz)

theorem inputCapFrameInv_contDiffAt (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L : ℝ) {z : ℂ}
    (hz : z ∈ (inputCapDomain d).surface) : ContDiffAt ℝ ∞ (inputCapFrameInv R γ i L) z :=
  γ.smoothInv.contDiffAt.comp z (inputCapCoordinate_contDiffAt R i L hz)

/-- The boundary parameter on the extended chart. -/
theorem inputCapCoordinate_strip (i : Fin (n + 1)) (L : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    inputCapCoordinate R i L (R.strip i p) =
      -Real.exp (Real.pi * (L - p.1)) * Real.cos (Real.pi * p.2) := by
  rw [inputCapCoordinate, R.strip_coordinate i hp]
  have hr := (R.radius_pos i).ne'
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_sub_cancel_left]
  rw [stripExp_re, show Real.pi * (L - p.1) = Real.pi * L + -Real.pi * p.1 by ring, Real.exp_add]
  field_simp

/-- **Constancy on the cap end and the neck**: for `s ≤ L` the cap planes are the end planes. -/
theorem inputCapPlanes_strip (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) {L s : ℝ} (hs : s ≤ L)
    (b : Bool) (k : Fin 1) :
    inputCapPlanes R γ i L k (R.strip i (s, if b then 1 else 0)) = if b then Λe else Λs := by
  have hp : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ closedStrip := by
    cases b <;> simp [closedStrip]
  have h1 : 1 ≤ Real.exp (Real.pi * (L - s)) :=
    Real.one_le_exp_iff.2 (mul_nonneg Real.pi_pos.le (by linarith))
  change γ.plane _ = _
  rw [inputCapCoordinate_strip R i L hp]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.cos_zero, mul_one]
    exact γ.plane_of_le _ (by linarith)
  · simp only [↓reduceIte, mul_one, Real.cos_pi, mul_neg, neg_neg]
    exact γ.plane_of_ge _ h1

section Model

/-- The cap planes for the end planes of a transverse model `c`: `c.planes b s` for `s ≤ L`. -/
theorem inputCapPlanes_strip_model (c : StripTransverseModel V)
    (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane) (i : Fin (n + 1)) {L s : ℝ}
    (hs : s ≤ L) (b : Bool) (k : Fin 1) :
    inputCapPlanes R γ i L k (R.strip i (s, if b then 1 else 0)) = c.planes b s := by
  rw [inputCapPlanes_strip R γ i hs b k]
  cases b <;> rfl

/-- **The cap end carries the constant end planes**: the boundary points of the cap end are on
the cap side, where the cap planes are `c.planes b s`. -/
theorem inputCapPlanes_end (c : StripTransverseModel V)
    (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane) (i : Fin (n + 1)) {L s : ℝ}
    (hL : 0 ≤ L) (hs : s ≤ 0) (b : Bool) :
    (inputCapEnd R i).toFun (s, if b then 1 else 0) ∈ (inputCapDomain d).side 0 ∧
      inputCapPlanes R γ i L 0 ((inputCapEnd R i).toFun (s, if b then 1 else 0)) = c.planes b s := by
  have hp : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    refine ⟨by simpa using hs, ?_⟩
    cases b <;> simp
  have hpC : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ closedStrip := hp.2
  refine ⟨mem_capSide_of_mem_surface ((inputCapEnd R i).mapsTo_surface hp)
    ((inputCapEnd R i).boundary _ hp (by cases b <;> simp)), ?_⟩
  rw [inputCapEnd_apply R i hpC]
  exact inputCapPlanes_strip_model R c γ i (by linarith) b 0

end Model

section Realization

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [FiniteDimensional ℝ V]
  {K : Perturbation (form := form) d} {δ : ℝ} {F : Fin (n + 1) → ℂ → Submodule ℝ V}

/-- **Realization of the input cap boundary condition.** On the overlap of the cap with the deep
part of the polygon end `i ≠ 0` (`start < s ≤ L`), the polygon boundary points are cap boundary
points, and the cap planes are the polygon's linearized boundary planes `F` read in the source
frame `C` of the end model. -/
theorem inputCapPlanes_trace {i : Fin (n + 1)} {row : ℂ → (V × V × V) →L[ℝ] V}
    (m : EndFrameModel K R δ F i row) (hi : i ≠ 0)
    (γ : CapPath m.c.form m.c.complexStructure m.c.lowerPlane m.c.upperPlane) {L s : ℝ}
    (hstart : m.start < s) (hsL : s ≤ L) (b : Bool) :
    (PolygonData.endChart K i).toFun (s, if b then 1 else 0) ∈ (inputCapDomain d).side 0 ∧
      ∀ v, (v ∈ F (m.side b) ((PolygonData.endChart K i).toFun (s, if b then 1 else 0)) ↔
        m.C (s, if b then 1 else 0) v ∈
          inputCapPlanes R γ i L 0 ((PolygonData.endChart K i).toFun (s, if b then 1 else 0))) := by
  have hs0 : 0 ≤ s := m.start_nonneg.trans hstart.le
  have hq : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ endHalfStrip (decide (i = 0)) := by
    refine ⟨by simpa [hi] using hs0, ?_⟩
    cases b <;> simp
  have hz : (PolygonData.endChart K i).toFun (s, if b then 1 else 0) =
      R.strip i (s, if b then 1 else 0) := by
    rw [m.end_eq hq, R.chart_apply i hq.2]
  have hdepth : m.start < signedStripTailLength (decide (i = 0)) (s, if b then 1 else 0) := by
    simpa [signedStripTailLength, hi] using hstart
  refine ⟨?_, fun v ↦ ?_⟩
  · have hside := m.side_mem b s hq
    have hsurf : (PolygonData.endChart K i).toFun (s, if b then 1 else 0) ∈ d.surface := by
      have h : (PolygonData.endChart K i).toFun (s, if b then 1 else 0) ∈
          ⋃ j, d.side j := mem_iUnion.2 ⟨_, hside⟩
      rw [DiscBoundaryExpansion.originalSides_partition] at h
      exact h.1
    have hbd : (PolygonData.endChart K i).toFun (s, if b then 1 else 0) ∈ discBoundary := by
      have h : (PolygonData.endChart K i).toFun (s, if b then 1 else 0) ∈
          ⋃ j, d.side j := mem_iUnion.2 ⟨_, hside⟩
      rw [DiscBoundaryExpansion.originalSides_partition] at h
      exact h.2
    refine mem_capSide_of_mem_surface ⟨hsurf.1, ?_⟩ hbd
    rintro ⟨j, hj⟩
    exact hsurf.2 ⟨0, hj⟩
  · rw [hz, inputCapPlanes_strip_model R m.c γ i hsL b 0, ← hz]
    exact (m.trace b s hq hdepth v).symm

end Realization

end JainFirst.Unconditional.Polygon.Caps
