module

public import JainFirst.Native.StripAnalysis.ComplexWeak
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance

/-!
# Source coordinates at the two physical strip edges

At the upper edge use the real affine map z ↦ i - z. Both differential
directions change sign, yielding the same principal complex structure and
the negative of the original inhomogeneous term.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

/-- The real derivative of the source coordinates at the indicated edge. -/
@[expose] def stripBoundarySign (side : Bool) : ℝ :=
  if side then -1 else 1

/-- The transverse location of the indicated physical edge. -/
@[expose] def stripBoundaryTime (side : Bool) : ℝ :=
  if side then 1 else 0

/-- Use the lower half-cylinder coordinates at either physical edge. -/
@[expose] def stripBoundaryComplexMap (side : Bool) (z : ℂ) : ℂ :=
  (stripBoundarySign side : ℂ) * z + (stripBoundaryTime side : ℂ) * I

/-- The actual strip coordinates attached to a half-plane coordinate. -/
@[expose] def stripBoundaryPoint (side : Bool) (z : ℂ) : ℝ × ℝ :=
  ((stripBoundaryComplexMap side z).re, (stripBoundaryComplexMap side z).im)

theorem stripBoundaryPoint_formula (side : Bool) (z : ℂ) :
    stripBoundaryPoint side z =
      stripBoundarySign side • (z.re, z.im) + (0, stripBoundaryTime side) := by
  apply Prod.ext <;>
    simp [stripBoundaryPoint, stripBoundaryComplexMap, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]

theorem hasFDerivAt_stripBoundaryPoint (side : Bool) (z : ℂ) :
    HasFDerivAt (stripBoundaryPoint side)
      (stripBoundarySign side • Complex.equivRealProdCLM.toContinuousLinearMap) z := by
  have h := (Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt (x := z)).const_smul
    (stripBoundarySign side)
  have h' := h.add_const ((0, stripBoundaryTime side) : ℝ × ℝ)
  convert h' using 1
  funext w
  exact stripBoundaryPoint_formula side w

theorem contDiff_stripBoundaryComplexMap (side : Bool) : ContDiff ℝ ∞ (stripBoundaryComplexMap side) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

theorem contDiff_stripBoundaryPoint (side : Bool) : ContDiff ℝ ∞ (stripBoundaryPoint side) :=
  Complex.equivRealProdCLM.contDiff.comp (contDiff_stripBoundaryComplexMap side)

theorem stripBoundaryComplexMap_involutive (side : Bool) : Involutive (stripBoundaryComplexMap side) := by
  intro z
  cases side <;> simp [stripBoundaryComplexMap, stripBoundarySign, stripBoundaryTime]

theorem stripBoundaryPoint_ofReal (side : Bool) (s : ℝ) :
    stripBoundaryPoint side (s : ℂ) = (stripBoundarySign side * s, stripBoundaryTime side) := by
  rw [stripBoundaryPoint_formula]
  simp [Prod.smul_mk, smul_eq_mul]

theorem stripBoundaryPoint_closed (side : Bool) (z : ℂ) (h₀ : 0 ≤ z.im) (h₁ : z.im ≤ 1) :
    stripBoundaryPoint side z ∈ Floer.closedStrip := by
  rw [stripBoundaryPoint_formula]
  change 0 ≤ stripBoundarySign side * z.im + stripBoundaryTime side ∧
    stripBoundarySign side * z.im + stripBoundaryTime side ≤ 1
  cases side <;> simp [stripBoundarySign, stripBoundaryTime] <;> constructor <;> linarith

theorem stripBoundaryPoint_open (side : Bool) (z : ℂ) (h₀ : 0 < z.im) (h₁ : z.im < 1) :
    stripBoundaryPoint side z ∈ Floer.openStrip := by
  rw [stripBoundaryPoint_formula]
  change 0 < stripBoundarySign side * z.im + stripBoundaryTime side ∧
    stripBoundarySign side * z.im + stripBoundaryTime side < 1
  cases side <;> simp [stripBoundarySign, stripBoundaryTime] <;> constructor <;> linarith

theorem stripBoundaryComplexMap_mapsTo (side : Bool) :
    MapsTo (stripBoundaryComplexMap side) complexClosedStrip complexClosedStrip :=
  fun z hz ↦ stripBoundaryPoint_closed side z hz.1 hz.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} {u : ℂ → E} {J : ℂ → E → E →L[ℝ] E} {η : ℂ → E → E}

/-- The original weak equation in the physical source coordinates appropriate to
the selected edge, with the exact sign of the right-hand side. -/
theorem isWeakCauchyRiemannOn_stripBoundaryMap (side : Bool)
    (h : IsWeakCauchyRiemannOn p complexClosedStrip J η u) :
    IsWeakCauchyRiemannOn p complexClosedStrip (fun z ↦ J (stripBoundaryComplexMap side z))
      (fun z x ↦ stripBoundarySign side • η (stripBoundaryComplexMap side z) x)
      (fun z ↦ u (stripBoundaryComplexMap side z)) := by
  exact h.comp_real_mul_add (c := stripBoundarySign side)
    (by cases side <;> simp [stripBoundarySign])
    ((stripBoundaryTime side : ℂ) * I) (stripBoundaryComplexMap_mapsTo side)

end JainFirst.Native.StripAnalysis
