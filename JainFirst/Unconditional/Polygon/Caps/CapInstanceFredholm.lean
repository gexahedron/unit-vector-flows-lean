module

public import JainFirst.Unconditional.Polygon.Caps.CapRefinement
public import JainFirst.Unconditional.Polygon.Caps.CapEndInverse
public import JainFirst.Unconditional.Polygon.Caps.CapSpaces

/-!
# The input and output cap operators are Fredholm (Seidel §11g, (8.15)–(8.18))

For an affine polygon end `R : AffineEndRadii d hn`, a transverse end model `c` and a cap path:

* `inputCapDisplacement R i`, `outputCapDisplacement R`: the displacements reading the cap ends
  (`(W − c_i)/r_i` with `W` the output half-plane coordinate; `R.output · outputCapCoord`), hence the
  end inverses of `inputCapEnd R i`, `outputCapEnd R`;
* `capPerturbation K₀ a`: a polygon datum on the cap domain whose end chart is the cap end (only the
  end chart is used by the analysis);
* `StripTransverseModel.swap`: the end model of the output cap (planes exchanged, since its strip
  coordinates are reflected);
* **`inputCapOperator_isFredholm`**: the cap operator `capOperator` on `inputCapW R γ i L δ` is Fredholm
  whenever the constant strip operator of `c` is invertible at `δ`;
* **`outputCapOperator_isFredholm`**: the same for the output cap and the swapped model.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Real Topology ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- **The input cap displacement** `(W − c_i) / r_i`. -/
@[expose] def inputCapDisplacement (i : Fin (n + 1)) : CapDisplacement (inputCapEnd R i) where
  toFun z := (outputHalfPlaneCoordinate (inputCapDomain d) z - (R.center i : ℂ)) / (R.radius i : ℂ)
  smooth z hz := ((outputHalfPlaneCoordinate_contDiffAt _ hz).sub contDiffAt_const).div_const _
  im_nonneg z hz := by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg (outputHalfPlaneCoordinate_im_nonneg _ hz) (R.radius_pos i).le
  injOn z₁ h₁ z₂ h₂ h := by
    have hr : (R.radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (R.radius_pos i).ne'
    have hW : outputHalfPlaneCoordinate (inputCapDomain d) z₁ =
        outputHalfPlaneCoordinate (inputCapDomain d) z₂ := by
      have := (div_left_inj₀ hr).1 h
      simpa using this
    rw [← fromOutputHalfPlane_left _ h₁, hW, fromOutputHalfPlane_left _ h₂]
  on_end q hq := by
    have hr : (R.radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (R.radius_pos i).ne'
    rw [inputCapEnd_apply R i hq.2, inputCapCoord_strip R i hq.2]
    field_simp
    ring

theorem output_pos : 0 < R.output := by
  have h := R.radius_pos 0
  rwa [radius_zero] at h

/-- The output cap coordinate is injective on the output cap surface. -/
theorem outputCapCoord_injOn : InjOn (outputCapCoord d hn) (outputCapDomain d hn).surface := by
  intro z₁ h₁ z₂ h₂ h
  set v₁ := (outputFrame d).toFun z₁
  set v₂ := (outputFrame d).toFun z₂
  set c₀ : ℂ := (affineOutputAnchor d hn : ℂ)
  set w := outputCapCoord d hn z₁
  have hD₁ := outputCapDenominator_ne_zero d hn (ne_firstInput_of_mem h₁)
  have hD₂ := outputCapDenominator_ne_zero d hn (ne_firstInput_of_mem h₂)
  have hw₁ : w * (Complex.I * (1 + v₁) - c₀ * (1 - v₁)) = -(1 - v₁) := by
    change outputCapCoord d hn z₁ * outputCapDenominator d hn z₁ = _
    rw [outputCapCoord, div_mul_cancel₀ _ hD₁]
  have hw₂ : w * (Complex.I * (1 + v₂) - c₀ * (1 - v₂)) = -(1 - v₂) := by
    rw [show w = outputCapCoord d hn z₂ from h]
    change outputCapCoord d hn z₂ * outputCapDenominator d hn z₂ = _
    rw [outputCapCoord, div_mul_cancel₀ _ hD₂]
  have key : (v₁ - v₂) * (w * (Complex.I + c₀) - 1) = 0 := by linear_combination hw₁ - hw₂
  have hv : v₁ = v₂ := by
    rcases mul_eq_zero.1 key with h0 | h0
    · exact sub_eq_zero.1 h0
    · have h3 : w * Complex.I - w * c₀ = -1 := by linear_combination hw₁ - v₁ * h0
      have h4 : w * (2 * Complex.I) = 0 := by linear_combination h3 + h0
      have hw0 : w = 0 := by
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · exact absurd h5 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      rw [hw0] at h0
      norm_num at h0
  rw [← (outputFrame d).inverse.1 h₁.1, ← (outputFrame d).inverse.1 h₂.1]
  exact congrArg _ hv

/-- **The output cap displacement** `R.output · outputCapCoord`. -/
@[expose] def outputCapDisplacement : CapDisplacement (outputCapEnd R) where
  toFun z := (R.output : ℂ) * outputCapCoord d hn z
  smooth z hz := contDiffAt_const.mul (outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz))
  im_nonneg z hz := by
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (output_pos R).le (outputCapCoord_im_nonneg d hn hz.1)
  injOn z₁ h₁ z₂ h₂ h :=
    outputCapCoord_injOn h₁ h₂
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (output_pos R).ne') h)
  on_end q hq := by
    rw [outputCapEnd_apply R hq.2, outputCapCoord_strip R hq.2, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (output_pos R).ne'), one_mul]

section Fredholm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A polygon datum on a once-punctured domain with a prescribed end chart (the analysis reads only
the end chart). -/
@[expose] def capPerturbation {dc : Domain 0} (K₀ : Perturbation (form := form) dc)
    (a : StripLikeEnd dc 0) : Perturbation (form := form) dc :=
  { K₀ with
    endChart := Fin.cases a (fun k ↦ Fin.elim0 k)
    separatedEnds := fun i j hij ↦
      (hij (by rw [fin_one_eq_zero' i, fin_one_eq_zero' j])).elim }

omit [NormedSpace ℝ V] in
theorem capPerturbation_endChart {dc : Domain 0} (K₀ : Perturbation (form := form) dc)
    (a : StripLikeEnd dc 0) : (capPerturbation K₀ a).endChart 0 = a := rfl

/-- The end model with exchanged planes (the output cap reads its end in reflected coordinates). -/
@[expose] def swapModel (c : StripTransverseModel V) : StripTransverseModel V where
  form := c.form
  complexStructure := c.complexStructure
  lowerPlane := c.upperPlane
  upperPlane := c.lowerPlane
  compatible := c.compatible
  lowerLagrangian := c.upperLagrangian
  upperLagrangian := c.lowerLagrangian
  transverse := c.transverse.symm

theorem swapModel_planes (c : StripTransverseModel V) (b : Bool) (s : ℝ) :
    (swapModel c).planes b s = c.planes (!b) s := by
  cases b <;> rfl

theorem span_range_coe_basis {ι : Type} {P : Submodule ℝ V} (b : Module.Basis ι ℝ P) :
    Submodule.span ℝ (range fun k ↦ (b k : V)) = P := by
  rw [show (range fun k ↦ (b k : V)) = P.subtype '' range b by rw [← Set.range_comp]; rfl,
    Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem span_range_frame_basis {ι : Type} {P : Submodule ℝ V} (b : Module.Basis ι ℝ P)
    (T : V →L[ℝ] V) :
    Submodule.span ℝ (range fun k ↦ T (b k : V)) = P.map (T : V →ₗ[ℝ] V) := by
  rw [show (range fun k ↦ T (b k : V)) = (T : V →ₗ[ℝ] V) '' range fun k ↦ (b k : V) by
      rw [← Set.range_comp]; rfl,
    Submodule.span_image, span_range_coe_basis]

variable [FiniteDimensional ℝ V]

/-- **The input cap operator is Fredholm** (Seidel §11g): for every input cap path, every depth
`L ≥ 0` and every weight `δ ≥ 0` at which the constant strip operator of the end model is invertible. -/
theorem inputCapOperator_isFredholm (K₀ : Perturbation (form := form) (inputCapDomain d))
    (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane)
    (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) :
    (capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L)
      (c.principal 0)).IsFredholm := by
  let K := capPerturbation K₀ (inputCapEnd R i)
  let A := inputCapDisplacement R i
  let G : EndInverse (K.endChart 0) := A.endInverse
  have hS := inputCapSobolevData_valid R i hL δ
  have hC : CylindricalOnEnds K (inputCapSobolevData R i L δ) δ := by
    intro j z hz
    have hj := fin_one_eq_zero' j
    subst hj
    exact inputCapSobolevData_cylindrical R i hL δ (by simpa using hz)
  obtain ⟨d', η, Cη, O, Kb, h, hη, hηC, hη0, hO, hηO, hOd', hKb, hKbd, hKbO, hDeep⟩ :=
    exists_capRefinementData K G hS (fun q hq ↦ A.endInverse_end hq) (inputCapPlanes R γ i L)
  let b := Module.finBasis ℝ c.lowerPlane
  refine capOperator_isFredholm_of_data K G hS (inputCapSobolevData_second R i L δ) hδ hC c hInv
    (fun bb s hs ↦ (inputCapPlanes_end R c γ i hL (by simpa using hs.1) bb).1)
    (fun bb s hs v ↦ by
      change v ∈ c.planes bb s ↔
        v ∈ inputCapPlanes R γ i L 0 ((inputCapEnd R i).toFun (s, if bb then 1 else 0))
      rw [(inputCapPlanes_end R c γ i hL (by simpa using hs.1) bb).2])
    (fun z _ ↦ inputCapPlanes_isLagrangian R γ i L 0 z)
    (fun k z ↦ inputCapFrame R γ i L z (b k : V))
    (fun k z hz ↦ ((inputCapFrame_contDiffAt R γ i L hz).clm_apply contDiffAt_const).contDiffWithinAt)
    (fun z _ ↦ by rw [span_range_frame_basis, inputCapPlanes_eq_map])
    h hη hηC hη0 hO hηO hOd' hKb hKbd hKbO (fun z hz hlt ↦ hDeep z hz hlt)

/-- **The output cap operator is Fredholm** (Seidel §11g): for every reversed cap path, every depth
`L ≥ 0` and every weight `δ ≥ 0` at which the constant strip operator of the SWAPPED end model is
invertible (the output cap reads its end in reflected strip coordinates). -/
theorem outputCapOperator_isFredholm (K₀ : Perturbation (form := form) (outputCapDomain d hn))
    (c : StripTransverseModel V) (γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane)
    {L : ℝ} (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hInv : (stripConstantPrincipal (c.principal 0) δ (swapModel c).planes 4).IsInvertible) :
    (capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L)
      (c.principal 0)).IsFredholm := by
  let K := capPerturbation K₀ (outputCapEnd R)
  let A := outputCapDisplacement R
  let G : EndInverse (K.endChart 0) := A.endInverse
  have hS := outputCapSobolevData_valid R hL δ
  have hC : CylindricalOnEnds K (outputCapSobolevData R L δ) δ := by
    intro j z hz
    have hj := fin_one_eq_zero' j
    subst hj
    exact outputCapSobolevData_cylindrical R hL δ (by simpa using hz)
  obtain ⟨d', η, Cη, O, Kb, h, hη, hηC, hη0, hO, hηO, hOd', hKb, hKbd, hKbO, hDeep⟩ :=
    exists_capRefinementData K G hS (fun q hq ↦ A.endInverse_end hq) (outputCapPlanes R γ L)
  let b := Module.finBasis ℝ c.upperPlane
  exact capOperator_isFredholm_of_data (c := swapModel c) K G hS (outputCapSobolevData_second R L δ)
    hδ hC hInv
    (fun bb s hs ↦ (outputCapPlanes_end R c γ hL (by simpa using hs.1) bb).1)
    (fun bb s hs v ↦ by
      change v ∈ (swapModel c).planes bb s ↔
        v ∈ outputCapPlanes R γ L 0 ((outputCapEnd R).toFun (s, if bb then 1 else 0))
      rw [(outputCapPlanes_end R c γ hL (by simpa using hs.1) bb).2, swapModel_planes])
    (fun z _ ↦ outputCapPlanes_isLagrangian R γ L 0 z)
    (fun k z ↦ outputCapFrame R γ L z (b k : V))
    (fun k z hz ↦ ((outputCapFrame_contDiffAt R γ L hz).clm_apply contDiffAt_const).contDiffWithinAt)
    (fun z _ ↦ by rw [span_range_frame_basis, outputCapPlanes_eq_map])
    h hη hηC hη0 hO hηO hOd' hKb hKbd hKbO (fun z hz hlt ↦ hDeep z hz hlt)

end Fredholm

end JainFirst.Unconditional.Polygon.Caps
