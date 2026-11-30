module

public import JainFirst.Unconditional.Polygon.Torus.ScalarLiouville
public import JainFirst.StripLpDuality
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-!
# Surjectivity of a strip operator from holomorphic frames (gate2-torus, Theorem A)

A weak pairing argument for the literal growing-weight `W¹⁴` strip operators. Let
`D = stripJetOperator δ Π 4 M` (or any continuous operator on `StripW1p δ Π 4` with values in
`L⁴(V)`, `V` finite dimensional) be Fredholm. A *holomorphic frame* of `D` is a pair of fields
`σ τ : Point → V` such that every complex test field `c` (smooth on the closed strip, compact
support, boundary values on two prescribed real lines) produces a range element

`D x = e^{δ|s|} (Re(∂̄c) σ + Im(∂̄c) τ)`,  `∂̄c = ∂ₛc + i∂ₜc`.

Two kinds are used:
* *decaying* frames (both lines real), with `‖σ‖ + ‖τ‖ ≤ C e^{-κ|s|}` for some `κ > δ`: for a
  nonconstant dart factor of a torus strip, `σ`, `τ` are the read `∂ₛu_d` and `J₀∂ₛu_d`;
* *angled* frames (lower line real, upper line `span{e^{-iθ}}`, `δ` inside the modal gap of `θ`),
  with bounded `σ`, `τ`: for a constant dart factor.

**Theorem A** (`surjective_of_frames`): if every covector annihilating all frame vectors at
almost every point vanishes, `D` is onto. Proof: an `L^{4/3}` covector field `η` annihilating the
range pairs with each frame to a complex field annihilating a flat scalar operator; for a decaying
frame `e^{as + δ|s|}(η σ + i η τ)` annihilates `∂ₛ + i∂ₜ + a` at weight `0`
(`eq_zero_of_annihilates_scalarStripOperator_const`), for an angled frame `η σ + i η τ` annihilates
the invertible constant angled operator (`eq_zero_of_annihilates_scalarStripAngled_const`); hence
`η` vanishes on all frame vectors, hence everywhere, and the closed range is everything.
No regularity of `η`, no asymptotic analysis and no index comparison is used.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal RealInnerProductSpace Topology ComplexConjugate

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ pDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (pDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The flat Cauchy–Riemann derivative `∂ₛc + i∂ₜc`, read on the closed strip. -/
@[expose] def stripDbar (c : Point → ℂ) (z : Point) : ℂ :=
  fderivWithin ℝ c Floer.closedStrip z (1, 0) + I * fderivWithin ℝ c Floer.closedStrip z (0, 1)

/-- The field `Re(w) σ + Im(w) τ` of a complex function in a real frame. -/
@[expose] def frameField (σ τ : Point → V) (w : Point → ℂ) (z : Point) : V :=
  (w z).re • σ z + (w z).im • τ z

/-- Complex test fields: smooth on the closed strip, compactly supported, boundary values on the
real lines `L₀` (at `t = 0`) and `L₁` (at `t = 1`). -/
@[expose] def StripTest (L₀ L₁ : Submodule ℝ ℂ) (c : Point → ℂ) : Prop :=
  ContDiffOn ℝ ∞ c Floer.closedStrip ∧ HasCompactSupport c ∧ ∀ s, c (s, 0) ∈ L₀ ∧ c (s, 1) ∈ L₁

/-- Every test field produces the range element `e^{δ|s|}(Re(∂̄c)σ + Im(∂̄c)τ)`. -/
@[expose] def FrameRealized {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ V}
    (D : StripW1p δ planes 4 →L[ℝ] StripLp (E := V) 4) (L₀ L₁ : Submodule ℝ ℂ)
    (σ τ : Point → V) : Prop :=
  ∀ c, StripTest L₀ L₁ c → ∃ x : StripW1p δ planes 4,
    (D x : Point → V) =ᵐ[μStrip] fun z ↦ Real.exp (δ * |z.1|) • frameField σ τ (stripDbar c) z

/-- A decaying holomorphic frame (real lines on both edges, decay faster than the weight). -/
structure DecayingFrame {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ V}
    (D : StripW1p δ planes 4 →L[ℝ] StripLp (E := V) 4) where
  /-- First frame field. -/
  σ : Point → V
  /-- Second frame field. -/
  τ : Point → V
  measurable_σ : AEStronglyMeasurable σ μStrip
  measurable_τ : AEStronglyMeasurable τ μStrip
  /-- Decay rate. -/
  rate : ℝ
  /-- Decay constant. -/
  const : ℝ
  weight_lt_rate : δ < rate
  bound : ∀ᵐ z ∂μStrip, ‖σ z‖ + ‖τ z‖ ≤ const * Real.exp (-rate * |z.1|)
  realized : FrameRealized D scalarStripRealLine scalarStripRealLine σ τ

/-- An angled holomorphic frame (lower line real, upper line `span{e^{-iθ}}`, weight in the
modal gap of `θ`, bounded fields). -/
structure AngledFrame {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ V}
    (D : StripW1p δ planes 4 →L[ℝ] StripLp (E := V) 4) where
  /-- First frame field. -/
  σ : Point → V
  /-- Second frame field. -/
  τ : Point → V
  measurable_σ : AEStronglyMeasurable σ μStrip
  measurable_τ : AEStronglyMeasurable τ μStrip
  /-- The constant angle `θ` of the upper line. -/
  angle : ℝ
  gap : ∀ k : ℤ, δ < |scalarStripModeRate k + angle|
  /-- Bound of the fields. -/
  const : ℝ
  bound : ∀ᵐ z ∂μStrip, ‖σ z‖ + ‖τ z‖ ≤ const
  realized : FrameRealized D scalarStripRealLine
    (Submodule.span ℝ {scalarStripAngleVector angle}) σ τ

/-! ### Calculus on the strip -/

private theorem closedStrip_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

private theorem openStrip_ae : ∀ᵐ z ∂μStrip, z ∈ Floer.openStrip :=
  ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- `∂̄(e^{as} ξ) = e^{as}(∂̄ξ + aξ)` in the open strip. -/
theorem stripDbar_expMul {a : ℝ} {ξ : Point → ℂ} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    stripDbar (fun w ↦ ((Real.exp (a * w.1) : ℝ) : ℂ) * ξ w) z =
      ((Real.exp (a * z.1) : ℝ) : ℂ) * (stripDbar ξ z + (a : ℂ) * ξ z) := by
  have hN := closedStrip_mem_nhds hz
  have hξd : DifferentiableAt ℝ ξ z :=
    ((hξ.differentiableOn (by simp)) z (Ioo_subset_Icc_self hz)).differentiableAt hN
  let L : Point →L[ℝ] ℝ := (Real.exp (a * z.1) * a) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hE₀ : HasFDerivAt (fun w : Point ↦ Real.exp (a * w.1)) L z := by
    have h1 : HasFDerivAt (fun w : Point ↦ a * w.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      simpa using (hasFDerivAt_fst (p := z)).const_mul a
    have h2 := h1.exp
    simpa only [L, smul_smul] using h2
  have hE : HasFDerivAt (fun w : Point ↦ ((Real.exp (a * w.1) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp L) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hE₀
  have hfd : HasFDerivAt (fun w : Point ↦ ((Real.exp (a * w.1) : ℝ) : ℂ) * ξ w)
      (((Real.exp (a * z.1) : ℝ) : ℂ) • fderiv ℝ ξ z + ξ z • (Complex.ofRealCLM.comp L)) z :=
    hE.mul hξd.hasFDerivAt
  unfold stripDbar
  rw [fderivWithin_of_mem_nhds hN, fderivWithin_of_mem_nhds hN, hfd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', L, smul_eq_mul,
    Complex.ofRealCLM_apply, mul_zero, mul_one, Complex.ofReal_zero, Complex.ofReal_mul]
  ring

/-- The real inner product of complex numbers in coordinates. -/
private theorem complex_real_inner (w v : ℂ) : ⟪w, v⟫ = w.re * v.re + w.im * v.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The complex field of a covector field on a frame. -/
private theorem pairing_frameField (ℓ : V →L[ℝ] ℝ) (σ τ : V) (w : ℂ) :
    ℓ (w.re • σ + w.im • τ) = ⟪(ℓ σ : ℂ) + (ℓ τ : ℂ) * I, w⟫ := by
  rw [complex_real_inner, map_add, map_smul, map_smul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, I_re, I_im,
    Complex.add_im, Complex.mul_im, smul_eq_mul]
  ring

/-! ### The two frame lemmas -/

/-- The complex pairing field of a covector field with a frame. -/
private def framePairing (η : Point → V →L[ℝ] ℝ) (σ τ : Point → V) (z : Point) : ℂ :=
  (η z (σ z) : ℂ) + (η z (τ z) : ℂ) * I

private theorem aestronglyMeasurable_framePairing {η : Point → V →L[ℝ] ℝ}
    (hη : AEStronglyMeasurable η μStrip) {σ τ : Point → V}
    (hσ : AEStronglyMeasurable σ μStrip) (hτ : AEStronglyMeasurable τ μStrip) :
    AEStronglyMeasurable (framePairing η σ τ) μStrip := by
  have h₁ := (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hη hσ
  have h₂ := (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hη hτ
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h₁).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable h₂).mul aestronglyMeasurable_const)

private theorem norm_framePairing_le (η : Point → V →L[ℝ] ℝ) (σ τ : Point → V) (z : Point) :
    ‖framePairing η σ τ z‖ ≤ ‖η z‖ * (‖σ z‖ + ‖τ z‖) := by
  unfold framePairing
  calc ‖(η z (σ z) : ℂ) + (η z (τ z) : ℂ) * I‖
      ≤ ‖(η z (σ z) : ℂ)‖ + ‖(η z (τ z) : ℂ) * I‖ := norm_add_le _ _
    _ = ‖η z (σ z)‖ + ‖η z (τ z)‖ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    _ ≤ ‖η z‖ * ‖σ z‖ + ‖η z‖ * ‖τ z‖ :=
        add_le_add ((η z).le_opNorm _) ((η z).le_opNorm _)
    _ = _ := by ring

private theorem framePairing_eq_zero {η : Point → V →L[ℝ] ℝ} {σ τ : Point → V} {z : Point}
    (h : framePairing η σ τ z = 0) : η z (σ z) = 0 ∧ η z (τ z) = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [framePairing, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    I_re, I_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  constructor <;> linarith

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ V}
  {D : StripW1p δ planes 4 →L[ℝ] StripLp (E := V) 4}

/-- **Decaying frames.** An `L^{4/3}` covector field annihilating the range vanishes on a decaying
frame almost everywhere. -/
theorem ae_eq_zero_on_decayingFrame (F : DecayingFrame D) (η : Point → V →L[ℝ] ℝ)
    (hη : MemLp η pDual μStrip) (hAnn : ∀ x, ∫ z, η z (D x z) ∂μStrip = 0) :
    ∀ᵐ z ∂μStrip, η z (F.σ z) = 0 ∧ η z (F.τ z) = 0 := by
  let a : ℝ := min (F.rate - δ) (Real.pi / 2)
  have ha : 0 < a := lt_min (by linarith [F.weight_lt_rate]) (by linarith [Real.pi_pos])
  have haπ : a < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have haκ : a ≤ F.rate - δ := min_le_left _ _
  let e (z : Point) : ℝ := Real.exp (a * z.1 + δ * |z.1|)
  let g (z : Point) : ℂ := (e z : ℂ) * framePairing η F.σ F.τ z
  have hgm : AEStronglyMeasurable g μStrip :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_abs.comp continuous_fst))).rexp).aestronglyMeasurable.mul
      (aestronglyMeasurable_framePairing hη.aestronglyMeasurable F.measurable_σ F.measurable_τ)
  have hbound : ∀ᵐ z ∂μStrip, ‖g z‖ ≤ ‖|F.const| * ‖η z‖‖ := by
    filter_upwards [F.bound] with z hz
    have hexp : e z * Real.exp (-F.rate * |z.1|) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have h1 : a * z.1 ≤ a * |z.1| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
      have h2 : a * |z.1| ≤ (F.rate - δ) * |z.1| := mul_le_mul_of_nonneg_right haκ (abs_nonneg _)
      nlinarith
    have hσ : ‖F.σ z‖ + ‖F.τ z‖ ≤ |F.const| * Real.exp (-F.rate * |z.1|) :=
      hz.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    calc ‖g z‖ = e z * ‖framePairing η F.σ F.τ z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ e z * (‖η z‖ * (|F.const| * Real.exp (-F.rate * |z.1|))) :=
          mul_le_mul_of_nonneg_left ((norm_framePairing_le η F.σ F.τ z).trans
            (mul_le_mul_of_nonneg_left hσ (norm_nonneg _))) (Real.exp_pos _).le
      _ = (e z * Real.exp (-F.rate * |z.1|)) * (|F.const| * ‖η z‖) := by ring
      _ ≤ 1 * (|F.const| * ‖η z‖) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = |F.const| * ‖η z‖ := one_mul _
  have hg : MemLp g pDual μStrip := (hη.norm.const_mul |F.const|).of_le hgm hbound
  let G := hg.toLp g
  have hG : (G : Point → ℂ) =ᵐ[μStrip] g := hg.coeFn_toLp
  let q := BoundedContinuousFunction.const ℝ a
  have hAnnG : ∀ x : StripW1p 0 scalarStripRealPlanes 4,
      (∫ z, ⟪G z, scalarStripOperator q 0 4 x z⟫ ∂μStrip) = 0 := by
    intro x
    rw [← scalarStripDualPair_apply]
    change ((scalarStripDualPair G).comp (scalarStripOperator q 0 4)) x = 0
    refine eq_zero_of_stripCore _ (fun v hv ↦ ?_) x
    have hv' := hv
    obtain ⟨ξ, hξ, hξC, hξb, hvξ⟩ := hv
    let c : Point → ℂ := fun w ↦ ((Real.exp (a * w.1) : ℝ) : ℂ) * ξ w
    have hc : StripTest scalarStripRealLine scalarStripRealLine c := by
      refine ⟨?_, hξC.mul_left, fun s ↦ ⟨?_, ?_⟩⟩
      · exact (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).contDiffOn.mul hξ
      · have h0 := mem_scalarStripRealLine.mp (hξb s).1
        rw [mem_scalarStripRealLine]
        simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h0,
          mul_zero]
      · have h1 := mem_scalarStripRealLine.mp (hξb s).2
        rw [mem_scalarStripRealLine]
        simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h1,
          mul_zero]
    obtain ⟨y, hy⟩ := F.realized c hc
    change scalarStripDualPair G (scalarStripOperator q 0 4 _) = 0
    rw [scalarStripDualPair_apply]
    refine Eq.trans ?_ (hAnn y)
    apply integral_congr_ae
    filter_upwards [hG, hy, hvξ, scalarStripOperator_ae q 0 4
      ⟨v, Submodule.le_topologicalClosure _ (Submodule.subset_span hv')⟩,
      openStrip_ae] with z hGz hyz hvz hopz hz
    rw [hopz, hyz, hGz]
    rw [hvz]
    simp only [stripJet, zero_mul, Real.exp_zero, one_smul]
    rw [map_smul, frameField, stripDbar_expMul hξ hz, pairing_frameField]
    simp only [g, q, BoundedContinuousFunction.const_apply, framePairing, complex_real_inner,
      e, stripDbar, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, I_re, I_im, Complex.real_smul, smul_eq_mul, Real.exp_add]
    ring
  have hG0 := eq_zero_of_annihilates_scalarStripOperator_const ha haπ G hAnnG
  filter_upwards [hG, Lp.coeFn_zero ℂ pDual μStrip] with z hGz h0
  rw [hG0, h0] at hGz
  have hgz : (e z : ℂ) * framePairing η F.σ F.τ z = 0 := hGz.symm
  exact framePairing_eq_zero ((mul_eq_zero.mp hgz).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))

/-- **Angled frames.** An `L^{4/3}` covector field annihilating the range vanishes on an angled
frame almost everywhere. -/
theorem ae_eq_zero_on_angledFrame (hδ : 0 ≤ δ) (A : AngledFrame D) (η : Point → V →L[ℝ] ℝ)
    (hη : MemLp η pDual μStrip) (hAnn : ∀ x, ∫ z, η z (D x z) ∂μStrip = 0) :
    ∀ᵐ z ∂μStrip, η z (A.σ z) = 0 ∧ η z (A.τ z) = 0 := by
  let g := framePairing η A.σ A.τ
  have hgm : AEStronglyMeasurable g μStrip :=
    aestronglyMeasurable_framePairing hη.aestronglyMeasurable A.measurable_σ A.measurable_τ
  have hbound : ∀ᵐ z ∂μStrip, ‖g z‖ ≤ ‖|A.const| * ‖η z‖‖ := by
    filter_upwards [A.bound] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    calc ‖g z‖ ≤ ‖η z‖ * (‖A.σ z‖ + ‖A.τ z‖) := norm_framePairing_le η A.σ A.τ z
      _ ≤ ‖η z‖ * |A.const| :=
          mul_le_mul_of_nonneg_left (hz.trans (le_abs_self _)) (norm_nonneg _)
      _ = |A.const| * ‖η z‖ := mul_comm _ _
  have hg : MemLp g pDual μStrip := (hη.norm.const_mul |A.const|).of_le hgm hbound
  let G := hg.toLp g
  have hG : (G : Point → ℂ) =ᵐ[μStrip] g := hg.coeFn_toLp
  let P := scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ A.angle)
  have hAnnG : ∀ x : StripW1p δ P 4,
      (∫ z, ⟪G z, stripConstantPrincipal J δ P 4 x z⟫ ∂μStrip) = 0 := by
    intro x
    rw [← scalarStripDualPair_apply]
    change ((scalarStripDualPair G).comp (stripConstantPrincipal J δ P 4)) x = 0
    refine eq_zero_of_stripCore _ (fun v hv ↦ ?_) x
    have hv' := hv
    obtain ⟨ξ, hξ, hξC, hξb, hvξ⟩ := hv
    have hc : StripTest scalarStripRealLine (Submodule.span ℝ {scalarStripAngleVector A.angle}) ξ :=
      ⟨hξ, hξC, fun s ↦ ⟨(hξb s).1, by simpa [P] using (hξb s).2⟩⟩
    obtain ⟨y, hy⟩ := A.realized ξ hc
    change scalarStripDualPair G (stripConstantPrincipal J δ P 4 _) = 0
    rw [scalarStripDualPair_apply]
    refine Eq.trans ?_ (hAnn y)
    apply integral_congr_ae
    filter_upwards [hG, hy, hvξ, stripConstantPrincipal_ae J δ P 4
      ⟨v, Submodule.le_topologicalClosure _ (Submodule.subset_span hv')⟩]
      with z hGz hyz hvz hopz
    rw [hopz, hyz, hGz]
    change ⟪g z, (v z).2.1 + J (v z).2.2⟫ = _
    rw [hvz]
    have hJ (w : ℂ) : J w = I * w := TauCeti.AlmostComplexStructure.ofComplexModule_apply w
    simp only [stripJet, Prod.smul_fst, Prod.smul_snd, map_smul, hJ]
    rw [frameField, pairing_frameField]
    simp only [g, framePairing, complex_real_inner, stripDbar, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, I_re, I_im,
      Complex.real_smul, smul_eq_mul]
    ring
  have hG0 := eq_zero_of_annihilates_scalarStripAngled_const A.angle hδ A.gap G hAnnG
  filter_upwards [hG, Lp.coeFn_zero ℂ pDual μStrip] with z hGz h0
  rw [hG0, h0] at hGz
  exact framePairing_eq_zero hGz.symm

/-! ### Theorem A -/

/-- **Theorem A.** A Fredholm strip operator with finitely many decaying and angled holomorphic
frames spanning the fibre at almost every point (every covector vanishing on all frame vectors is
zero) is onto. -/
theorem surjective_of_frames [FiniteDimensional ℝ V] (hδ : 0 ≤ δ) (hD : D.IsFredholm) {ι κ : Type} [Countable ι]
    [Countable κ] (F : ι → DecayingFrame D) (A : κ → AngledFrame D)
    (hspan : ∀ᵐ z ∂μStrip, ∀ ℓ : V →L[ℝ] ℝ, (∀ i, ℓ ((F i).σ z) = 0 ∧ ℓ ((F i).τ z) = 0) →
      (∀ j, ℓ ((A j).σ z) = 0 ∧ ℓ ((A j).τ z) = 0) → ℓ = 0) :
    Surjective D := by
  by_contra hns
  let S := LinearMap.range D.toLinearMap
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra h
    push Not at h
    exact hns fun y ↦ h y
  have : IsClosed (S : Set (StripLp (E := V) 4)) := hD.isClosed_range
  have hq : S.mkQ y ≠ 0 := fun h ↦ hy ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨g, -, hgq⟩ := exists_dual_vector ℝ (S.mkQ y) (norm_ne_zero_iff.mpr hq)
  let ℓ : StripLp (E := V) 4 →L[ℝ] ℝ := g.comp S.mkQL
  have hℓy : ℓ y ≠ 0 := by
    change g (S.mkQ y) ≠ 0
    rw [hgq]
    exact norm_ne_zero_iff.mpr hq
  have hℓD (x : StripW1p δ planes 4) : ℓ (D x) = 0 := by
    change g (S.mkQ (D x)) = 0
    have h0 : S.mkQ (D x) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (LinearMap.mem_range_self D.toLinearMap x)
    rw [h0, map_zero]
  obtain ⟨η, hη, hrep⟩ := JainFirst.UREG.exists_memLp_dual_representative (q := pDual)
    (by norm_num) (by norm_num) ℓ
  have hAnn (x : StripW1p δ planes 4) : ∫ z, η z (D x z) ∂μStrip = 0 :=
    (hrep (D x)).symm.trans (hℓD x)
  have hF := ae_all_iff.2 fun i ↦ ae_eq_zero_on_decayingFrame (F i) η hη hAnn
  have hA := ae_all_iff.2 fun j ↦ ae_eq_zero_on_angledFrame hδ (A j) η hη hAnn
  have hη0 : ∀ᵐ z ∂μStrip, η z = 0 := by
    filter_upwards [hspan, hF, hA] with z hz hFz hAz
    exact hz (η z) hFz hAz
  apply hℓy
  rw [hrep y]
  apply integral_eq_zero_of_ae
  filter_upwards [hη0] with z hz
  rw [hz, zero_apply, Pi.zero_apply]

end JainFirst.Unconditional.Polygon.Torus
