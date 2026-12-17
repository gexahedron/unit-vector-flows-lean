module

public import JainFirst.DiscSobolev
-- Unfold the conjugate Wirtinger part of the disc operator.
import all JainFirst.DiscSobolev
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Transport of the disc operator by a holomorphic frame

Let `A` be a holomorphic family of complex-linear maps on a neighbourhood of the closed unit
disc. Pointwise multiplication by `A` is bounded on `Lᵖ` and, by the weak Leibniz rule, on the
first-order Sobolev graph for `p > 2`. Since `A` is complex-linear and holomorphic, it
commutes with the weak Cauchy–Riemann operator: `∂̄(A v) = A ∂̄ v`. Its action on the
continuous trace is pointwise.

A holomorphic frame is such a family together with a holomorphic inverse on the closed disc.
If it carries the boundary planes `Λₛ` to `Λ`, multiplication gives continuous linear
equivalences of the trace-constrained Sobolev domains and of `Lᵖ` intertwining the two disc
operators. Fredholmness, index and surjectivity therefore transfer from `Λₛ` to `Λ`.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

/-- A holomorphic family of complex-linear maps on an open neighbourhood of the closed unit
disc. -/
structure HolomorphicDiscMultiplier (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- The open neighbourhood of the closed disc on which the family is holomorphic. -/
  U : Set ℂ
  isOpen_U : IsOpen U
  closedBall_subset : closedBall (0 : ℂ) 1 ⊆ U
  /-- The family of complex-linear maps. -/
  toFun : ℂ → E →L[ℂ] F
  differentiableOn : DifferentiableOn ℂ toFun U

/-- A holomorphic frame on the closed disc: a holomorphic multiplier with a holomorphic
pointwise inverse. -/
structure HolomorphicDiscFrame (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- The frame. -/
  frame : HolomorphicDiscMultiplier E F
  /-- The inverse frame. -/
  inv : HolomorphicDiscMultiplier F E
  inv_comp : ∀ z ∈ closedBall (0 : ℂ) 1, (inv.toFun z).comp (frame.toFun z) = .id ℂ E
  comp_inv : ∀ z ∈ closedBall (0 : ℂ) 1, (frame.toFun z).comp (inv.toFun z) = .id ℂ F

namespace HolomorphicDiscMultiplier

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  (M : HolomorphicDiscMultiplier E F)

/-- The family viewed through its underlying real-linear maps. -/
@[expose]
def real (z : ℂ) : E →L[ℝ] F := (M.toFun z).restrictScalars ℝ

omit [CompleteSpace E] [CompleteSpace F] in
@[simp]
theorem real_apply (z : ℂ) (x : E) : M.real z x = M.toFun z x := rfl

omit [CompleteSpace E] [CompleteSpace F] in
private theorem hasFDerivAt_real {z : ℂ} (hz : z ∈ M.U) :
    HasFDerivAt M.real ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).comp
      ((fderiv ℂ M.toFun z).restrictScalars ℝ)) z :=
  (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).hasFDerivAt.comp z
    ((M.differentiableOn.differentiableAt (M.isOpen_U.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)

omit [CompleteSpace E] [CompleteSpace F] in
/-- The real derivative of the family in the direction `c` is `c` times its complex
derivative. -/
private theorem fderiv_real_apply {z : ℂ} (hz : z ∈ M.U) (c : ℂ) (x : E) :
    fderiv ℝ M.real z c x = c • fderiv ℂ M.toFun z 1 x := by
  rw [(M.hasFDerivAt_real hz).fderiv]
  change fderiv ℂ M.toFun z c x = _
  conv_lhs => rw [show c = c • (1 : ℂ) by simp, map_smul]
  rfl

omit [CompleteSpace E] in
private theorem contDiffOn_real : ContDiffOn ℝ 1 M.real M.U :=
  (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).contDiff.comp_contDiffOn
    ((M.differentiableOn.contDiffOn M.isOpen_U).restrict_scalars ℝ)

omit [CompleteSpace E] in
private theorem continuousOn_real : ContinuousOn M.real (closedBall 0 1) :=
  M.contDiffOn_real.continuousOn.mono M.closedBall_subset

omit [CompleteSpace E] in
private theorem continuousOn_fderiv_real : ContinuousOn (fderiv ℝ M.real) (closedBall 0 1) :=
  (M.contDiffOn_real.continuousOn_fderiv_of_isOpen M.isOpen_U le_rfl).mono M.closedBall_subset

private def boundedCoeff {H : Type*} [NormedAddCommGroup H] (f : ℂ → H)
    (hf : ContinuousOn f (closedBall 0 1)) : DiscLp H ∞ :=
  (hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1) disc.isOpen.measurableSet
    ball_subset_closedBall ∞).toLp f

private theorem boundedCoeff_ae {H : Type*} [NormedAddCommGroup H] (f : ℂ → H)
    (hf : ContinuousOn f (closedBall 0 1)) : boundedCoeff f hf =ᵐ[discMeasure] f :=
  MemLp.coeFn_toLp _

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Pointwise multiplication by the family on `Lᵖ` of the disc. -/
def lpL : DiscLp E p →L[ℝ] DiscLp F p :=
  Lp.operatorMultiplication p (boundedCoeff M.real M.continuousOn_real)

omit [CompleteSpace E] in
/-- Multiplication on `Lᵖ` acts pointwise almost everywhere. -/
theorem lpL_ae (f : DiscLp E p) : M.lpL f =ᵐ[discMeasure] fun z ↦ M.toFun z (f z) := by
  filter_upwards [Lp.operatorMultiplication_ae (boundedCoeff M.real M.continuousOn_real) f,
    boundedCoeff_ae M.real M.continuousOn_real] with z hz hz'
  rw [lpL, hz, hz']
  rfl

/-- The bilinear evaluation used in the weak Leibniz rule. -/
private abbrev evalB : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.id ℝ (E →L[ℝ] F)

private def derivCoeff (z : ℂ) : E →L[ℝ] (ℂ →L[ℝ] F) :=
  ContinuousLinearMap.precompL ℂ (evalB (E := E) (F := F)) (fderiv ℝ M.real z)

private def mainCoeff (z : ℂ) : (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F) :=
  ContinuousLinearMap.precompR ℂ (evalB (E := E) (F := F)) (M.real z)

omit [CompleteSpace E] in
private theorem continuousOn_derivCoeff : ContinuousOn M.derivCoeff (closedBall 0 1) :=
  (ContinuousLinearMap.precompL ℂ (evalB (E := E) (F := F))).continuous.comp_continuousOn
    M.continuousOn_fderiv_real

omit [CompleteSpace E] in
private theorem continuousOn_mainCoeff : ContinuousOn M.mainCoeff (closedBall 0 1) :=
  (ContinuousLinearMap.precompR ℂ (evalB (E := E) (F := F))).continuous.comp_continuousOn
    M.continuousOn_real

private def derivCoeffL : DiscLp E p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p :=
  Lp.operatorMultiplication (𝕜 := ℝ) p (boundedCoeff M.derivCoeff M.continuousOn_derivCoeff)

private def derivMainL : DiscLp (ℂ →L[ℝ] E) p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p :=
  Lp.operatorMultiplication (𝕜 := ℝ) p (boundedCoeff M.mainCoeff M.continuousOn_mainCoeff)

private def derivL : DiscW1p E p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p :=
  M.derivCoeffL.comp valueL + M.derivMainL.comp derivativeL

private theorem derivL_ae (u : DiscW1p E p) :
    M.derivL u =ᵐ[discMeasure] fun z ↦
      M.derivCoeff z (valueL u z) + M.mainCoeff z (derivativeL u z) := by
  filter_upwards [Lp.coeFn_add (M.derivCoeffL (valueL u)) (M.derivMainL (derivativeL u)),
    Lp.operatorMultiplication_ae (p := (p : ℝ≥0∞))
      (boundedCoeff M.derivCoeff M.continuousOn_derivCoeff) (valueL u),
    Lp.operatorMultiplication_ae (p := (p : ℝ≥0∞))
      (boundedCoeff M.mainCoeff M.continuousOn_mainCoeff) (derivativeL u),
    boundedCoeff_ae M.derivCoeff M.continuousOn_derivCoeff,
    boundedCoeff_ae M.mainCoeff M.continuousOn_mainCoeff] with z h h₁ h₂ h₃ h₄
  change (M.derivCoeffL (valueL u) + M.derivMainL (derivativeL u) : DiscLp _ p) z = _
  rw [h, Pi.add_apply]
  simp only [derivCoeffL, derivMainL] at h₁ h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem memLp_two_of_disc {H : Type*} [NormedAddCommGroup H] (hp : 2 < p)
    {f : ℂ → H} (hf : MemLp f p discMeasure) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ disc) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf.mono_measure (Measure.restrict_mono_set volume hKD)).mono_exponent
    (by exact_mod_cast hp.le)

private theorem hasWeakFDerivOn_mul (hp : 2 < p) (u : DiscW1p E p) :
    HasWeakFDerivOn volume disc (fun z ↦ M.real z (valueL u z)) fun z ↦
      M.derivCoeff z (valueL u z) + M.mainCoeff z (derivativeL u z) := by
  have hball : (disc : Set ℂ) ⊆ M.U := ball_subset_closedBall.trans M.closedBall_subset
  have hA : HasWeakFDerivOn volume disc M.real (fderiv ℝ M.real) :=
    (M.contDiffOn_real.mono hball).hasWeakFDerivOn_fderiv
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := ENNReal.inv_two_add_inv_two.le
  have hc (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ disc) :
      K ⊆ closedBall 0 1 := hKD.trans ball_subset_closedBall
  exact hA.bilin_of_memLp evalB (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h2 h2
    (hasWeakFDerivOn u)
    (fun K hK hKD ↦ (M.continuousOn_real.mono (hc K hK hKD)).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet subset_rfl 2)
    (fun K hK hKD ↦ (M.continuousOn_fderiv_real.mono (hc K hK hKD)).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet subset_rfl 2)
    (fun K hK hKD ↦ memLp_two_of_disc hp (Lp.memLp _) hK hKD)
    (fun K hK hKD ↦ memLp_two_of_disc hp (Lp.memLp _) hK hKD)

/-- Pointwise multiplication by the family on the first-order Sobolev graph of the disc. -/
def w1pL (hp : 2 < p) : DiscW1p E p →L[ℝ] DiscW1p F p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F p) (DiscLp (ℂ →L[ℝ] F) p)
  refine ((e.symm : _ →L[ℝ] _).comp ((M.lpL.comp valueL).prod M.derivL)).codRestrict _
    fun u ↦ ?_
  have hw : HasWeakFDerivOn volume disc (M.lpL (valueL u)) (M.derivL u) :=
    ((M.hasWeakFDerivOn_mul hp u).congr_ae (M.lpL_ae (valueL u)).symm).congr_ae_deriv
      (M.derivL_ae u).symm
  apply (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn (mu := volume) (Omega := disc)
    (ContinuousLinearMap.id ℝ (DiscLp F p)) _).2
  simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply] using hw

/-- The value of the multiplied Sobolev field is the multiplied value. -/
@[simp]
theorem valueL_w1pL (hp : 2 < p) (u : DiscW1p E p) :
    valueL (M.w1pL hp u) = M.lpL (valueL u) := by
  rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
  simp only [w1pL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst]

private theorem derivativeL_w1pL (hp : 2 < p) (u : DiscW1p E p) :
    derivativeL (M.w1pL hp u) = M.derivL u := by
  rw [derivativeL, WeakDerivStep.weakFDerivL_apply, WeakDerivStep.weakFDeriv_coe]
  simp only [w1pL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_snd]

set_option maxHeartbeats 400000 in
/-- Multiplication by a holomorphic complex-linear family commutes with the weak
Cauchy–Riemann operator: `∂̄(A v) = A ∂̄ v`. -/
theorem dbarL_w1pL (hp : 2 < p) (u : DiscW1p E p) :
    dbarL (M.w1pL hp u) = M.lpL (dbarL u) := by
  apply Lp.ext
  have hball : (disc : Set ℂ) ⊆ M.U := ball_subset_closedBall.trans M.closedBall_subset
  filter_upwards [conjWirtingerPartL.coeFn_compLpL (p := (p : ℝ≥0∞)) (μ := discMeasure)
      (derivativeL (M.w1pL hp u)), conjWirtingerPartL.coeFn_compLpL (p := (p : ℝ≥0∞))
      (μ := discMeasure) (derivativeL u), M.lpL_ae (dbarL u), M.derivL_ae u,
    ae_restrict_mem disc.isOpen.measurableSet] with z h₁ h₂ h₃ h₄ hz
  change ((conjWirtingerPartL.compLpL p discMeasure (derivativeL (M.w1pL hp u)) :
    DiscLp F p) : ℂ → F) z = _
  rw [h₃, h₁, derivativeL_w1pL, h₄]
  change _ = M.toFun z (((conjWirtingerPartL.compLpL p discMeasure (derivativeL u) :
    DiscLp E p) : ℂ → E) z)
  rw [h₂]
  have hd (c : ℂ) := M.fderiv_real_apply (hball hz) c (valueL u z)
  simp only [derivCoeff, mainCoeff, conjWirtingerPartL, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, real_apply, hd, map_add,
    map_smul, one_smul, smul_add, smul_smul]
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul, add_neg_cancel, zero_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The continuous trace of the multiplied field is the multiplied trace. -/
theorem representativeL_w1pL (hp : 2 < p) (u : DiscW1p E p) (z : closedBall (0 : ℂ) 1) :
    representativeL hp (M.w1pL hp u) z = M.toFun z (representativeL hp u z) := by
  obtain ⟨v, hv, huv, hrep⟩ := exists_continuousOn_representative hp u
  have hae : valueL (M.w1pL hp u) =ᵐ[discMeasure] fun x ↦ M.real x (v x) := by
    rw [valueL_w1pL]
    exact (M.lpL_ae _).trans (huv.mono fun _ h ↦ congrArg _ h)
  rw [representativeL_eq_of_ae_eq hp _ (M.continuousOn_real.clm_apply hv) hae, hrep]
  rfl

/-- Multiplication sends a trace condition `Λ` into a trace condition `Λ'` when it does so
pointwise at the boundary. -/
theorem w1pL_mem_boundarySubmodule {ι : Type*} (hp : 2 < p) (b : ι → Circle)
    {Λ : ι → Submodule ℝ E} {Λ' : ι → Submodule ℝ F}
    (hΛ : ∀ t, ∀ x ∈ Λ t, M.toFun (b t) x ∈ Λ' t) {u : DiscW1p E p}
    (hu : u ∈ boundarySubmodule hp b Λ) : M.w1pL hp u ∈ boundarySubmodule hp b Λ' := by
  rw [mem_boundarySubmodule] at hu ⊢
  intro t
  rw [representativeL_w1pL]
  exact hΛ t _ (hu t)

/-- Multiplication between trace-constrained Sobolev domains. -/
@[expose]
def boundaryL {ι : Type*} (hp : 2 < p) (b : ι → Circle) (Λ : ι → Submodule ℝ E)
    (Λ' : ι → Submodule ℝ F) (hΛ : ∀ t, ∀ x ∈ Λ t, M.toFun (b t) x ∈ Λ' t) :
    boundarySubmodule hp b Λ →L[ℝ] boundarySubmodule hp b Λ' :=
  ((M.w1pL hp).comp (boundarySubmodule hp b Λ).subtypeL).codRestrict _
    fun u ↦ M.w1pL_mem_boundarySubmodule hp b hΛ u.2

@[simp]
theorem coe_boundaryL {ι : Type*} (hp : 2 < p) (b : ι → Circle) (Λ : ι → Submodule ℝ E)
    (Λ' : ι → Submodule ℝ F) (hΛ : ∀ t, ∀ x ∈ Λ t, M.toFun (b t) x ∈ Λ' t)
    (u : boundarySubmodule hp b Λ) : (M.boundaryL hp b Λ Λ' hΛ u : DiscW1p F p) = M.w1pL hp u :=
  rfl

end HolomorphicDiscMultiplier

namespace HolomorphicDiscFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (Φ : HolomorphicDiscFrame E F)

/-- The inverse frame. -/
@[expose, simps]
def symm : HolomorphicDiscFrame F E where
  frame := Φ.inv
  inv := Φ.frame
  inv_comp := Φ.comp_inv
  comp_inv := Φ.inv_comp

omit [CompleteSpace E] [CompleteSpace F] in
theorem inv_apply_frame {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (x : E) :
    Φ.inv.toFun z (Φ.frame.toFun z x) = x :=
  congrArg (fun T : E →L[ℂ] E ↦ T x) (Φ.inv_comp z hz)

omit [CompleteSpace E] [CompleteSpace F] in
theorem frame_apply_inv {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (x : F) :
    Φ.frame.toFun z (Φ.inv.toFun z x) = x :=
  congrArg (fun T : F →L[ℂ] F ↦ T x) (Φ.comp_inv z hz)

private theorem mem_closedBall_circle (w : Circle) : (w : ℂ) ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall w.property

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

theorem lpL_inv_frame (f : DiscLp E p) : Φ.inv.lpL (Φ.frame.lpL f) = f := by
  apply Lp.ext
  filter_upwards [Φ.inv.lpL_ae (Φ.frame.lpL f), Φ.frame.lpL_ae f,
    ae_restrict_mem disc.isOpen.measurableSet] with z h₁ h₂ hz
  rw [h₁, h₂, Φ.inv_apply_frame (ball_subset_closedBall hz)]

/-- Multiplication by the frame as an isomorphism of `Lᵖ`. -/
@[expose]
def lpEquiv : DiscLp E p ≃L[ℝ] DiscLp F p :=
  { Φ.frame.lpL.toLinearMap with
    invFun := Φ.inv.lpL
    left_inv := Φ.lpL_inv_frame
    right_inv := Φ.symm.lpL_inv_frame
    continuous_toFun := Φ.frame.lpL.continuous
    continuous_invFun := Φ.inv.lpL.continuous }

@[simp]
theorem lpEquiv_apply (f : DiscLp E p) : Φ.lpEquiv f = Φ.frame.lpL f := rfl

@[simp]
theorem lpEquiv_symm_apply (f : DiscLp F p) : Φ.lpEquiv.symm f = Φ.inv.lpL f := rfl

theorem w1pL_inv_frame (hp : 2 < p) (u : DiscW1p E p) :
    Φ.inv.w1pL hp (Φ.frame.w1pL hp u) = u := by
  apply valueL_injective
  rw [HolomorphicDiscMultiplier.valueL_w1pL, HolomorphicDiscMultiplier.valueL_w1pL,
    lpL_inv_frame]

/-- Multiplication by the frame as an isomorphism of first-order Sobolev graphs. -/
def w1pEquiv (hp : 2 < p) : DiscW1p E p ≃L[ℝ] DiscW1p F p :=
  { (Φ.frame.w1pL hp).toLinearMap with
    invFun := Φ.inv.w1pL hp
    left_inv := Φ.w1pL_inv_frame hp
    right_inv := Φ.symm.w1pL_inv_frame hp
    continuous_toFun := (Φ.frame.w1pL hp).continuous
    continuous_invFun := (Φ.inv.w1pL hp).continuous }

omit [CompleteSpace E] [CompleteSpace F] in
/-- The frame carries the boundary planes `Λₛ` onto `Λ` when, at each boundary point, a vector
lies in `Λ` exactly when its image under the inverse frame lies in `Λₛ`. -/
theorem map_eq_of_forall_mem_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {L : Submodule ℝ E} {L' : Submodule ℝ F} (h : ∀ x, x ∈ L' ↔ Φ.inv.toFun z x ∈ L) :
    L.map ((Φ.frame.toFun z).toLinearMap.restrictScalars ℝ) = L' := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h _).2 (by simpa [Φ.inv_apply_frame hz] using hy)
  · intro hx
    exact ⟨_, (h x).1 hx, by simpa using Φ.frame_apply_inv hz x⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The frame sends `Λₛ` into `Λ` at each boundary point. -/
theorem frame_mem {ι : Type*} {b : ι → Circle} {Λs : ι → Submodule ℝ E} {Λ : ι → Submodule ℝ F}
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t) :
    ∀ t, ∀ x ∈ Λs t, Φ.frame.toFun (b t) x ∈ Λ t := fun t x hx ↦ by
  rw [← hΛ t]
  exact ⟨x, hx, rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The inverse frame sends `Λ` into `Λₛ` at each boundary point. -/
theorem inv_mem {ι : Type*} {b : ι → Circle} {Λs : ι → Submodule ℝ E} {Λ : ι → Submodule ℝ F}
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t) :
    ∀ t, ∀ x ∈ Λ t, Φ.inv.toFun (b t) x ∈ Λs t := fun t x hx ↦ by
  rw [← hΛ t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [Φ.inv_apply_frame (mem_closedBall_circle (b t))] using hy

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {ι : Type*}

/-- Multiplication by the frame is an isomorphism between the trace-constrained Sobolev
domains when it carries the boundary planes `Λₛ` onto `Λ`. -/
@[expose]
def boundaryEquiv (hp : 2 < p) (b : ι → Circle) (Λs : ι → Submodule ℝ E)
    (Λ : ι → Submodule ℝ F)
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t) :
    boundarySubmodule hp b Λs ≃L[ℝ] boundarySubmodule hp b Λ :=
  { (Φ.frame.boundaryL hp b Λs Λ (Φ.frame_mem hΛ)).toLinearMap with
    invFun := Φ.inv.boundaryL hp b Λ Λs (Φ.inv_mem hΛ)
    left_inv := fun u ↦ Subtype.ext (Φ.w1pL_inv_frame hp u.1)
    right_inv := fun u ↦ Subtype.ext (Φ.symm.w1pL_inv_frame hp u.1)
    continuous_toFun := (Φ.frame.boundaryL hp b Λs Λ (Φ.frame_mem hΛ)).continuous
    continuous_invFun := (Φ.inv.boundaryL hp b Λ Λs (Φ.inv_mem hΛ)).continuous }

@[simp]
theorem coe_boundaryEquiv_apply (hp : 2 < p) (b : ι → Circle) (Λs : ι → Submodule ℝ E)
    (Λ : ι → Submodule ℝ F)
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t)
    (u : boundarySubmodule hp b Λs) :
    (Φ.boundaryEquiv hp b Λs Λ hΛ u : DiscW1p F p) = Φ.frame.w1pL hp u :=
  rfl

/-- The frame intertwines the two trace-constrained disc operators. -/
theorem lpEquiv_comp_boundaryDbarL (hp : 2 < p) (b : ι → Circle) (Λs : ι → Submodule ℝ E)
    (Λ : ι → Submodule ℝ F)
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t) :
    (Φ.lpEquiv (p := p)).toContinuousLinearMap.comp (boundaryDbarL hp b Λs) =
      (boundaryDbarL hp b Λ).comp (Φ.boundaryEquiv hp b Λs Λ hΛ).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  change Φ.frame.lpL (dbarL u.1) = dbarL (Φ.frame.w1pL hp u.1)
  exact (Φ.frame.dbarL_w1pL hp u.1).symm

private theorem fredholm_index_of_equiv {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedAddCommGroup F']
    [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F] [NormedSpace ℝ F']
    {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (e : E ≃L[ℝ] E') (e' : F ≃L[ℝ] F')
    (hc : e'.toContinuousLinearMap.comp T = S.comp e.toContinuousLinearMap) (hT : T.IsFredholm) :
    S.IsFredholm ∧ S.index = T.index := by
  have hS := (ContinuousLinearMap.isFredholm_iff_of_comp_eq e e' hc).1 hT
  have he₀ : e.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e.toLinearEquiv.index_eq_zero
  have he'₀ : e'.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e'.toLinearEquiv.index_eq_zero
  have hL : (e'.toContinuousLinearMap.comp T).index = e'.toContinuousLinearMap.index + T.index := by
    simpa only [ContinuousLinearMap.index_def] using e'.isFredholm.index_comp hT
  have hR : (S.comp e.toContinuousLinearMap).index = S.index + e.toContinuousLinearMap.index := by
    simpa only [ContinuousLinearMap.index_def] using hS.index_comp e.isFredholm
  have he := congrArg ContinuousLinearMap.index hc
  rw [hL, hR, he₀, he'₀, zero_add, add_zero] at he
  exact ⟨hS, he.symm⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- **Transport by a holomorphic frame.** If a holomorphic frame carries the boundary planes
`Λₛ` onto `Λ`, then Fredholmness, the index and surjectivity of the trace-constrained disc
operator transfer from `Λₛ` to `Λ`. -/
theorem boundaryDbarL_transport (hp : 2 < p) (b : ι → Circle) (Λs : ι → Submodule ℝ E)
    (Λ : ι → Submodule ℝ F)
    (hΛ : ∀ t, (Λs t).map ((Φ.frame.toFun (b t)).toLinearMap.restrictScalars ℝ) = Λ t) :
    (Function.Surjective (boundaryDbarL hp b Λs) → Function.Surjective (boundaryDbarL hp b Λ)) ∧
      ((boundaryDbarL hp b Λs).IsFredholm →
        (boundaryDbarL hp b Λ).IsFredholm ∧
          (boundaryDbarL hp b Λ).index = (boundaryDbarL hp b Λs).index) := by
  have hc := Φ.lpEquiv_comp_boundaryDbarL (p := p) hp b Λs Λ hΛ
  refine ⟨fun hs f ↦ ?_, fredholm_index_of_equiv _ _ hc⟩
  obtain ⟨u, hu⟩ := hs (Φ.lpEquiv.symm f)
  refine ⟨Φ.boundaryEquiv hp b Λs Λ hΛ u, ?_⟩
  have h := DFunLike.congr_fun hc u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hu,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

end HolomorphicDiscFrame

end JainFirst.DiscSobolev
