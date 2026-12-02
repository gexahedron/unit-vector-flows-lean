module

public import JainFirst.Unconditional.Polygon.Caps.CapOperator
public import JainFirst.Unconditional.Polygon.Caps.CapTransfer
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Conformal change of variables for the literal cap completions (package A, A1 + A2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11: the half-plane
operator of a cap does not depend on which end of the host it is attached to ("two copies" of the
base cap, the move of a cap from one end to another). In the literal completions this is an EXACT
change of variables: a holomorphic map `ψ` of the closed disc taking the surface of one cap to the
surface of the other, combined with a conformal change of the Sobolev frame by a bounded factor `h`
with bounded inverse. No compact perturbation is involved.

A `ConformalPullback S d F S' d' F'` consists of `ψ` (from `d'` to `d`), its complex derivative `g`
on the open disc, a factor `h`, and a continuous left inverse `φ` of `ψ` on the surfaces, with
* `g · first' = h · first ∘ ψ`, both frames conformal (`second = I · first`), `weight' = weight ∘ ψ`,
  and `density' ≤ C |g|² density ∘ ψ` on the open disc;
* `ψ` smooth on `d'.surface`, mapping it to `d.surface`, sides to sides with `F ∘ ψ ≤ F'`.

Then (`toW1p`) `x ↦ jetConformal (h z) (x (ψ z))` maps `PolygonW1p S d F 4` to
`PolygonW1p S' d' F' 4` (on smooth fields `ξ ↦ ξ ∘ ψ`: chain rule within the surfaces and the
change of variables `lintegral_image_eq_lintegral_abs_det_fderiv_mul` for the measures), and
(`capOperator_comp_toW1p`) it intertwines the literal cap operators with the target map
`y ↦ (Re h − Im h · J) (y ∘ ψ)` (`toLp`), exactly, for every `J` with `J² = −1`.
For a pair of mutually inverse pullbacks (`IsInversePair`) these maps are continuous linear
equivalences, so the two cap operators have the same Fredholm status and index
(`capOperator_isFredholm_iff`, `capOperator_index_eq`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.Unconditional.Polygon.Caps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Symbols

/-- The value slot `(a, b, c) ↦ (a, 0, 0)`. -/
@[expose] def jetValueSlot : (V × V × V) →L[ℝ] (V × V × V) :=
  (ContinuousLinearMap.fst ℝ V (V × V)).prod 0

/-- The derivative slots `(a, b, c) ↦ (0, b, c)`. -/
@[expose] def jetDerivSlot : (V × V × V) →L[ℝ] (V × V × V) :=
  (0 : (V × V × V) →L[ℝ] V).prod (ContinuousLinearMap.snd ℝ V (V × V))

/-- The rotated derivative slots `(a, b, c) ↦ (0, c, -b)`. -/
@[expose] def jetRotSlot : (V × V × V) →L[ℝ] (V × V × V) :=
  (0 : (V × V × V) →L[ℝ] V).prod
    (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).prod
      (-((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))))

/-- **The raw-jet symbol of a conformal change of frame** `first' = h · first`:
`(a, b, c) ↦ (a, Re h · b + Im h · c, Re h · c − Im h · b)`. -/
@[expose] def jetConformal (h : ℂ) : (V × V × V) →L[ℝ] (V × V × V) :=
  jetValueSlot + h.re • jetDerivSlot + h.im • jetRotSlot

theorem jetConformal_apply (h : ℂ) (a b c : V) :
    jetConformal h (a, b, c) = (a, h.re • b + h.im • c, h.re • c - h.im • b) := by
  simp only [jetConformal, jetValueSlot, jetDerivSlot, jetRotSlot, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_neg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  abel

theorem jetConformal_apply' (h : ℂ) (q : V × V × V) :
    jetConformal h q = (q.1, h.re • q.2.1 + h.im • q.2.2, h.re • q.2.2 - h.im • q.2.1) := by
  rcases q with ⟨a, b, c⟩
  exact jetConformal_apply h a b c

theorem jetConformal_one : jetConformal (V := V) 1 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [jetConformal_apply']
  simp

theorem jetConformal_mul (a b : ℂ) (q : V × V × V) :
    jetConformal a (jetConformal b q) = jetConformal (a * b) q := by
  rw [jetConformal_apply', jetConformal_apply', jetConformal_apply']
  simp only [mul_re, mul_im]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> module

theorem continuous_jetConformal : Continuous (jetConformal (V := V)) := by
  unfold jetConformal
  exact (continuous_const.add (continuous_re.smul continuous_const)).add
    (continuous_im.smul continuous_const)

theorem norm_jetConformal_le (h : ℂ) :
    ‖jetConformal (V := V) h‖ ≤ ‖(jetValueSlot : (V × V × V) →L[ℝ] (V × V × V))‖ +
      ‖h‖ * (‖(jetDerivSlot : (V × V × V) →L[ℝ] (V × V × V))‖ +
        ‖(jetRotSlot : (V × V × V) →L[ℝ] (V × V × V))‖) := by
  unfold jetConformal
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  have h1 := mul_le_mul_of_nonneg_right (abs_re_le_norm h)
    (norm_nonneg (jetDerivSlot : (V × V × V) →L[ℝ] (V × V × V)))
  have h2 := mul_le_mul_of_nonneg_right (abs_im_le_norm h)
    (norm_nonneg (jetRotSlot : (V × V × V) →L[ℝ] (V × V × V)))
  linarith

/-- **The target symbol of a conformal change of frame**: `Re h − Im h · J`. -/
@[expose] def targetConformal (J : V →L[ℝ] V) (h : ℂ) : V →L[ℝ] V :=
  h.re • ContinuousLinearMap.id ℝ V - h.im • J

theorem targetConformal_apply (J : V →L[ℝ] V) (h : ℂ) (v : V) :
    targetConformal J h v = h.re • v - h.im • J v := rfl

theorem targetConformal_one (J : V →L[ℝ] V) : targetConformal J 1 = ContinuousLinearMap.id ℝ V := by
  ext1 v
  simp [targetConformal_apply]

theorem targetConformal_mul {J : V →L[ℝ] V} (hJ : J * J = -1) (a b : ℂ) (v : V) :
    targetConformal J a (targetConformal J b v) = targetConformal J (a * b) v := by
  simp only [targetConformal_apply, map_sub, map_smul, apply_apply_of_mul_self hJ, mul_re, mul_im]
  module

theorem continuous_targetConformal (J : V →L[ℝ] V) : Continuous (targetConformal J) := by
  unfold targetConformal
  exact (continuous_re.smul continuous_const).sub (continuous_im.smul continuous_const)

theorem norm_targetConformal_le (J : V →L[ℝ] V) (h : ℂ) :
    ‖targetConformal J h‖ ≤ ‖h‖ * (‖ContinuousLinearMap.id ℝ V‖ + ‖J‖) := by
  unfold targetConformal
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  have h1 := mul_le_mul_of_nonneg_right (abs_re_le_norm h)
    (norm_nonneg (ContinuousLinearMap.id ℝ V))
  have h2 := mul_le_mul_of_nonneg_right (abs_im_le_norm h) (norm_nonneg J)
  linarith

/-- **The cap symbol intertwines the two conformal symbols**: `b' + J c' = (Re h − Im h J)(b + J c)`
for `(a', b', c') = jetConformal h (a, b, c)`, when `J² = −1`. -/
theorem capSymbol_jetConformal {J : V →L[ℝ] V} (hJ : J * J = -1) (h : ℂ) (q : V × V × V) :
    capSymbol J (jetConformal h q) = targetConformal J h (capSymbol J q) := by
  rw [capSymbol_apply, capSymbol_apply, jetConformal_apply', targetConformal_apply]
  simp only [map_add, map_sub, map_smul, apply_apply_of_mul_self hJ]
  module

/-- Complex multiplication in real coordinates: `h w = Re h · w + Im h · (I w)`. -/
theorem mul_eq_re_smul_add_im_smul (h w : ℂ) : h * w = h.re • w + h.im • (I * w) := by
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

/-- `I (h w) = Re h · (I w) − Im h · w`. -/
theorem I_mul_mul_eq (h w : ℂ) : I * (h * w) = h.re • (I * w) - h.im • w := by
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

/-- The real Jacobian of a holomorphic map is `|h'|²`. -/
theorem det_restrictScalars_toSpanSingleton (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖a‖ ^ 2 := by
  have he : ((ContinuousLinearMap.toSpanSingleton ℂ a) : ℂ →ₗ[ℂ] ℂ) = a • LinearMap.id := by
    ext
    simp
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars, he,
    LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
    pow_one, mul_one, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

end Symbols

theorem polygonMeasure_apply (S : SobolevData) {s : Set ℂ} (hs : MeasurableSet s) :
    S.measure s = ∫⁻ w in s ∩ openDisc, S.density w := by
  rw [SobolevData.measure, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter isOpen_ball.measurableSet)]

variable {n m : ℕ}

/-- **A conformal pullback** of the cap data `(S, d, F)` to `(S', d', F')` along `ψ : d' → d`. -/
structure ConformalPullback (S : SobolevData) (d : Domain n) (F : Fin (n + 1) → ℂ → Submodule ℝ V)
    (S' : SobolevData) (d' : Domain m) (F' : Fin (m + 1) → ℂ → Submodule ℝ V) where
  /-- The change of variables, from `d'` to `d`. -/
  ψ : ℂ → ℂ
  /-- A continuous left inverse of `ψ` on the surfaces (used for supports). -/
  φ : ℂ → ℂ
  /-- The complex derivative of `ψ` on the open disc. -/
  g : ℂ → ℂ
  /-- The conformal factor of the frames. -/
  h : ℂ → ℂ
  /-- The bound of the density distortion. -/
  C : ℝ≥0∞
  /-- The bound of the conformal factor. -/
  B : ℝ
  measurable : Measurable ψ
  mapsTo_openDisc : MapsTo ψ openDisc openDisc
  hasDerivAt : ∀ z ∈ openDisc, HasDerivAt ψ (g z) z
  first : ∀ z ∈ openDisc, g z * S'.first z = h z * S.first (ψ z)
  second' : ∀ z ∈ openDisc, S'.second z = I * S'.first z
  second : ∀ z ∈ openDisc, S.second (ψ z) = I * S.first (ψ z)
  weight : ∀ z ∈ openDisc, S'.weight z = S.weight (ψ z)
  density : ∀ z ∈ openDisc, S'.density z ≤ C * (ENNReal.ofReal (‖g z‖ ^ 2) * S.density (ψ z))
  C_ne_top : C ≠ ⊤
  h_continuousOn : ContinuousOn h openDisc
  h_bound : ∀ z ∈ openDisc, ‖h z‖ ≤ B
  smooth : ContDiffOn ℝ ∞ ψ d'.surface
  mapsTo : MapsTo ψ d'.surface d.surface
  inv_continuousOn : ContinuousOn φ d.surface
  inv_mapsTo : MapsTo φ d.surface d'.surface
  leftInv : LeftInvOn φ ψ d'.surface
  side : ∀ i z, z ∈ d'.side i → ∃ j, ψ z ∈ d.side j ∧ F j (ψ z) ≤ F' i z

namespace ConformalPullback

variable {S S' : SobolevData} {d : Domain n} {d' : Domain m}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {F' : Fin (m + 1) → ℂ → Submodule ℝ V}
  (P : ConformalPullback S d F S' d' F')

theorem injOn_openDisc : InjOn P.ψ openDisc := fun z hz w hw he ↦ by
  rw [← P.leftInv (DiscBoundaryExpansion.openDisc_subset_surface d' hz),
    ← P.leftInv (DiscBoundaryExpansion.openDisc_subset_surface d' hw), he]

/-- **The change of variables for the literal measures**: `ψ` pushes the measure of `S'` to at most
`C` times the measure of `S`. -/
theorem map_le_smul : S'.measure.map P.ψ ≤ P.C • S.measure := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply P.measurable hs, smul_apply, smul_eq_mul,
    polygonMeasure_apply _ (P.measurable hs), polygonMeasure_apply _ hs]
  set t := P.ψ ⁻¹' s ∩ openDisc with htdef
  have ht : MeasurableSet t := (P.measurable hs).inter isOpen_ball.measurableSet
  have hf' : ∀ z ∈ t, HasFDerivWithinAt P.ψ
      ((ContinuousLinearMap.toSpanSingleton ℂ (P.g z)).restrictScalars ℝ) t z := fun z hz ↦
    ((P.hasDerivAt z hz.2).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn P.ψ t := P.injOn_openDisc.mono inter_subset_right
  have hsub : P.ψ '' t ⊆ s ∩ openDisc := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1, P.mapsTo_openDisc hz.2⟩
  calc ∫⁻ z in t, S'.density z
      ≤ ∫⁻ z in t, P.C * (ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (P.g z)).restrictScalars
          ℝ : ℂ →L[ℝ] ℂ).det| * S.density (P.ψ z)) := by
        refine setLIntegral_mono' ht fun z hz ↦ ?_
        rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (by positivity)]
        exact P.density z hz.2
    _ = P.C * ∫⁻ z in t, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (P.g z)).restrictScalars
          ℝ : ℂ →L[ℝ] ℂ).det| * S.density (P.ψ z) := lintegral_const_mul' _ _ P.C_ne_top
    _ = P.C * ∫⁻ w in P.ψ '' t, S.density w := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hf' hinj]
    _ ≤ P.C * ∫⁻ w in s ∩ openDisc, S.density w := by
        gcongr

theorem quasiMeasurePreserving : QuasiMeasurePreserving P.ψ S'.measure S.measure :=
  .of_map_le_smul P.measurable P.map_le_smul

/-- The jet multiplier `z ↦ jetConformal (h z)` is essentially bounded. -/
theorem memLp_jet : MemLp (fun z ↦ jetConformal (V := V) (P.h z)) ∞ S'.measure := by
  have hc : ContinuousOn (fun z ↦ jetConformal (V := V) (P.h z)) openDisc :=
    continuous_jetConformal.comp_continuousOn P.h_continuousOn
  refine memLp_top_of_bound ((hc.aestronglyMeasurable isOpen_ball.measurableSet).mono_ac
    (polygonMeasure_absolutelyContinuous_disc S'))
    (‖(jetValueSlot : (V × V × V) →L[ℝ] (V × V × V))‖ +
      P.B * (‖(jetDerivSlot : (V × V × V) →L[ℝ] (V × V × V))‖ +
        ‖(jetRotSlot : (V × V × V) →L[ℝ] (V × V × V))‖)) ?_
  filter_upwards [ae_mem_polygonOpenDisc S'] with z hz
  refine (norm_jetConformal_le _).trans ?_
  gcongr
  exact P.h_bound z hz

/-- The target multiplier `z ↦ Re h − Im h · J` is essentially bounded. -/
theorem memLp_target (J : V →L[ℝ] V) :
    MemLp (fun z ↦ targetConformal J (P.h z)) ∞ S'.measure := by
  have hc : ContinuousOn (fun z ↦ targetConformal J (P.h z)) openDisc :=
    (continuous_targetConformal J).comp_continuousOn P.h_continuousOn
  refine memLp_top_of_bound ((hc.aestronglyMeasurable isOpen_ball.measurableSet).mono_ac
    (polygonMeasure_absolutelyContinuous_disc S')) (P.B * (‖ContinuousLinearMap.id ℝ V‖ + ‖J‖)) ?_
  filter_upwards [ae_mem_polygonOpenDisc S'] with z hz
  refine (norm_targetConformal_le J _).trans ?_
  gcongr
  exact P.h_bound z hz

/-- The ambient raw-jet map `x ↦ jetConformal (h z) (x (ψ z))`. -/
@[expose] def jetMap : Lp (V × V × V) 4 S.measure →L[ℝ] Lp (V × V × V) 4 S'.measure :=
  (Lp.operatorMultiplication 4 (P.memLp_jet.toLp _)).comp
    (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul)

theorem jetMap_ae (x : Lp (V × V × V) 4 S.measure) :
    (P.jetMap x : ℂ → V × V × V) =ᵐ[S'.measure] fun z ↦ jetConformal (P.h z) (x (P.ψ z)) := by
  filter_upwards [Lp.operatorMultiplication_ae (P.memLp_jet.toLp _)
      (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul x), P.memLp_jet.coeFn_toLp,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) P.measurable P.C_ne_top P.map_le_smul x] with z h1 h2 h3
  change (Lp.operatorMultiplication 4 (P.memLp_jet.toLp _)
    (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul x) : ℂ → V × V × V) z = _
  rw [h1, h2, h3, Function.comp_apply]

/-- **The target map** `y ↦ (Re h − Im h · J)(y ∘ ψ)`. -/
@[expose] def toLp (J : V →L[ℝ] V) : PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V) S' 4 :=
  (Lp.operatorMultiplication 4 ((P.memLp_target J).toLp _)).comp
    (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul)

theorem toLp_ae (J : V →L[ℝ] V) (y : PolygonLp (V := V) S 4) :
    (P.toLp J y : ℂ → V) =ᵐ[S'.measure] fun z ↦ targetConformal J (P.h z) (y (P.ψ z)) := by
  filter_upwards [Lp.operatorMultiplication_ae ((P.memLp_target J).toLp _)
      (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul y), (P.memLp_target J).coeFn_toLp,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) P.measurable P.C_ne_top P.map_le_smul y] with z h1 h2 h3
  change (Lp.operatorMultiplication 4 ((P.memLp_target J).toLp _)
    (Lp.compOfMapLeSmul ℝ P.measurable P.C_ne_top P.map_le_smul y) : ℂ → V) z = _
  rw [h1, h2, h3, Function.comp_apply]

/-- The pulled-back smooth field (`ξ ∘ ψ` on the surface, `0` elsewhere). -/
@[expose] def pullField (ξ : ℂ → V) : ℂ → V := d'.surface.indicator (ξ ∘ P.ψ)

/-- **The chain rule for the weighted jet**, at every point of the open disc. -/
theorem weightedJet_pullField {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) {z : ℂ}
    (hz : z ∈ openDisc) :
    weightedJet S' d' (P.pullField ξ) z = jetConformal (P.h z) (weightedJet S d ξ (P.ψ z)) := by
  have hψz : P.ψ z ∈ openDisc := P.mapsTo_openDisc hz
  have hzs : z ∈ d'.surface := DiscBoundaryExpansion.openDisc_subset_surface d' hz
  have heq : P.pullField ξ =ᶠ[𝓝 z] ξ ∘ P.ψ := by
    filter_upwards [surface_mem_nhds_of_mem_openDisc d' hz] with w hw
    exact indicator_of_mem hw _
  have hξd : DifferentiableAt ℝ ξ (P.ψ z) :=
    ((hξ _ (DiscBoundaryExpansion.openDisc_subset_surface d hψz)).contDiffAt
      (surface_mem_nhds_of_mem_openDisc d hψz)).differentiableAt (by simp)
  have hψd : HasFDerivAt P.ψ ((ContinuousLinearMap.toSpanSingleton ℂ (P.g z)).restrictScalars ℝ) z :=
    (P.hasDerivAt z hz).hasFDerivAt.restrictScalars ℝ
  have hD : fderiv ℝ (P.pullField ξ) z = (fderiv ℝ ξ (P.ψ z)).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (P.g z)).restrictScalars ℝ) := by
    rw [heq.fderiv_eq]
    exact (hξd.hasFDerivAt.comp z hψd).fderiv
  have hval : P.pullField ξ z = ξ (P.ψ z) := indicator_of_mem hzs _
  have h1 : S'.first z * P.g z = (P.h z).re • S.first (P.ψ z) + (P.h z).im • S.second (P.ψ z) := by
    rw [mul_comm (S'.first z), P.first z hz, mul_eq_re_smul_add_im_smul, P.second z hz]
  have h2 : S'.second z * P.g z =
      (P.h z).re • S.second (P.ψ z) - (P.h z).im • S.first (P.ψ z) := by
    rw [P.second' z hz, P.second z hz, show I * S'.first z * P.g z = I * (P.g z * S'.first z) by ring,
      P.first z hz, I_mul_mul_eq]
  simp only [weightedJet, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d' hz),
    fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d hψz), hD, hval, P.weight z hz,
    map_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, h1, h2, map_add, map_sub, jetConformal_apply]

/-- **Smooth fields go to smooth fields.** -/
theorem jetMap_mapsTo_core :
    MapsTo P.jetMap (polygonCore S d F 4) (polygonCore S' d' F' 4) := by
  rintro x ⟨ξ, hξ, ⟨K, hK, hKs, hsupp⟩, hF, hx⟩
  refine ⟨P.pullField ξ, ?_, ⟨P.φ '' K, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hξ.comp P.smooth P.mapsTo).congr fun z hz ↦ indicator_of_mem hz _
  · exact hK.image_of_continuousOn (P.inv_continuousOn.mono hKs)
  · exact (image_mono hKs).trans (P.inv_mapsTo.image_subset)
  · have hcl : IsClosed (P.φ '' K) := (hK.image_of_continuousOn (P.inv_continuousOn.mono hKs)).isClosed
    refine closure_minimal (fun z hz ↦ ?_) hcl
    have hzs : z ∈ d'.surface := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hne : ξ (P.ψ z) ≠ 0 := by
      intro h0
      exact hz (by rw [pullField, indicator_of_mem hzs]; exact h0)
    exact ⟨P.ψ z, hsupp (subset_tsupport _ hne), P.leftInv hzs⟩
  · intro i z hz
    have hzs : z ∈ d'.surface := side_subset_surface' d' i hz
    obtain ⟨j, hj, hle⟩ := P.side i z hz
    rw [pullField, indicator_of_mem hzs]
    exact hle (hF j _ hj)
  · filter_upwards [P.jetMap_ae x, P.quasiMeasurePreserving.ae hx, ae_mem_polygonOpenDisc S']
      with z h1 h2 hz
    rw [h1, h2, P.weightedJet_pullField hξ hz]

/-- **The pullback of completions** `PolygonW1p S d F 4 → PolygonW1p S' d' F' 4`. -/
@[expose] def toW1p : PolygonW1p S d F 4 →L[ℝ] PolygonW1p S' d' F' 4 :=
  (P.jetMap.comp (PolygonW1p S d F 4).subtypeL).codRestrict (PolygonW1p S' d' F' 4)
    (fun x ↦ PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _ P.jetMap_mapsTo_core
      x.property)

theorem toW1p_val (x : PolygonW1p S d F 4) : (P.toW1p x).val = P.jetMap x.val := rfl

theorem toW1p_ae (x : PolygonW1p S d F 4) :
    ((P.toW1p x).val : ℂ → V × V × V) =ᵐ[S'.measure]
      fun z ↦ jetConformal (P.h z) (x.val (P.ψ z)) :=
  P.jetMap_ae x.val

/-- **Exact intertwining of the literal cap operators.** -/
theorem capOperator_comp_toW1p {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (capOperator S' d' F' J).comp P.toW1p = (P.toLp J).comp (capOperator S d F J) := by
  ext1 x
  apply Lp.ext
  change (capOperator S' d' F' J (P.toW1p x) : ℂ → V) =ᵐ[S'.measure]
    (P.toLp J (capOperator S d F J x) : ℂ → V)
  filter_upwards [capOperator_ae J (P.toW1p x), P.toW1p_ae x, P.toLp_ae J (capOperator S d F J x),
    P.quasiMeasurePreserving.ae (capOperator_ae J x)] with z h1 h2 h3 h4
  rw [h1, h3, h4, h2]
  have h := capSymbol_jetConformal hJ (P.h z) (x.val (P.ψ z))
  rw [capSymbol_apply, capSymbol_apply] at h
  exact h

/-- **A pair of mutually inverse conformal pullbacks.** -/
@[expose] def IsInversePair (Q : ConformalPullback S' d' F' S d F) : Prop :=
  (∀ w ∈ openDisc, P.ψ (Q.ψ w) = w ∧ Q.h w * P.h (Q.ψ w) = 1) ∧
    ∀ z ∈ openDisc, Q.ψ (P.ψ z) = z ∧ P.h z * Q.h (P.ψ z) = 1

variable {P} {Q : ConformalPullback S' d' F' S d F}

theorem toW1p_left (hPQ : P.IsInversePair Q) (x : PolygonW1p S d F 4) : Q.toW1p (P.toW1p x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [Q.toW1p_ae (P.toW1p x), Q.quasiMeasurePreserving.ae (P.toW1p_ae x),
    ae_mem_polygonOpenDisc S] with w h1 h2 hw
  obtain ⟨hψ, hh⟩ := hPQ.1 w hw
  rw [h1, h2, hψ, jetConformal_mul, hh, jetConformal_one, ContinuousLinearMap.id_apply]

theorem toLp_left (hPQ : P.IsInversePair Q) {J : V →L[ℝ] V} (hJ : J * J = -1)
    (y : PolygonLp (V := V) S 4) : Q.toLp J (P.toLp J y) = y := by
  apply Lp.ext
  filter_upwards [Q.toLp_ae J (P.toLp J y), Q.quasiMeasurePreserving.ae (P.toLp_ae J y),
    ae_mem_polygonOpenDisc S] with w h1 h2 hw
  obtain ⟨hψ, hh⟩ := hPQ.1 w hw
  rw [h1, h2, hψ, targetConformal_mul hJ, hh, targetConformal_one, ContinuousLinearMap.id_apply]

theorem IsInversePair.symm (hPQ : P.IsInversePair Q) : Q.IsInversePair P :=
  ⟨hPQ.2, hPQ.1⟩

/-- **The equivalence of completions** given by a pair of inverse conformal pullbacks. -/
@[expose] def equivW1p (hPQ : P.IsInversePair Q) :
    PolygonW1p S d F 4 ≃L[ℝ] PolygonW1p S' d' F' 4 :=
  ContinuousLinearEquiv.equivOfInverse P.toW1p Q.toW1p (toW1p_left hPQ) (toW1p_left hPQ.symm)

/-- **The equivalence of targets** given by a pair of inverse conformal pullbacks. -/
@[expose] def equivLp (hPQ : P.IsInversePair Q) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    PolygonLp (V := V) S 4 ≃L[ℝ] PolygonLp (V := V) S' 4 :=
  ContinuousLinearEquiv.equivOfInverse (P.toLp J) (Q.toLp J) (toLp_left hPQ hJ)
    (toLp_left hPQ.symm hJ)

theorem capOperator_conj (hPQ : P.IsInversePair Q) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    ((equivLp hPQ hJ : PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V) S' 4)).comp
        (capOperator S d F J) =
      (capOperator S' d' F' J).comp (equivW1p hPQ : PolygonW1p S d F 4 →L[ℝ] PolygonW1p S' d' F' 4) :=
  (P.capOperator_comp_toW1p hJ).symm

/-- **Same Fredholm status** of the two literal cap operators. -/
theorem capOperator_isFredholm_iff (hPQ : P.IsInversePair Q) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (capOperator S d F J).IsFredholm ↔ (capOperator S' d' F' J).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (equivW1p hPQ) (equivLp hPQ hJ)
    (capOperator_conj hPQ hJ)

/-- **Same index** of the two literal cap operators. -/
theorem capOperator_index_eq (hPQ : P.IsInversePair Q) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (capOperator S d F J).index = (capOperator S' d' F' J).index := by
  have h : capOperator S' d' F' J = (((equivLp hPQ hJ : PolygonLp (V := V) S 4 →L[ℝ]
      PolygonLp (V := V) S' 4)).comp (capOperator S d F J)).comp
      ((equivW1p hPQ).symm : PolygonW1p S' d' F' 4 →L[ℝ] PolygonW1p S d F 4) := by
    rw [capOperator_conj hPQ hJ]
    ext1 x
    simp
  rw [h, ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_equiv_comp]

end ConformalPullback

end JainFirst.Unconditional.Polygon.Caps.Degree
