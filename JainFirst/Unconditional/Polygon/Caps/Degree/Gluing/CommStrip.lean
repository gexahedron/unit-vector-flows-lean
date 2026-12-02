module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripSide
public import JainFirst.Native.StripAnalysis.Rellich

/-!
# The strip commutators `(1,4)`, `(2,4)` of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): with
`D₁ = Z = stripConstantPrincipal J δ P 4` (`∂_s + J ∂_t`), `D₂ = inCap × outCap` and
`D₄ = Z_in × Z_out` the two constant strip operators,

* `(1,4)`: `Q.a₁₄ ∘ Z − D₄ ∘ R.a₁₄ = (−(sin θ_in)' · value, T₋τ ∘ (−(sin θ_out)' · value))`, a zeroth-order
  term with compactly supported coefficients, compact by the strip Rellich theorem
  (`isCompactOperator_stripGrowingValue_mul_of_vanishing`);
* `(2,4)`: the product of the two cap commutators `inputCapCommutator_isCompact`,
  `outputCapCommutator_isCompact` of `linear-excision` (cut `ρ = 1`), verbatim.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal
  stripConstantPrincipal_ae)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic -/

section Generic

variable {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- A product of compact operators is compact. -/
theorem isCompactOperator_prodMap {f : X₁ →L[ℝ] Y₁} {g : X₂ →L[ℝ] Y₂} (hf : IsCompactOperator f)
    (hg : IsCompactOperator g) : IsCompactOperator (f.prodMap g) := by
  have e : f.prodMap g = (ContinuousLinearMap.inl ℝ Y₁ Y₂).comp (f.comp (ContinuousLinearMap.fst ℝ X₁ X₂)) +
      (ContinuousLinearMap.inr ℝ Y₁ Y₂).comp (g.comp (ContinuousLinearMap.snd ℝ X₁ X₂)) := by
    ext x <;> simp
  rw [e]
  exact ((hf.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).clm_comp (ContinuousLinearMap.inl ℝ Y₁ Y₂)).add
    ((hg.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂)).clm_comp (ContinuousLinearMap.inr ℝ Y₁ Y₂))

/-- A pair of compact operators is compact. -/
theorem isCompactOperator_prod {f : X₁ →L[ℝ] Y₁} {g : X₁ →L[ℝ] Y₂} (hf : IsCompactOperator f)
    (hg : IsCompactOperator g) : IsCompactOperator (f.prod g) := by
  have e : f.prod g = (ContinuousLinearMap.inl ℝ Y₁ Y₂).comp f + (ContinuousLinearMap.inr ℝ Y₁ Y₂).comp g := by
    ext x <;> simp
  rw [e]
  exact (hf.clm_comp (ContinuousLinearMap.inl ℝ Y₁ Y₂)).add (hg.clm_comp (ContinuousLinearMap.inr ℝ Y₁ Y₂))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real function constant outside `[a, b]` has derivative supported in `[a, b]`. -/
theorem deriv_eq_zero_of_const {f : ℝ → ℝ} {a b : ℝ} (hlo : ∀ s ≤ a, f s = f a)
    (hhi : ∀ s ≥ b, f s = f b) {s : ℝ} (hs : s ∉ Icc a b) : deriv f s = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · have hev : f =ᶠ[𝓝 s] fun _ ↦ f a := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact hlo t ht.le
    rw [hev.deriv_eq]
    exact deriv_const _ _
  · have hev : f =ᶠ[𝓝 s] fun _ ↦ f b := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hhi t ht.le
    rw [hev.deriv_eq]
    exact deriv_const _ _

/-- **The value coefficient of a scalar frame** `q ↦ −f'(q.1) • 1`, essentially bounded when `f'` is continuous
with support in `[a, b]`. -/
theorem memLp_top_valueCoeff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hsupp : ∀ s, s ∉ Icc a b → deriv f s = 0) :
    MemLp (fun q : Point ↦ (-deriv f q.1) • ContinuousLinearMap.id ℝ V) ∞ μ ∧
      ∃ C, ∀ q : Point, ‖(-deriv f q.1) • ContinuousLinearMap.id ℝ V‖ ≤ C := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ s, ‖deriv f s‖ ≤ max C 0 := by
    intro s
    by_cases hs : s ∈ Icc a b
    · exact (hC s hs).trans (le_max_left _ _)
    · rw [hsupp s hs, norm_zero]
      exact le_max_right _ _
  have hq : ∀ q : Point, ‖(-deriv f q.1) • ContinuousLinearMap.id ℝ V‖ ≤ max C 0 := by
    intro q
    refine (norm_smul_le (-deriv f q.1) (ContinuousLinearMap.id ℝ V)).trans ?_
    calc ‖-deriv f q.1‖ * ‖ContinuousLinearMap.id ℝ V‖ ≤ max C 0 * 1 := by
          gcongr
          · rw [norm_neg]; exact hb _
          · exact ContinuousLinearMap.norm_id_le
      _ = max C 0 := mul_one _
  refine ⟨memLp_top_of_bound (((hc.comp continuous_fst).neg.smul continuous_const).aestronglyMeasurable)
    (max C 0) (Eventually.of_forall hq), max C 0, hq⟩

end Generic

/-! ### The strip commutators -/

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R

section Comm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  (γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane)
  (γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane)
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

/-- **`D₁`**: the strip body operator `Z = ∂_s + J ∂_t`. -/
abbrev gzD₁ (ci : StripTransverseModel V) (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) :
    StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4 :=
  stripConstantPrincipal (ci.principal 0) δ P 4

/-- **`D₂`**: the two cap operators. -/
abbrev gzD₂ (L L' δ : ℝ) : gzX₂ R γi γo L L' δ →L[ℝ] gzY₂ R V L L' δ :=
  (capOperator (inputCapSobolevData R i₁ L δ) (inputCapDomain d) (inputCapPlanes R γi i₁ L)
    (ci.principal 0)).prodMap
    (capOperator (outputCapSobolevData R L' δ) (outputCapDomain d hn) (outputCapPlanes R γo L')
      (co.principal 0))

/-- **`D₄`**: the two constant strip operators. -/
abbrev gzD₄ (ci co : StripTransverseModel V) (δ : ℝ) : gzX₄ ci co δ →L[ℝ] gzY₄ V :=
  (stripConstantPrincipal (ci.principal 0) δ ci.planes 4).prodMap
    (stripConstantPrincipal (co.principal 0) δ co.planes 4)

/-- **The commutator `(2,4)` is compact**: the product of the two cap commutators of `linear-excision`. -/
theorem gzCommutator₂₄_isCompact :
    IsCompactOperator ((gzA₂₄Y R h K₀in K₀out).comp (gzD₂ R γi γo L L' δ) -
      (gzD₄ ci co δ).comp (gzA₂₄ R γi γo h K₀in K₀out)) := by
  have e : (gzA₂₄Y R h K₀in K₀out).comp (gzD₂ R γi γo L L' δ) -
      (gzD₄ ci co δ).comp (gzA₂₄ R γi γo h K₀in K₀out) =
      ((inputCapReadY R i₁ (h.hρ R) zero_le_one h.hδ K₀in).comp
          (capOperator (inputCapSobolevData R i₁ L δ) (inputCapDomain d) (inputCapPlanes R γi i₁ L)
            (ci.principal 0)) -
        (stripConstantPrincipal (ci.principal 0) δ ci.planes 4).comp
          (inputCapReadX R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in)).prodMap
      ((outputCapReadY R (h.hρ' R) zero_le_one h.hδ K₀out).comp
          (capOperator (outputCapSobolevData R L' δ) (outputCapDomain d hn) (outputCapPlanes R γo L')
            (co.principal 0)) -
        (stripConstantPrincipal (co.principal 0) δ co.planes 4).comp
          (outputCapReadX R co γo (h.hρ' R) zero_le_one h.hδ K₀out)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [e]
  exact isCompactOperator_prodMap
    (inputCapCommutator_isCompact R ci γi i₁ (h.hρ R) zero_le_one h.hδ K₀in le_rfl)
    (outputCapCommutator_isCompact R co γo (h.hρ' R) zero_le_one h.hδ K₀out le_rfl)

theorem gzSinIn_deriv_supp (s : ℝ) (hs : s ∉ Icc (1 : ℝ) 2) : deriv gzSinIn s = 0 :=
  deriv_eq_zero_of_const (fun t ht ↦ by rw [gzSinIn_of_le ht, gzSinIn_of_le le_rfl])
    (fun t ht ↦ by rw [gzSinIn_of_ge ht, gzSinIn_of_ge le_rfl]) hs

theorem gzSinOut_deriv_supp (s : ℝ) (hs : s ∉ Icc (-2 - τ) (-1 - τ)) : deriv (gzSinOut τ) s = 0 :=
  deriv_eq_zero_of_const (fun t ht ↦ by rw [gzSinOut_of_le ht, gzSinOut_of_le le_rfl])
    (fun t ht ↦ by rw [gzSinOut_of_ge ht, gzSinOut_of_ge le_rfl]) hs

omit [FiniteDimensional ℝ V] in
/-- The tail estimate of a compactly supported value coefficient. -/
theorem valueCoeff_tail {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hsupp : ∀ s, s ∉ Icc a b → deriv f s = 0) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ k : ℕ, ∀ᵐ z ∂μ, (k : ℝ) < |z.1| →
        ‖((memLp_top_valueCoeff (V := V) hf hsupp).1.toLp _ : Lp (V →L[ℝ] V) ∞ μ) z‖ ≤ ε k := by
  obtain ⟨C, hC⟩ := (memLp_top_valueCoeff (V := V) hf hsupp).2
  obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
  set ε : ℕ → ℝ := fun k ↦ if k < N then max C 0 else 0 with hε
  refine ⟨ε, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · simp only [hε]
    split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    simp [hε, not_lt.2 hk]
  · filter_upwards [(memLp_top_valueCoeff (V := V) hf hsupp).1.coeFn_toLp] with z hz hk
    rw [hz]
    simp only [hε]
    split_ifs with hkN
    · exact (hC z).trans (le_max_left _ _)
    · have hout : z.1 ∉ Icc a b := by
        intro hm
        have h1 : |z.1| ≤ max |a| |b| := abs_le_max_abs_abs hm.1 hm.2
        have h2 : (N : ℝ) ≤ k := by exact_mod_cast not_lt.1 hkN
        linarith
      simp [hsupp _ hout]

include h in
/-- **The commutator `(1,4)` is compact**: a pair of compactly supported zeroth-order terms. -/
theorem gzCommutator₁₄_isCompact :
    IsCompactOperator ((gzA₁₄Y R h).comp (gzD₁ ci δ P) - (gzD₄ ci co δ).comp (gzA₁₄ R h)) := by
  set J := ci.principal 0
  have hJ : co.principal 0 = J := h.principal_eq
  have hIn := memLp_top_valueCoeff (V := V) contDiff_gzSinIn gzSinIn_deriv_supp
  have hOut := memLp_top_valueCoeff (V := V) (contDiff_gzSinOut τ) (gzSinOut_deriv_supp R)
  obtain ⟨εI, hεI, hlimI, htI⟩ := valueCoeff_tail (V := V) contDiff_gzSinIn gzSinIn_deriv_supp
  obtain ⟨εO, hεO, hlimO, htO⟩ := valueCoeff_tail (V := V) (contDiff_gzSinOut τ) (gzSinOut_deriv_supp R)
  have hK₁ := isCompactOperator_stripGrowingValue_mul_of_vanishing δ h.hδ P (p := 4) (by norm_num)
    (hIn.1.toLp _) εI hεI hlimI htI
  have hK₂ := isCompactOperator_stripGrowingValue_mul_of_vanishing δ h.hδ P (p := 4) (by norm_num)
    (hOut.1.toLp _) εO hεO hlimO htO
  set K₁ : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4 :=
    (Lp.operatorMultiplication 4 (hIn.1.toLp _)).comp (stripGrowingValueL δ P 4)
  set K₂ : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4 :=
    (Lp.operatorMultiplication 4 (hOut.1.toLp _)).comp (stripGrowingValueL δ P 4)
  have hK₁' : IsCompactOperator K₁ := hK₁
  have hK₂' : IsCompactOperator K₂ := hK₂
  have e : (gzA₁₄Y R h).comp (gzD₁ ci δ P) - (gzD₄ ci co δ).comp (gzA₁₄ R h) =
      K₁.prod ((translateY (V := V) h.hδ (-τ)).comp K₂) := by
    refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · apply Lp.ext
      change (zInReadY (V := V) (stripConstantPrincipal J δ P 4 x) -
        stripConstantPrincipal J δ ci.planes 4 (zInRead ci P h.hPi x) : StripLp (E := V) 4) =ᵐ[μ] K₁ x
      filter_upwards [Lp.coeFn_sub (zInReadY (V := V) (stripConstantPrincipal J δ P 4 x))
          (stripConstantPrincipal J δ ci.planes 4 (zInRead ci P h.hPi x)),
        zInReadY_ae (V := V) (stripConstantPrincipal J δ P 4 x), stripConstantPrincipal_ae J δ P 4 x,
        stripConstantPrincipal_ae J δ ci.planes 4 (zInRead ci P h.hPi x), zInRead_ae ci P h.hPi (δ := δ) x,
        opMul_ae hIn.1 (stripGrowingValueL δ P 4 x),
        stripGrowingValueL_ae δ P 4 x] with q e0 e1 e2 e3 e4 e5 e6
      change _ = ((Lp.operatorMultiplication 4 (hIn.1.toLp _) (stripGrowingValueL δ P 4 x) : Point → V) q)
      rw [e0, Pi.sub_apply, e1, e2, e3, e4, e5, e6, sframe_jet contDiff_gzSinIn]
      simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply]
      module
    · apply Lp.ext
      change (zOutReadY R h.hδ (stripConstantPrincipal J δ P 4 x) -
        stripConstantPrincipal (co.principal 0) δ co.planes 4 (zOutRead R co P h.hPo h.hδ x) :
          StripLp (E := V) 4) =ᵐ[μ] translateY (V := V) h.hδ (-τ) (K₂ x)
      filter_upwards [Lp.coeFn_sub (zOutReadY R h.hδ (stripConstantPrincipal J δ P 4 x))
          (stripConstantPrincipal (co.principal 0) δ co.planes 4 (zOutRead R co P h.hPo h.hδ x)),
        zOutReadY_ae R h.hδ (stripConstantPrincipal J δ P 4 x),
        ae_stripShift (-τ) (stripConstantPrincipal_ae J δ P 4 x),
        stripConstantPrincipal_ae (co.principal 0) δ co.planes 4 (zOutRead R co P h.hPo h.hδ x),
        zOutRead_ae R co P h.hPo h.hδ x, translateY_ae (V := V) h.hδ (-τ) (K₂ x),
        ae_stripShift (-τ) (opMul_ae hOut.1 (stripGrowingValueL δ P 4 x)),
        ae_stripShift (-τ) (stripGrowingValueL_ae δ P 4 x)] with q e0 e1 e2 e3 e4 e5 e6 e7
      rw [e0, Pi.sub_apply, e1, e2, e3, e4, e5]
      change _ = shiftWeight δ (-τ) q • ((Lp.operatorMultiplication 4 (hOut.1.toLp _)
        (stripGrowingValueL δ P 4 x) : Point → V) (stripShift (-τ) q))
      rw [e6, e7, ← sframe_gzSinOut_jet_shift τ q, sframe_jet (contDiff_gzSinOut τ), hJ]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, ContinuousLinearMap.id_apply]
      module
  rw [e]
  exact isCompactOperator_prod hK₁' (hK₂'.clm_comp (translateY (V := V) h.hδ (-τ)))

end Comm

end JainFirst.Unconditional.Polygon.Caps.Degree
