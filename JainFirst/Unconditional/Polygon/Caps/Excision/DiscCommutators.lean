module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentities
import all JainFirst.DiscSobolev

/-!
# The disc commutators of the excision (node `linear-excision`, item 5, half of LE-4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156): the
excision commutator `f ∘ (D₁ × D₂) − (D₃ × D₄) ∘ e` is compact because each local commutator
`Q.aⱼₖ ∘ Dⱼ − Dₖ ∘ R.aⱼₖ` is a value-slot term carrying only derivatives of the cutoffs. Here the two
commutators with the glued closed-disc operator `D₃ = excisionOperator M γ c` (McDuff–Salamon,
*J-holomorphic curves*, 2nd ed., Theorem C.1.10):

* `discCommutator₁₃_pointwise`: at an open-disc point, for every jet `a`, the principal parts cancel
  EXACTLY by the conjugation identity `excision_polygon_conj` (applied to the affine field with the
  Euclidean jet of `a`), the zeroth-order coefficient `excisionCoefficientFun` cancels on the truncated
  polygon and vanishes with `β` off it; what remains is `−∂̄β · G e₁`;
* `discCommutator₁₃_ae` (a.e. formula, value slot only) and **`discCommutator₁₃_isCompact`**: the
  commutator equals `Lp.operatorMultiplication (−∂̄β) ∘ valueL ∘ (forward transplant with the wider
  cutoff of the depths `ρ + 1`)`, compact by the disc Rellich theorem
  `DiscSobolev.isCompactOperator_valueL`;
* the same for the caps: `discCommutator₂₃_pointwise` (`excision_cap_conj`, no zeroth-order term on the
  support of `σ_k`), `discCommutator₂₃_ae`, **`discCommutator₂₃_isCompact`** (wider cutoff with depths
  `ρ − 1`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic: the value-slot multiplier of a cutoff derivative -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `∂̄` of a real function with derivative `ℓ`: `½ (ℓ 1 + i ℓ i)`. -/
@[expose] def dbarScalar (ℓ : ℂ →L[ℝ] ℝ) : ℂ := (2 : ℂ)⁻¹ * ((ℓ 1 : ℂ) + I * (ℓ I : ℂ))

/-- `∂̄ (χ y) = (∂̄χ) y` for a constant vector `y`. -/
theorem conjWirtingerPartL_smulRight (ℓ : ℂ →L[ℝ] ℝ) (y : E) :
    conjWirtingerPartL (ℓ.smulRight y) = dbarScalar ℓ • y := by
  rw [conjWirtingerPartL_apply', dbarScalar, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, mul_smul, add_smul, mul_smul, Complex.coe_smul,
    Complex.coe_smul]

@[simp] theorem dbarScalar_zero : dbarScalar 0 = 0 := by simp [dbarScalar]

theorem continuous_dbarScalar : Continuous (dbarScalar) := by
  unfold dbarScalar
  fun_prop

/-- An essentially bounded multiplier `s • id` on a compact set. -/
theorem exists_dbarMultiplier {K : Set ℂ} (hK : IsCompact K) {s : ℂ → ℂ} (hs : ContinuousOn s K) :
    ∃ m : DiscLp (E →L[ℝ] E) ∞, (m : ℂ → E →L[ℝ] E) =ᵐ[discMeasure]
      K.indicator (fun z ↦ s z • ContinuousLinearMap.id ℝ E) :=
  ⟨(memLp_top_indicator_clm hK discMeasure (hs.smul continuousOn_const)).toLp _,
    MemLp.coeFn_toLp _⟩

variable [FiniteDimensional ℂ E]

/-- **Rellich**: a bounded multiplication of the value of a disc transplant is compact. -/
theorem isCompactOperator_mult_value {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : DiscLp (E →L[ℝ] E) ∞) {hp : (2 : ℝ≥0) < 4} {Λ : Circle → Submodule ℝ E}
    (T : Y →L[ℝ] boundarySubmodule hp id Λ) :
    IsCompactOperator ((Lp.operatorMultiplication ((4 : ℝ≥0) : ℝ≥0∞) m).comp
      ((valueL (E := E) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp
        ((boundarySubmodule hp id Λ).subtypeL.comp T))) :=
  (isCompactOperator_valueL.comp_clm _).clm_comp _

omit [FiniteDimensional ℂ E] in
/-- The weak `∂̄` of a disc field is the conjugate Wirtinger part of its weak derivative. -/
theorem dbarL_ae' [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : DiscW1p E p) :
    (dbarL u : ℂ → E) =ᵐ[discMeasure] fun z ↦ conjWirtingerPartL (derivativeL u z) :=
  (conjWirtingerPartL (E := E)).coeFn_compLpL (derivativeL u)

/-- A finite sum of compact operators is compact. -/
theorem isCompactOperator_finset_sum {ι Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (s : Finset ι) (T : ι → Y →L[ℝ] Z)
    (h : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator ((∑ i ∈ s, T i : Y →L[ℝ] Z) : Y → Z) := by
  refine Finset.sum_induction T (fun A : Y →L[ℝ] Z ↦ IsCompactOperator A) (fun A B hA hB ↦ ?_) ?_ h
  · exact hA.add hB
  · exact isCompactOperator_zero

end Generic

/-! ### The selected commutators -/

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "ΛH" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ

variable {a : ΛH} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "W₄" => DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

section Pointwise

variable {L : ℝ} (c : ExcisionCut M L)

/-- The affine field with a prescribed value and derivative at a point. -/
theorem exists_affine_field (w : ℂ) (j : Fibre × (ℂ →L[ℝ] Fibre)) :
    ∃ ξ : ℂ → Fibre, DifferentiableAt ℝ ξ w ∧ ξ w = j.1 ∧ fderiv ℝ ξ w = j.2 := by
  have h : HasFDerivAt (fun y ↦ j.1 + (j.2 y - j.2 w)) j.2 w :=
    ((j.2.hasFDerivAt).sub_const (j.2 w)).const_add j.1
  exact ⟨fun y ↦ j.1 + (j.2 y - j.2 w), h.differentiableAt, by simp, h.fderiv⟩

/-- **The polygon commutator, pointwise**: at an open-disc point and for every jet, the principal
parts cancel by `excision_polygon_conj`, the coefficient by its support, and only the value term
`−(∂̄β) G e₁` of the cutoff derivative remains (`e₁ = (Sₕ.weight)⁻¹ a.1` the value of the jet). -/
theorem discCommutator₁₃_pointwise {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    excisionPolyCutoff M c w • excisionTarget M w (selectedDeepRow M w a) -
        (conjWirtingerPartL (discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) w a) +
          excisionCoefficientFun M c w (discForwardValue (Sₕ) (excisionPolyField M c) w a)) =
      -(dbarScalar (fderiv ℝ (excisionPolyCutoff M c) w) •
        excisionGauge M w (((Sₕ).weight w)⁻¹ • a.1)) := by
  have hS := selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn)
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hβd : DifferentiableAt ℝ (excisionPolyCutoff M c) w :=
    (contDiffAt_bodyCutoffOf hw).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (excisionGauge M) w :=
    ((contDiffOn_excisionGauge M w hwS).contDiffAt hns).differentiableAt (by simp)
  have hΦD : fderiv ℝ (excisionPolyField M c) w =
      excisionPolyCutoff M c w • fderiv ℝ (excisionGauge M) w +
        (fderiv ℝ (excisionPolyCutoff M c) w).smulRight (excisionGauge M w) :=
    fderiv_fun_smul hβd hGd
  have hrec : (Sₕ).weight w • ((polygonEuclideanJetCoefficient (Sₕ) w a).1,
      (polygonEuclideanJetCoefficient (Sₕ) w a).2 ((Sₕ).first w),
      (polygonEuclideanJetCoefficient (Sₕ) w a).2 ((Sₕ).second w)) = a :=
    weightedSlots_polygonEuclideanJetCoefficient hS hwS a
  have he1 : (polygonEuclideanJetCoefficient (Sₕ) w a).1 = ((Sₕ).weight w)⁻¹ • a.1 := by
    rw [polygonEuclideanJetCoefficient_apply]
    rfl
  have hdfd : discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) w a =
      excisionPolyCutoff M c w • ((fderiv ℝ (excisionGauge M) w).flip
          (polygonEuclideanJetCoefficient (Sₕ) w a).1 +
        (excisionGauge M w).comp (polygonEuclideanJetCoefficient (Sₕ) w a).2) +
      (fderiv ℝ (excisionPolyCutoff M c) w).smulRight
        (excisionGauge M w (polygonEuclideanJetCoefficient (Sₕ) w a).1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [discForwardDeriv_apply, fderivWithin_of_mem_nhds hns, hΦD]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, smul_add]
    abel
  have hdfv : discForwardValue (Sₕ) (excisionPolyField M c) w a =
      excisionPolyCutoff M c w • excisionGauge M w (polygonEuclideanJetCoefficient (Sₕ) w a).1 :=
    rfl
  obtain ⟨ξ, hξd, hξw, hξD⟩ := exists_affine_field w (polygonEuclideanJetCoefficient (Sₕ) w a)
  have hjet : weightedJet (Sₕ) d₀.val ξ w = a := by
    rw [weightedJet, fderivWithin_of_mem_nhds hns, hξw, hξD]
    exact hrec
  have hconj := excision_polygon_conj M hw hξd
  rw [hjet, hξw, fderiv_clm_apply hGd hξd, hξw, hξD] at hconj
  rw [hdfd, hdfv, ← he1, map_add, map_smul, conjWirtingerPartL_smulRight]
  by_cases ht : w ∈ excisionTruncated M c
  · rw [excisionCoefficientFun_of_mem M c ht, map_smul, ← hconj, smul_add]
    abel_nf
  · have hk : ∃ k, c.ρ k + 1 ≤ (Rh).endDepth k w := by
      by_contra hc
      push Not at hc
      exact ht ⟨hw, hc⟩
    obtain ⟨k, hk⟩ := hk
    have hβ0 : excisionPolyCutoff M c w = 0 := bodyCutoffOf_eq_zero_of_deep hk
    rw [excisionCoefficientFun_eq_zero_of_not_mem M c ht, hβ0]
    simp

end Pointwise

/-! ### The polygon commutator `(1,3)` -/

section Polygon

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The commutator `(1,3)` almost everywhere**: `Q.a₁₃ ∘ D₁ − D₃ ∘ R.a₁₃` is the value term
`−(∂̄β) G e₁` of the polygon cutoff (`e₁ = (Sₕ.weight)⁻¹ (ξ jet).1` the value of the field). -/
theorem discCommutator₁₃_ae (v : M.W) :
    (((discA₁₃Y M c).comp (selectedDeepOperator M) -
        (excisionOperator M γ c).comp (discA₁₃ M γ c)) v : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun w ↦ -(dbarScalar (fderiv ℝ (excisionPolyCutoff M c) w) •
        excisionGauge M w (((Sₕ).weight w)⁻¹ • (v.val w).1)) := by
  have hacP : discMeasure ≪ (Sₕ).measure :=
    polygonVolume_absolutelyContinuous (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
  filter_upwards [Lp.coeFn_sub (discA₁₃Y M c (selectedDeepOperator M v))
      (excisionOperator M γ c (discA₁₃ M γ c v)),
    discA₁₃Y_ae M c (selectedDeepOperator M v), hacP.ae_eq ((selectedDeep_spec M).2.2.1 v),
    boundaryDbarAddL_ae two_lt_four id (circlePlanes (excisionLoop M γ c)) (excisionCoefficient M c)
      (discA₁₃ M γ c v),
    dbarL_ae' ((discA₁₃ M γ c v : discSourceSpace M γ c) : W₄),
    excisionCoefficient_ae M c, discA₁₃_value M γ c v, discA₁₃_deriv M γ c v,
    ae_restrict_mem isOpen_ball.measurableSet] with w e1 e2 e3 e4 e5 e6 e7 e8 hw
  have h1 : (discA₁₃Y M c (selectedDeepOperator M v) : ℂ → Fin rk → ℂ) w =
      excisionPolyCutoff M c w • excisionTarget M w (selectedDeepRow M w (v.val w)) :=
    e2.trans (congrArg (fun y ↦ excisionPolyCutoff M c w • excisionTarget M w y) e3)
  have h2 : (excisionOperator M γ c (discA₁₃ M γ c v) : ℂ → Fin rk → ℂ) w =
      conjWirtingerPartL (discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) w (v.val w)) +
        excisionCoefficientFun M c w (discForwardValue (Sₕ) (excisionPolyField M c) w (v.val w)) :=
    e4.trans (congrArg₂ (· + ·) (e5.trans (congrArg _ e8))
      ((congrArg (fun T : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) ↦
        T (valueL ((discA₁₃ M γ c v : discSourceSpace M γ c) : W₄) w)) e6).trans
          (congrArg (excisionCoefficientFun M c w) e7)))
  exact e1.trans ((congrArg₂ (· - ·) h1 h2).trans (discCommutator₁₃_pointwise M c hw (v.val w)))

/-- The polygon cutoff of the depths `ρ + 1`: `1` on the polygon region of the cut. -/
abbrev excisionWideCutoff : ℂ → ℝ := bodyCutoffOf (Rh) fun k ↦ c.ρ k + 1

theorem exists_discWide₁₃ :
    ∃ T : M.W →L[ℝ] boundarySubmodule two_lt_four id
        (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))),
      ∀ v : M.W, valueL ((T v : boundarySubmodule two_lt_four id
          (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))) : W₄) =ᵐ[discMeasure]
        fun w ↦ discForwardValue (Sₕ) (fun y ↦ excisionWideCutoff M c y • excisionGauge M y) w
          (v.val w) := by
  obtain ⟨T, hT, -⟩ := exists_discForward (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀)
    (hn := hn)) (((contDiffOn_bodyCutoffOf (R := Rh) (ρ := fun k ↦ c.ρ k + 1)).mono
      (surface_subset_closedBall _)).smul (contDiffOn_excisionGauge M))
    (isCompact_bodyRegionOf (R := Rh) (ρ := fun k ↦ c.ρ k + 1))
    (bodyRegionOf_subset (R := Rh) (ρ := fun k ↦ c.ρ k + 1))
    (fun w hw ↦ by simp [bodyCutoffOf_eq_zero_of_not_mem hw]) two_lt_four
    (Λ := fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))) (fun _ _ _ _ _ ↦ Submodule.mem_top)
  exact ⟨T, hT⟩

theorem continuousOn_excisionPolyDbar :
    ContinuousOn (fun w ↦ -dbarScalar (fderivWithin ℝ (excisionPolyCutoff M c) d₀.val.surface w))
      d₀.val.surface :=
  (continuous_dbarScalar.comp_continuousOn
    (((contDiffOn_excisionPolyCutoff M c).mono (surface_subset_closedBall _)).continuousOn_fderivWithin
      d₀.val.uniqueDiffOn_surface (by simp))).neg

set_option synthInstance.maxHeartbeats 400000 in
/-- **The commutator `(1,3)` is compact** (half of LE-4): it is a bounded multiplication of the value
of a disc transplant, compact by the disc Rellich theorem. -/
theorem discCommutator₁₃_isCompact :
    IsCompactOperator ((discA₁₃Y M c).comp (selectedDeepOperator M) -
      (excisionOperator M γ c).comp (discA₁₃ M γ c)) := by
  obtain ⟨T, hT⟩ := exists_discWide₁₃ M c
  obtain ⟨m, hm⟩ := exists_dbarMultiplier (E := Fin rk → ℂ)
    (isCompact_bodyRegionOf (R := Rh) (ρ := c.ρ))
    ((continuousOn_excisionPolyDbar M c).mono (bodyRegionOf_subset (R := Rh) (ρ := c.ρ)))
  have heq : (discA₁₃Y M c).comp (selectedDeepOperator M) -
      (excisionOperator M γ c).comp (discA₁₃ M γ c) =
      (Lp.operatorMultiplication ((4 : ℝ≥0) : ℝ≥0∞) m).comp
        ((valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp
          ((boundarySubmodule two_lt_four id
            (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))).subtypeL.comp T)) := by
    refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
    filter_upwards [discCommutator₁₃_ae M γ c v, Lp.operatorMultiplication_ae m
        (valueL ((T v : boundarySubmodule two_lt_four id
          (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))) : W₄)), hm, hT v,
      ae_restrict_mem isOpen_ball.measurableSet] with w e1 e2 e3 e4 hw
    refine e1.trans (Eq.trans ?_ e2.symm)
    change _ = (m : ℂ → (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) w
      (valueL ((T v : boundarySubmodule two_lt_four id
        (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))) : W₄) w)
    rw [e3, e4, discForwardValue_eq]
    have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
    by_cases hr : w ∈ bodyRegionOf (Rh) c.ρ
    · have h1 : excisionWideCutoff M c w = 1 :=
        bodyCutoffOf_eq_one hr.1 fun k ↦ hr.2 k
      rw [indicator_of_mem hr, fderivWithin_of_mem_nhds hns]
      simp [h1, neg_smul]
      exact smul_comm (dbarScalar (fderiv ℝ (excisionPolyCutoff M c) w)) (((Sₕ).weight w)⁻¹) _
    · have h0 : fderiv ℝ (excisionPolyCutoff M c) w = 0 := by
        rw [(bodyCutoffOf_eventually_zero hw hr).fderiv_eq]
        exact fderiv_const_apply _
      rw [indicator_of_notMem hr, h0]
      simp
  rw [heq]
  exact isCompactOperator_mult_value m T

end Polygon

/-! ### The cap commutator `(2,3)` -/

section CapPointwise

variable {L : ℝ} (c : ExcisionCut M L)

/-- **The cap commutator, pointwise** (cap `k`): the principal parts cancel by `excision_cap_conj`;
only the value term `−(∂̄σ_k) Ĝ_k e₁` of the cutoff derivative remains. -/
theorem discCommutator₂₃_pointwise (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    excisionCapCutoff M c k w • excisionCapTarget M L k w
        (a.2.1 + (selectedEndModel M k).c.principal 0 a.2.2) -
      conjWirtingerPartL (discForwardDeriv (excisionCapData d₀ hn (δ⋆) L k)
        (excisionCapDomain d₀ hn k) (excisionCapField M c k) w a) =
      -(dbarScalar (fderiv ℝ (excisionCapCutoff M c k) w) •
        excisionCapGauge M k (((excisionCapData d₀ hn (δ⋆) L k).weight w)⁻¹ • a.1)) := by
  have hS := capDataₖ_valid M c k
  have hwS : w ∈ (excisionCapDomain d₀ hn k).surface := openDisc_mem_capSurface k hw
  have hns : (excisionCapDomain d₀ hn k).surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hσd : DifferentiableAt ℝ (excisionCapCutoff M c k) w :=
    (contDiffAt_capCutoffOf k hw).differentiableAt (by simp)
  have hΦD : fderiv ℝ (excisionCapField M c k) w =
      (fderiv ℝ (excisionCapCutoff M c k) w).smulRight (excisionCapGauge M k) :=
    fderiv_smul_const hσd (excisionCapGauge M k)
  have hrec : (excisionCapData d₀ hn (δ⋆) L k).weight w •
      ((polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).1,
      (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).2
        ((excisionCapData d₀ hn (δ⋆) L k).first w),
      (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).2
        ((excisionCapData d₀ hn (δ⋆) L k).second w)) = a :=
    weightedSlots_polygonEuclideanJetCoefficient hS hwS a
  have he1 : (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).1 =
      ((excisionCapData d₀ hn (δ⋆) L k).weight w)⁻¹ • a.1 := by
    rw [polygonEuclideanJetCoefficient_apply]
    rfl
  have hdfd : discForwardDeriv (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k)
      (excisionCapField M c k) w a =
      excisionCapCutoff M c k w • (excisionCapGauge M k).comp
          (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).2 +
        (fderiv ℝ (excisionCapCutoff M c k) w).smulRight
          (excisionCapGauge M k (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [discForwardDeriv_apply, fderivWithin_of_mem_nhds hns, hΦD]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    abel_nf
  obtain ⟨ξ, hξd, hξw, hξD⟩ :=
    exists_affine_field w (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a)
  have hjet : weightedJet (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) ξ w = a := by
    rw [weightedJet, fderivWithin_of_mem_nhds hns, hξw, hξD]
    exact hrec
  have hconj := excision_cap_conj M c.L_nonneg k hw hξd
  have hfd : fderiv ℝ (fun y ↦ excisionCapGauge M k (ξ y)) w = (excisionCapGauge M k).comp
      (polygonEuclideanJetCoefficient (excisionCapData d₀ hn (δ⋆) L k) w a).2 := by
    rw [← hξD]
    exact ((excisionCapGauge M k).hasFDerivAt.comp w hξd.hasFDerivAt).fderiv
  rw [hjet, hfd, capSymbol_apply] at hconj
  rw [hdfd, ← he1, map_add (conjWirtingerPartL (E := Fin rk → ℂ)),
    map_smul (conjWirtingerPartL (E := Fin rk → ℂ)), conjWirtingerPartL_smulRight, hconj]
  abel

/-- No zeroth-order term on the support of a cap cutoff. -/
theorem excisionCoefficientFun_capField (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (y : Fibre) : excisionCoefficientFun M c w (excisionCapField M c k w y) = 0 := by
  by_cases hσ : excisionCapCutoff M c k w = 0
  · change excisionCoefficientFun M c w (excisionCapCutoff M c k w • excisionCapGauge M k y) = 0
    rw [hσ, zero_smul, map_zero]
  · have hk : c.ρ k < (Rh).endDepth k w := by
      by_contra hle
      exact hσ (capCutoffOf_eq_zero_of_le (openDisc_subset_surface' hw) (not_lt.1 hle))
    rw [excisionCoefficientFun_eq_zero_of_cap M c hk, zero_apply]

end CapPointwise

/-! ### `(2,3)`: almost everywhere and compactness -/

section CapCommutator

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The derivative formula of `R.a₂₃`**: the sum over the caps. -/
theorem discA₂₃_deriv (η : capSourceSpace M L γ) :
    derivativeL ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
          (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (excisionCapField M c 0) z
          (η.1.val z) +
        ∑ j : Fin n, discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
          (excisionCapField M c j.succ) z ((η.2 j).val z) := by
  have hC : ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =
      ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) +
        ∑ j, ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) :=
    (congrArg Subtype.val (discA₂₃_apply M γ c η)).trans ((Submodule.coe_add _ _).trans
      (congrArg (_ + ·) (Submodule.coe_sum _ _ _)))
  have hV : derivativeL ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =
      derivativeL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) +
        ∑ j, derivativeL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) :=
    (congrArg derivativeL hC).trans
      ((map_add (derivativeL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _).trans
        (congrArg (_ + ·) (map_sum (derivativeL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _)))
  refine (EventuallyEq.of_eq (congrArg (fun f : DiscLp (ℂ →L[ℝ] (Fin rk → ℂ)) ((4 : ℝ≥0) : ℝ≥0∞) ↦
    (f : ℂ → ℂ →L[ℝ] (Fin rk → ℂ))) hV)).trans ?_
  filter_upwards [Lp.coeFn_add (derivativeL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄))
      (∑ j, derivativeL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      derivativeL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄),
    discA₂₃Out_deriv M γ c η.1, ae_all_iff.2 fun j ↦ discA₂₃In_deriv M γ c j (η.2 j)]
    with w h1 h2 h3 h4
  exact h1.trans (congrArg₂ (· + ·) h3 (h2.trans (Finset.sum_congr rfl fun j _ ↦ h4 j)))

theorem discCommutator₂₃_pointwise_out {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w
        (a.2.1 + (selectedEndModel M 0).c.principal 0 a.2.2) -
      conjWirtingerPartL (discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (excisionCapField M c 0) w a) =
      -(dbarScalar (fderiv ℝ (excisionCapCutoff M c 0) w) •
        excisionCapGauge M 0 (((outputCapSobolevData (Rh) L (δ⋆)).weight w)⁻¹ • a.1)) := by
  have h := discCommutator₂₃_pointwise M c 0 hw a
  rw [excisionCapData_zero, excisionCapDomain_zero] at h
  exact h

theorem discCommutator₂₃_pointwise_in (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Jet) :
    excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w
        (a.2.1 + (selectedEndModel M j.succ).c.principal 0 a.2.2) -
      conjWirtingerPartL (discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆))
        (inputCapDomain d₀.val) (excisionCapField M c j.succ) w a) =
      -(dbarScalar (fderiv ℝ (excisionCapCutoff M c j.succ) w) •
        excisionCapGauge M j.succ (((inputCapSobolevData (Rh) j.succ L (δ⋆)).weight w)⁻¹ • a.1)) := by
  have h := discCommutator₂₃_pointwise M c j.succ hw a
  rw [excisionCapData_succ, excisionCapDomain_succ] at h
  exact h

/-- **The cap commutator, pointwise, all caps at once** (the coefficient vanishes on the cap values). -/
theorem discCommutator₂₃_pointwise_all {w : ℂ} (hw : w ∈ Floer.openDisc) (a₀ : Jet)
    (as : Fin n → Jet) :
    (excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w
          (a₀.2.1 + (selectedEndModel M 0).c.principal 0 a₀.2.2) +
        ∑ j : Fin n, excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w
          ((as j).2.1 + (selectedEndModel M j.succ).c.principal 0 (as j).2.2)) -
      (conjWirtingerPartL (discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (excisionCapField M c 0) w a₀ +
          ∑ j : Fin n, discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
            (excisionCapField M c j.succ) w (as j)) +
        excisionCoefficientFun M c w
          (discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) w a₀ +
            ∑ j : Fin n, discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆))
              (excisionCapField M c j.succ) w (as j))) =
      -(dbarScalar (fderiv ℝ (excisionCapCutoff M c 0) w) •
          excisionCapGauge M 0 (((outputCapSobolevData (Rh) L (δ⋆)).weight w)⁻¹ • a₀.1)) +
        ∑ j : Fin n, -(dbarScalar (fderiv ℝ (excisionCapCutoff M c j.succ) w) •
          excisionCapGauge M j.succ (((inputCapSobolevData (Rh) j.succ L (δ⋆)).weight w)⁻¹ •
            (as j).1)) := by
  have hB : excisionCoefficientFun M c w
      (discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) w a₀ +
        ∑ j : Fin n, discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆))
          (excisionCapField M c j.succ) w (as j)) = 0 := by
    rw [map_add (excisionCoefficientFun M c w), map_sum (excisionCoefficientFun M c w),
      discForwardValue_apply, excisionCoefficientFun_capField M c 0 hw, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [discForwardValue_apply, excisionCoefficientFun_capField M c j.succ hw]
  rw [hB, add_zero, map_add (conjWirtingerPartL (E := Fin rk → ℂ)),
    map_sum (conjWirtingerPartL (E := Fin rk → ℂ)), ← discCommutator₂₃_pointwise_out M c hw a₀,
    Finset.sum_congr rfl fun j _ ↦ (discCommutator₂₃_pointwise_in M c j hw (as j)).symm,
    Finset.sum_sub_distrib]
  abel

set_option synthInstance.maxHeartbeats 400000 in
/-- **The commutator `(2,3)` almost everywhere**: `Q.a₂₃ ∘ D₂ − D₃ ∘ R.a₂₃` is the sum over the caps of
the value terms `−(∂̄σ_k) Ĝ_k e₁^k` of the cap cutoffs. -/
theorem discCommutator₂₃_ae (η : capSourceSpace M L γ) :
    (((discA₂₃Y M c).comp (capOperator₂ M L γ) -
        (excisionOperator M γ c).comp (discA₂₃ M γ c)) η : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun w ↦ -(dbarScalar (fderiv ℝ (excisionCapCutoff M c 0) w) •
          excisionCapGauge M 0 (((outputCapSobolevData (Rh) L (δ⋆)).weight w)⁻¹ • (η.1.val w).1)) +
        ∑ j : Fin n, -(dbarScalar (fderiv ℝ (excisionCapCutoff M c j.succ) w) •
          excisionCapGauge M j.succ (((inputCapSobolevData (Rh) j.succ L (δ⋆)).weight w)⁻¹ •
            ((η.2 j).val w).1)) := by
  have hacO : discMeasure ≪ (outputCapSobolevData (Rh) L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (outputCapData_valid M c)
  have hacI (j : Fin n) : discMeasure ≪ (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (inputCapData_valid M c j)
  filter_upwards [Lp.coeFn_sub (discA₂₃Y M c (capOperator₂ M L γ η))
      (excisionOperator M γ c (discA₂₃ M γ c η)),
    discA₂₃Y_ae M c (capOperator₂ M L γ η),
    hacO.ae_eq (selectedOutputCapOperator_ae M L γ.out η.1),
    ae_all_iff.2 fun j ↦ (hacI j).ae_eq (selectedInputCapOperator_ae M j.succ L (γ.inp j) (η.2 j)),
    boundaryDbarAddL_ae two_lt_four id (circlePlanes (excisionLoop M γ c)) (excisionCoefficient M c)
      (discA₂₃ M γ c η),
    dbarL_ae' ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄),
    excisionCoefficient_ae M c, discA₂₃_value M γ c η, discA₂₃_deriv M γ c η,
    ae_restrict_mem isOpen_ball.measurableSet] with w e1 e2 e3 e4 e5 e6 e7 e8 e9 hw
  have hQ : (discA₂₃Y M c (capOperator₂ M L γ η) : ℂ → Fin rk → ℂ) w =
      excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w
          ((η.1.val w).2.1 + (selectedEndModel M 0).c.principal 0 (η.1.val w).2.2) +
        ∑ j : Fin n, excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w
          (((η.2 j).val w).2.1 + (selectedEndModel M j.succ).c.principal 0 ((η.2 j).val w).2.2) :=
    e2.trans (congrArg₂ (· + ·)
      (congrArg (fun y ↦ excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w y) e3)
      (Finset.sum_congr rfl fun j _ ↦ congrArg (fun y ↦ excisionCapCutoff M c j.succ w •
        excisionCapTarget M L j.succ w y) (e4 j)))
  have hD : (excisionOperator M γ c (discA₂₃ M γ c η) : ℂ → Fin rk → ℂ) w =
      conjWirtingerPartL (discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (excisionCapField M c 0) w
            (η.1.val w) +
          ∑ j : Fin n, discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
            (excisionCapField M c j.succ) w ((η.2 j).val w)) +
        excisionCoefficientFun M c w
          (discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) w (η.1.val w) +
            ∑ j : Fin n, discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆))
              (excisionCapField M c j.succ) w ((η.2 j).val w)) :=
    e5.trans (congrArg₂ (· + ·) (e6.trans (congrArg _ e9))
      ((congrArg (fun T : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) ↦
        T (valueL ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) w)) e7).trans
          (congrArg (excisionCoefficientFun M c w) e8)))
  exact e1.trans ((congrArg₂ (· - ·) hQ hD).trans (discCommutator₂₃_pointwise_all M c hw _ _))

end CapCommutator

/-! ### `(2,3)` is compact -/

section CapCompact

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

/-- The cap cutoff of the depths `ρ − 1`: `1` on the cap region of the cut. -/
abbrev excisionWideCapCutoff (k : Fin (n + 1)) : ℂ → ℝ := capCutoffOf (Rh) (fun k ↦ c.ρ k - 1) k

theorem wideCut_pos : ∀ k, 0 < c.ρ k - 1 := fun k ↦ by linarith [c.four_lt k]

omit M in
/-- Every cap region of the selected radii lies in the cap surface. -/
theorem capRegionOf_subset_capSurface' (ρ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    capRegionOf (Rh) ρ k ⊆ (excisionCapDomain d₀ hn k).surface := by
  intro w hw
  obtain ⟨hwb, hwj⟩ := capRegionOf_subset hw
  refine mem_surface_iff'.2 ⟨hwb, fun j ↦ ?_⟩
  cases k using Fin.cases with
  | zero =>
    rw [show (excisionCapDomain d₀ hn 0).puncture j =
      d₀.val.puncture (firstInput ((by decide : (1 : ℕ) ≤ 2).trans hn)) from rfl]
    exact hwj _ (Fin.succ_ne_zero _)
  | succ i =>
    rw [show (excisionCapDomain d₀ hn i.succ).puncture j = d₀.val.puncture 0 from rfl]
    exact hwj 0 (Fin.succ_ne_zero i).symm

include c in
/-- The forward transplant of cap `k` with the wider cutoff into the full-plane disc space. -/
theorem exists_discCapWide (k : Fin (n + 1)) {F : Fin 1 → ℂ → Submodule ℝ Fibre} :
    ∃ T : PolygonW1p (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) F 4 →L[ℝ]
        boundarySubmodule two_lt_four id (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))),
      ∀ v, valueL ((T v : boundarySubmodule two_lt_four id
          (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))) : W₄) =ᵐ[discMeasure]
        fun w ↦ discForwardValue (excisionCapData d₀ hn (δ⋆) L k)
          (fun y ↦ excisionWideCapCutoff M c k y • excisionCapGauge M k) w (v.val w) := by
  obtain ⟨T, hT, -⟩ := exists_discForward (capDataₖ_valid M c k)
    (((contDiffOn_capCutoffOf (R := Rh) (wideCut_pos M c) k).mono
      (surface_subset_closedBall _)).smul (contDiffOn_const (c := excisionCapGauge M k)))
    (isCompact_capRegionOf (R := Rh) (wideCut_pos M c) k)
    (capRegionOf_subset_capSurface' (fun k ↦ c.ρ k - 1) k)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw]) two_lt_four
    (Λ := fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))) (fun _ _ _ _ _ ↦ Submodule.mem_top)
  exact ⟨T, hT⟩

theorem continuousOn_excisionCapDbar (k : Fin (n + 1)) :
    ContinuousOn (fun w ↦ -dbarScalar (fderivWithin ℝ (excisionCapCutoff M c k)
      (excisionCapDomain d₀ hn k).surface w)) (excisionCapDomain d₀ hn k).surface :=
  (continuous_dbarScalar.comp_continuousOn
    (((contDiffOn_excisionCapCutoff M c k).mono (surface_subset_closedBall _)).continuousOn_fderivWithin
      (excisionCapDomain d₀ hn k).uniqueDiffOn_surface (by simp))).neg

/-- The multiplier of cap `k` applied to the wide transplant is the value term of `(2,3)`. -/
theorem capMult_pointwise (k : Fin (n + 1)) {S : SobolevData} {w : ℂ} (hw : w ∈ Floer.openDisc)
    (a : Jet) :
    (capRegionOf (Rh) c.ρ k).indicator (fun z ↦ (-dbarScalar (fderivWithin ℝ (excisionCapCutoff M c k)
        (excisionCapDomain d₀ hn k).surface z)) • ContinuousLinearMap.id ℝ (Fin rk → ℂ)) w
      (discForwardValue S (fun y ↦ excisionWideCapCutoff M c k y • excisionCapGauge M k) w a) =
      -(dbarScalar (fderiv ℝ (excisionCapCutoff M c k) w) •
        excisionCapGauge M k ((S.weight w)⁻¹ • a.1)) := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  rw [discForwardValue_eq]
  by_cases hr : w ∈ capRegionOf (Rh) c.ρ k
  · have hd : c.ρ k ≤ (Rh).endDepth k w := by
      rcases hr with h | ⟨-, h⟩
      · exact absurd h ((mem_surface_iff'.1 hwS).2 k)
      · exact h
    have h1 : excisionWideCapCutoff M c k w = 1 :=
      capCutoffOf_eq_one hwS (by show c.ρ k - 1 + 1 ≤ (Rh).endDepth k w; linarith)
    rw [indicator_of_mem hr, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hw)]
    simp [h1, neg_smul]
    exact smul_comm (S.weight w)⁻¹ (dbarScalar (fderiv ℝ (excisionCapCutoff M c k) w)) _
  · have h0 : fderiv ℝ (excisionCapCutoff M c k) w = 0 := by
      rw [(capCutoffOf_eventually_zero hw hr).fderiv_eq]
      exact fderiv_const_apply _
    rw [indicator_of_notMem hr, h0]
    simp

local notation "B⊤" => boundarySubmodule two_lt_four id
  (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))

set_option synthInstance.maxHeartbeats 400000 in
/-- **The commutator `(2,3)` is compact** (half of LE-4): a sum over the caps of bounded
multiplications of values of disc transplants, compact by the disc Rellich theorem. -/
theorem discCommutator₂₃_isCompact :
    IsCompactOperator ((discA₂₃Y M c).comp (capOperator₂ M L γ) -
      (excisionOperator M γ c).comp (discA₂₃ M γ c)) := by
  obtain ⟨T₀, hT₀⟩ : ∃ T : selectedOutputCapW M L γ.out →L[ℝ] B⊤, ∀ v,
      valueL ((T v : B⊤) : W₄) =ᵐ[discMeasure] fun w ↦ discForwardValue
        (outputCapSobolevData (Rh) L (δ⋆)) (fun y ↦ excisionWideCapCutoff M c 0 y •
          excisionCapGauge M 0) w (v.val w) := exists_discCapWide M c 0
  have hTI : ∀ j : Fin n, ∃ T : selectedInputCapW M j.succ L (γ.inp j) →L[ℝ] B⊤, ∀ v,
      valueL ((T v : B⊤) : W₄) =ᵐ[discMeasure] fun w ↦ discForwardValue
        (inputCapSobolevData (Rh) j.succ L (δ⋆)) (fun y ↦ excisionWideCapCutoff M c j.succ y •
          excisionCapGauge M j.succ) w (v.val w) := fun j ↦ exists_discCapWide M c j.succ
  choose TI hTI using hTI
  have hm : ∀ k : Fin (n + 1), ∃ m : DiscLp ((Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) ∞,
      (m : ℂ → (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) =ᵐ[discMeasure]
        (capRegionOf (Rh) c.ρ k).indicator (fun z ↦ (-dbarScalar (fderivWithin ℝ
          (excisionCapCutoff M c k) (excisionCapDomain d₀ hn k).surface z)) •
            ContinuousLinearMap.id ℝ (Fin rk → ℂ)) := fun k ↦
    exists_dbarMultiplier (isCompact_capRegionOf (R := Rh) (excisionCut_pos M c) k)
      ((continuousOn_excisionCapDbar M c k).mono (capRegion_subset_capSurface M c k))
  choose m hm using hm
  let K₀ : selectedOutputCapW M L γ.out →L[ℝ] discTargetSpace M :=
    (Lp.operatorMultiplication ((4 : ℝ≥0) : ℝ≥0∞) (m 0)).comp
      ((valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp ((B⊤).subtypeL.comp T₀))
  let KI : ∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j) →L[ℝ] discTargetSpace M := fun j ↦
    (Lp.operatorMultiplication ((4 : ℝ≥0) : ℝ≥0∞) (m j.succ)).comp
      ((valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp ((B⊤).subtypeL.comp (TI j)))
  have heq : (discA₂₃Y M c).comp (capOperator₂ M L γ) -
      (excisionOperator M γ c).comp (discA₂₃ M γ c) =
      K₀.comp (ContinuousLinearMap.fst ℝ (selectedOutputCapW M L γ.out)
          (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))) +
        ∑ j : Fin n, (KI j).comp ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
            (ContinuousLinearMap.snd ℝ (selectedOutputCapW M L γ.out)
              (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j)))) := by
    refine ContinuousLinearMap.ext fun η ↦ Lp.ext ?_
    have hK : (K₀.comp (ContinuousLinearMap.fst ℝ (selectedOutputCapW M L γ.out)
          (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))) +
        ∑ j : Fin n, (KI j).comp ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
            (ContinuousLinearMap.snd ℝ (selectedOutputCapW M L γ.out)
              (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))))) η =
        K₀ η.1 + ∑ j : Fin n, KI j (η.2 j) :=
      (add_apply _ _ _).trans (congrArg _ (sum_apply _ _ _))
    refine (discCommutator₂₃_ae M γ c η).trans (EventuallyEq.trans ?_
      (EventuallyEq.of_eq (congrArg (fun f : discTargetSpace M ↦ (f : ℂ → Fin rk → ℂ)) hK.symm)))
    filter_upwards [Lp.coeFn_add (K₀ η.1) (∑ j : Fin n, KI j (η.2 j)),
      Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ KI j (η.2 j),
      Lp.operatorMultiplication_ae (m 0) (valueL ((T₀ η.1 : B⊤) : W₄)),
      ae_all_iff.2 fun j ↦ Lp.operatorMultiplication_ae (m j.succ)
        (valueL ((TI j (η.2 j) : B⊤) : W₄)),
      ae_all_iff.2 hm, hT₀ η.1, ae_all_iff.2 fun j ↦ hTI j (η.2 j),
      ae_restrict_mem isOpen_ball.measurableSet] with w h1 h2 h3 h4 h5 h6 h7 hw
    refine Eq.symm (h1.trans (congrArg₂ (· + ·) (h3.trans ?_)
      (h2.trans (Finset.sum_congr rfl fun j _ ↦ (h4 j).trans ?_))))
    · rw [h5 0, h6]
      exact capMult_pointwise M c 0 hw _
    · rw [h5 j.succ, h7 j]
      exact capMult_pointwise M c j.succ hw _
  rw [heq]
  refine IsCompactOperator.add ?_ (isCompactOperator_finset_sum _ _ fun j _ ↦ ?_)
  · exact (isCompactOperator_mult_value (m 0) T₀).comp_clm _
  · exact (isCompactOperator_mult_value (m j.succ) (TI j)).comp_clm _

end CapCompact

end JainFirst.Unconditional.Polygon.Caps.Excision
