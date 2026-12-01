module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscMaps

/-!
# The identities of the disc half of the excision (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156), applied
to all ends at once as in (12.3): the rotation `e(x₁, x₂) = (a₁₃x₁ + a₂₃x₂, a₂₄x₂ − a₁₄x₁)` of
`ExcisionMaps` is invertible because of the partitions of unity `cos² + sin² = 1`. This module proves
the identities that involve only the disc maps of `DiscMaps.lean`:

* `discOne₃`, `discOne₃Y`: on the glued disc `a₁₃ b₃₁ + a₂₃ b₃₂ = id` (sources and targets), exact
  equalities of continuous linear maps (`β² + Σ_k σ_k² = 1`, `valueL_injective`);
* the disc halves of `one₁` (`discOne₁_ae`, `discOne₁Y_ae`: `b₃₁ a₁₃` is the jet lift `jetLift` of
  multiplication by `β²` on the polygon, multiplication by `β²` on targets) and of `one₂`
  (`discOne₂Out_ae`, `discOne₂In_ae`, `discOne₂OutY_ae`, `discOne₂InY_ae`: `b₃₂ a₂₃` is the jet lift of
  `σ_k²` on each cap, with no terms between different caps).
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

/-! ### Generic: composites through a vanishing field -/

section Generic

variable {V₁ V₂ E : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n m : ℕ} {S S' : SobolevData} {d : Domain n} {d' : Domain m}

/-- If the composite field `Ψ ∘ Φ` vanishes near an open-disc point, the jet of `backward ∘ forward`
vanishes there (for any two data). -/
theorem discBackwardJet_forward_eq_zero {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂} {z : ℂ}
    (hz : z ∈ Floer.openDisc) (hΦ : DifferentiableAt ℝ Φ z) (hΨ : DifferentiableAt ℝ Ψ z)
    (h0 : (fun w ↦ (Ψ w).comp (Φ w)) =ᶠ[𝓝 z] fun _ ↦ 0) (a : V₁ × V₁ × V₁) :
    discBackwardJet S' d' Ψ z (discForwardValue S Φ z a, discForwardDeriv S d Φ z a) = 0 := by
  have hn : d.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hn' : d'.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d')
  have hcomp := fderiv_clm_comp hΨ hΦ
  have hD : fderiv ℝ (fun w ↦ (Ψ w).comp (Φ w)) z = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply _
  have hval : (Ψ z).comp (Φ z) = 0 := h0.eq_of_nhds
  have hval' (y : V₁) : Ψ z (Φ z y) = 0 := by
    simpa using congrArg (fun T : V₁ →L[ℝ] V₂ ↦ T y) hval
  have hder (v : ℂ) (y : V₁) : fderiv ℝ Ψ z v (Φ z y) + Ψ z (fderiv ℝ Φ z v y) = 0 := by
    have h := congrArg (fun T : ℂ →L[ℝ] V₁ →L[ℝ] V₂ ↦ T v y) (hcomp.symm.trans hD)
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, zero_apply] at h
    rw [add_comm]
    exact h
  rw [discBackwardJet_apply, fderivWithin_of_mem_nhds hn', discForwardValue_apply,
    discForwardDeriv_apply, discForwardDeriv_apply, fderivWithin_of_mem_nhds hn]
  simp only [map_add, hval', add_zero, hder, smul_zero, Prod.mk_zero_zero]

/-- The forward value in literal terms: `Φ ((S.weight z)⁻¹ • a.1)`. -/
theorem discForwardValue_eq (Φ : ℂ → V₁ →L[ℝ] E) (z : ℂ) (a : V₁ × V₁ × V₁) :
    discForwardValue S Φ z a = Φ z ((S.weight z)⁻¹ • a.1) := by
  rw [discForwardValue_apply, polygonEuclideanJetCoefficient_apply]
  rfl

end Generic

/-! ### The selected identities -/

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "W₄" => DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

section Fields

variable {L : ℝ} (c : ExcisionCut M L)

theorem differentiableAt_excisionPolyField {w : ℂ} (hw : w ∈ Floer.openDisc) :
    DifferentiableAt ℝ (excisionPolyField M c) w := by
  have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  exact ((contDiffAt_bodyCutoffOf hw).smul ((contDiffOn_excisionGauge M).contDiffAt hns)).differentiableAt
    (by simp)

theorem differentiableAt_excisionPolyFieldInv {w : ℂ} (hw : w ∈ Floer.openDisc) :
    DifferentiableAt ℝ (excisionPolyFieldInv M c) w := by
  have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  exact ((contDiffAt_bodyCutoffOf hw).smul
    ((contDiffOn_excisionGaugeInv M).contDiffAt hns)).differentiableAt (by simp)

theorem differentiableAt_excisionCapField (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    DifferentiableAt ℝ (excisionCapField M c k) w :=
  ((contDiffAt_capCutoffOf k hw).smul contDiffAt_const).differentiableAt (by simp)

theorem differentiableAt_excisionCapFieldInv (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    DifferentiableAt ℝ (excisionCapFieldInv M c k) w :=
  ((contDiffAt_capCutoffOf k hw).smul contDiffAt_const).differentiableAt (by simp)

/-- `β G⁻¹ ∘ β G = β² • id` near an open-disc point. -/
theorem excisionPolyField_comp_eventuallyEq {w : ℂ} (hw : w ∈ Floer.openDisc) :
    (fun y ↦ (excisionPolyFieldInv M c y).comp (excisionPolyField M c y)) =ᶠ[𝓝 w]
      fun y ↦ (excisionPolyCutoff M c y ^ 2) • ContinuousLinearMap.id ℝ Fibre := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  have hyS : y ∈ d₀.val.surface := openDisc_subset_surface' hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionPolyCutoff M c y • excisionGaugeInv M y
    (excisionPolyCutoff M c y • excisionGauge M y v) = _
  rw [map_smul, excisionGaugeInv_apply M hyS, smul_smul]
  simp [sq]

/-- `σ_k Ĝ_k⁻¹ ∘ σ_k Ĝ_k = σ_k² • id`. -/
theorem excisionCapField_comp_self (k : Fin (n + 1)) (y : ℂ) :
    (excisionCapFieldInv M c k y).comp (excisionCapField M c k y) =
      (excisionCapCutoff M c k y ^ 2) • ContinuousLinearMap.id ℝ Fibre := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionCapCutoff M c k y • (excisionCapGauge M k).inverse
    (excisionCapCutoff M c k y • excisionCapGauge M k v) = _
  rw [map_smul, ContinuousLinearMap.IsInvertible.inverse_apply_self
    (excisionCapGauge_isInvertible M k), smul_smul]
  simp [sq]

/-- Different caps do not interact: `σ_j Ĝ_j⁻¹ ∘ σ_k Ĝ_k` vanishes near every open-disc point. -/
theorem excisionCapField_comp_eventually_zero {j k : Fin (n + 1)} (hjk : j ≠ k) {w : ℂ}
    (hw : w ∈ Floer.openDisc) :
    (fun y ↦ (excisionCapFieldInv M c j y).comp (excisionCapField M c k y)) =ᶠ[𝓝 w]
      fun _ ↦ 0 := by
  filter_upwards [capCutoffOf_mul_eventually_zero (R := Rh) (excisionCut_pos M c) hjk hw] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change excisionCapCutoff M c j y • (excisionCapGauge M j).inverse
    (excisionCapCutoff M c k y • excisionCapGauge M k v) = _
  rw [map_smul, smul_smul]
  change _ = (0 : Fibre)
  rw [show excisionCapCutoff M c j y * excisionCapCutoff M c k y = 0 from hy, zero_smul]

end Fields

/-! ### `one₁`, disc half -/

section One₁

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

/-- **Disc half of `one₁`, sources**: `b₃₁ ∘ a₁₃` is the jet lift of multiplication by `β²` on the
polygon. -/
theorem discOne₁_ae (v : M.W) :
    (((discB₃₁ M γ c).comp (discA₁₃ M γ c) v).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
      fun z ↦ jetLift (Sₕ) d₀.val (fun w ↦ excisionPolyCutoff M c w ^ 2) z (v.val z) := by
  have h := backward_forward_ae (discA₁₃_value M γ c) (discA₁₃_deriv M γ c) (discB₃₁_ae M γ c) v
  filter_upwards [h, ae_mem_polygonOpenDisc _] with w hw hwD
  have hns : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hwD
  rw [ContinuousLinearMap.comp_apply, hw, discBackwardJet_forward (selectedSobolev_valid (G := G)
    (φ := φ) (d₀ := d₀) (hn := hn)) hwD (differentiableAt_excisionPolyField M c hwD)
    (differentiableAt_excisionPolyFieldInv M c hwD) 1 (one_smul _ _).symm (one_smul _ _).symm rfl,
    jetMul_congr (excisionPolyField_comp_eventuallyEq M c hwD),
    jetMul_smul_id (uniqueDiffWithinAt_of_mem_nhds hns)
      ((((contDiffAt_bodyCutoffOf hwD).pow 2).differentiableAt (by simp)).differentiableWithinAt)]
  simp

/-- **Disc half of `one₁`, targets**: `b₃₁ ∘ a₁₃` is multiplication by `β²`. -/
theorem discOne₁Y_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    ((discB₃₁Y M c).comp (discA₁₃Y M c) y : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      fun z ↦ excisionPolyCutoff M c z ^ 2 • y z := by
  have hac : (Sₕ).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₁Y_ae M c (discA₁₃Y M c y), hac.ae_eq (discA₁₃Y_ae M c y),
    ae_mem_polygonOpenDisc _] with w h1 h2 hwD
  rw [ContinuousLinearMap.comp_apply, h1, h2, map_smul,
    (excisionTarget_inv M (openDisc_subset_surface' hwD)).1, smul_smul, sq]

end One₁

/-! ### `one₂`, disc half -/

section One₂

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

include c in
theorem outputCapData_valid : (outputCapSobolevData (Rh) L (δ⋆)).Valid (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) :=
  outputCapSobolevData_valid (Rh) c.L_nonneg (δ⋆)

include c in
theorem inputCapData_valid (j : Fin n) :
    (inputCapSobolevData (Rh) j.succ L (δ⋆)).Valid (inputCapDomain d₀.val) :=
  inputCapSobolevData_valid (Rh) j.succ c.L_nonneg (δ⋆)

/-- **Pointwise diagonal of `b₃₂ ∘ a₂₃` on cap `k`**: the jet lift of `σ_k²` (any valid datum). -/
theorem excisionCap_backward_forward (k : Fin (n + 1)) {S : SobolevData} {m : ℕ} {e : Domain m}
    (hS : S.Valid e) {w : ℂ} (hw : w ∈ Floer.openDisc) (j : Jet) :
    discBackwardJet S e (excisionCapFieldInv M c k) w
        (discForwardValue S (excisionCapField M c k) w j,
          discForwardDeriv S e (excisionCapField M c k) w j) =
      jetLift S e (fun y ↦ excisionCapCutoff M c k y ^ 2) w j := by
  have hns : e.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  rw [discBackwardJet_forward hS hw (differentiableAt_excisionCapField M c k hw)
    (differentiableAt_excisionCapFieldInv M c k hw) 1 (one_smul ℝ _).symm (one_smul ℝ _).symm rfl,
    show (fun y ↦ (excisionCapFieldInv M c k y).comp (excisionCapField M c k y)) =
      fun y ↦ (excisionCapCutoff M c k y ^ 2) • ContinuousLinearMap.id ℝ Fibre from
    funext (excisionCapField_comp_self M c k),
    jetMul_smul_id (uniqueDiffWithinAt_of_mem_nhds hns)
      ((((contDiffAt_capCutoffOf k hw).pow 2).differentiableAt (by simp)).differentiableWithinAt),
    one_smul, one_smul]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Disc half of `one₂`, output cap, sources**: the output component of `b₃₂ ∘ a₂₃` is the jet
lift of multiplication by `σ₀²` of the output component (no contribution of the input caps). -/
theorem discOne₂Out_ae (η : capSourceSpace M L γ) :
    ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).1.val : ℂ → Jet) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun w ↦
      jetLift (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (fun y ↦ excisionCapCutoff M c 0 y ^ 2) w
        (η.1.val w) := by
  have hdiag := backward_forward_ae (discA₂₃Out_value M γ c) (discA₂₃Out_deriv M γ c)
    (discB₃₂Out_ae M γ c) η.1
  have hcross : ∀ j, ((discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j))).val : ℂ → Jet) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] 0 := by
    intro j
    have h := backward_forward_ae (discA₂₃In_value M γ c j) (discA₂₃In_deriv M γ c j)
      (discB₃₂Out_ae M γ c) (η.2 j)
    filter_upwards [h, ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w hw hwD
    rw [hw]
    exact discBackwardJet_forward_eq_zero hwD (differentiableAt_excisionCapField M c j.succ hwD)
      (differentiableAt_excisionCapFieldInv M c 0 hwD)
      (excisionCapField_comp_eventually_zero M c (Fin.succ_ne_zero j).symm hwD) _
  have hE : (((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).1 =
      discB₃₂Out M γ c (discA₂₃Out M γ c η.1) +
        ∑ j, discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j)) := by
    rw [ContinuousLinearMap.comp_apply, discB₃₂_apply]
    dsimp only
    rw [discA₂₃_apply, map_add]
    exact congrArg (_ + ·) (map_sum (discB₃₂Out M γ c) (fun j ↦ discA₂₃In M γ c j (η.2 j))
      Finset.univ)
  have hL : ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).1.val) =
      (discB₃₂Out M γ c (discA₂₃Out M γ c η.1)).val +
        ∑ j, (discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j))).val :=
    (congrArg Subtype.val hE).trans ((Submodule.coe_add _ _).trans
      (congrArg (_ + ·) (Submodule.coe_sum _
        (fun j ↦ discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j))) Finset.univ)))
  rw [hL]
  filter_upwards [Lp.coeFn_add (discB₃₂Out M γ c (discA₂₃Out M γ c η.1)).val
      (∑ j, (discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j))).val),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ (discB₃₂Out M γ c (discA₂₃In M γ c j (η.2 j))).val,
    hdiag, ae_all_iff.2 hcross, ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))]
    with w h1 h2 h3 h4 hwD
  rw [h1, Pi.add_apply, h2, h3, Finset.sum_eq_zero fun i _ ↦ (h4 i).trans rfl, add_zero]
  exact excisionCap_backward_forward M c 0 (outputCapData_valid M c) hwD _

set_option synthInstance.maxHeartbeats 400000 in
/-- **Disc half of `one₂`, input cap `j`, sources**: the component `j` of `b₃₂ ∘ a₂₃` is the jet
lift of multiplication by `σ_{j+1}²` of the component `j` (no contribution of the other caps). -/
theorem discOne₂In_ae (η : capSourceSpace M L γ) (j : Fin n) :
    ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).2 j).val
      =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure] fun w ↦
      jetLift (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (fun y ↦ excisionCapCutoff M c j.succ y ^ 2) w ((η.2 j).val w) := by
  set μI := (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure with hμI
  have hdiag := backward_forward_ae (discA₂₃In_value M γ c j) (discA₂₃In_deriv M γ c j)
    (discB₃₂In_ae M γ c j) (η.2 j)
  have hout : ((discB₃₂In M γ c j (discA₂₃Out M γ c η.1)).val : ℂ → Jet) =ᵐ[μI] 0 := by
    have h := backward_forward_ae (discA₂₃Out_value M γ c) (discA₂₃Out_deriv M γ c)
      (discB₃₂In_ae M γ c j) η.1
    filter_upwards [h, ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))]
      with w hw hwD
    rw [hw]
    exact discBackwardJet_forward_eq_zero hwD (differentiableAt_excisionCapField M c 0 hwD)
      (differentiableAt_excisionCapFieldInv M c j.succ hwD)
      (excisionCapField_comp_eventually_zero M c (Fin.succ_ne_zero j) hwD) _
  have hcross : ∀ i, ∀ᵐ w ∂μI, i ≠ j →
      ((discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))).val : ℂ → Jet) w = 0 := by
    intro i
    by_cases hij : i = j
    · exact Eventually.of_forall fun w h ↦ absurd hij h
    · have h := backward_forward_ae (discA₂₃In_value M γ c i) (discA₂₃In_deriv M γ c i)
        (discB₃₂In_ae M γ c j) (η.2 i)
      filter_upwards [h, ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))]
        with w hw hwD _
      rw [hw]
      exact discBackwardJet_forward_eq_zero hwD (differentiableAt_excisionCapField M c i.succ hwD)
        (differentiableAt_excisionCapFieldInv M c j.succ hwD)
        (excisionCapField_comp_eventually_zero M c
          (fun h ↦ hij (Fin.succ_injective _ h).symm) hwD) _
  have hE : (((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).2 j =
      discB₃₂In M γ c j (discA₂₃Out M γ c η.1) +
        ∑ i, discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i)) := by
    rw [ContinuousLinearMap.comp_apply, discB₃₂_apply]
    dsimp only
    rw [discA₂₃_apply, map_add]
    exact congrArg (_ + ·) (map_sum (discB₃₂In M γ c j) (fun i ↦ discA₂₃In M γ c i (η.2 i))
      Finset.univ)
  have hL : ((((discB₃₂ M γ c).comp (discA₂₃ M γ c)) η).2 j).val =
      (discB₃₂In M γ c j (discA₂₃Out M γ c η.1)).val +
        ∑ i, (discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))).val :=
    (congrArg Subtype.val hE).trans ((Submodule.coe_add _ _).trans
      (congrArg (_ + ·) (Submodule.coe_sum _
        (fun i ↦ discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))) Finset.univ)))
  rw [hL]
  filter_upwards [Lp.coeFn_add (discB₃₂In M γ c j (discA₂₃Out M γ c η.1)).val
      (∑ i, (discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))).val),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ (discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))).val,
    hdiag, hout, ae_all_iff.2 hcross,
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w h1 h2 h3 h4 h5 hwD
  have hsum : (∑ i, ((discB₃₂In M γ c j (discA₂₃In M γ c i (η.2 i))).val : ℂ → Jet) w) =
      ((discB₃₂In M γ c j (discA₂₃In M γ c j (η.2 j))).val : ℂ → Jet) w :=
    Finset.sum_eq_single j (fun i _ hij ↦ h5 i hij) (fun h ↦ absurd (Finset.mem_univ j) h)
  refine h1.trans ((congrArg₂ (· + ·) (h4.trans rfl : _ = (0 : Jet))
    (h2.trans (hsum.trans h3))).trans ((zero_add _).trans ?_))
  exact excisionCap_backward_forward M c j.succ (inputCapData_valid M c j) hwD _

end One₂

/-! ### `one₃`: partition of unity on the glued disc -/

section One₃

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

/-- **Pointwise partition of unity on the disc**: `β G (β G⁻¹ y) + Σ_k σ_k Ĝ_k (σ_k Ĝ_k⁻¹ y) = y`. -/
theorem excision_partition_value {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fin rk → ℂ) :
    excisionPolyField M c w (excisionPolyFieldInv M c w y) +
        (excisionCapField M c 0 w (excisionCapFieldInv M c 0 w y) +
          ∑ j : Fin n, excisionCapField M c j.succ w (excisionCapFieldInv M c j.succ w y)) = y := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  have hcap (k : Fin (n + 1)) : excisionCapField M c k w (excisionCapFieldInv M c k w y) =
      excisionCapCutoff M c k w ^ 2 • y := by
    change excisionCapCutoff M c k w • excisionCapGauge M k
      (excisionCapCutoff M c k w • (excisionCapGauge M k).inverse y) = _
    rw [map_smul, ContinuousLinearMap.IsInvertible.self_apply_inverse
      (excisionCapGauge_isInvertible M k), smul_smul, sq]
  have hpoly : excisionPolyField M c w (excisionPolyFieldInv M c w y) =
      excisionPolyCutoff M c w ^ 2 • y := by
    change excisionPolyCutoff M c w • excisionGauge M w
      (excisionPolyCutoff M c w • excisionGaugeInv M w y) = _
    rw [map_smul, excisionGauge_inv_apply M hwS, smul_smul, sq]
  rw [hpoly, hcap, Finset.sum_congr rfl fun j _ ↦ hcap j.succ, ← Finset.sum_smul, ← add_smul,
    ← add_smul]
  have h := bodyCutoffOf_sq_add (R := Rh) (excisionCut_nonneg M c) hwS
  rw [Fin.sum_univ_succ] at h
  rw [h, one_smul]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`one₃` on the glued disc, sources**: `a₁₃ b₃₁ + a₂₃ b₃₂ = id`. -/
theorem discOne₃ : (discA₁₃ M γ c).comp (discB₃₁ M γ c) + (discA₂₃ M γ c).comp (discB₃₂ M γ c) =
    ContinuousLinearMap.id ℝ (discSourceSpace M γ c) := by
  refine ContinuousLinearMap.ext fun u ↦ Subtype.ext (valueL_injective (Lp.ext ?_))
  have hE : (((discA₁₃ M γ c).comp (discB₃₁ M γ c) + (discA₂₃ M γ c).comp (discB₃₂ M γ c)) u :
      discSourceSpace M γ c) = discA₁₃ M γ c (discB₃₁ M γ c u) +
        (discA₂₃Out M γ c (discB₃₂Out M γ c u) + ∑ j, discA₂₃In M γ c j (discB₃₂In M γ c j u)) :=
    congrArg (discA₁₃ M γ c (discB₃₁ M γ c u) + ·) (discA₂₃_apply M γ c (discB₃₂ M γ c u))
  have hC : (((((discA₁₃ M γ c).comp (discB₃₁ M γ c) + (discA₂₃ M γ c).comp (discB₃₂ M γ c)) u :
      discSourceSpace M γ c)) : W₄) = ((discA₁₃ M γ c (discB₃₁ M γ c u) : discSourceSpace M γ c) : W₄) +
        (((discA₂₃Out M γ c (discB₃₂Out M γ c u) : discSourceSpace M γ c) : W₄) +
          ∑ j, ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄)) :=
    (congrArg Subtype.val hE).trans ((Submodule.coe_add _ _).trans (congrArg (_ + ·)
      ((Submodule.coe_add _ _).trans (congrArg (_ + ·) (Submodule.coe_sum _ _ _)))))
  have hV : valueL ((((((discA₁₃ M γ c).comp (discB₃₁ M γ c) +
      (discA₂₃ M γ c).comp (discB₃₂ M γ c)) u : discSourceSpace M γ c)) : W₄)) =
      valueL ((discA₁₃ M γ c (discB₃₁ M γ c u) : discSourceSpace M γ c) : W₄) +
        (valueL ((discA₂₃Out M γ c (discB₃₂Out M γ c u) : discSourceSpace M γ c) : W₄) +
          ∑ j, valueL ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄)) :=
    (congrArg valueL hC).trans ((map_add (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _).trans
      (congrArg (_ + ·) ((map_add (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _).trans
        (congrArg (_ + ·) (map_sum (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _)))))
  refine (EventuallyEq.of_eq (congrArg (fun f : DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞) ↦
    (f : ℂ → Fin rk → ℂ)) hV)).trans ?_
  have hP := forward_backward_value_ae (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
    (discA₁₃_value M γ c) (discB₃₁_ae M γ c) u
  have hO := forward_backward_value_ae (outputCapData_valid M c) (discA₂₃Out_value M γ c)
    (discB₃₂Out_ae M γ c) u
  have hI : ∀ j, valueL ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄)
      =ᵐ[discMeasure] fun z ↦ excisionCapField M c j.succ z
        (excisionCapFieldInv M c j.succ z (valueL (u : W₄) z)) := fun j ↦
    forward_backward_value_ae (inputCapData_valid M c j) (discA₂₃In_value M γ c j)
      (discB₃₂In_ae M γ c j) u
  filter_upwards [Lp.coeFn_add (valueL ((discA₁₃ M γ c (discB₃₁ M γ c u) : discSourceSpace M γ c) : W₄))
      (valueL ((discA₂₃Out M γ c (discB₃₂Out M γ c u) : discSourceSpace M γ c) : W₄) +
          ∑ j, valueL ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄)),
    Lp.coeFn_add (valueL ((discA₂₃Out M γ c (discB₃₂Out M γ c u) : discSourceSpace M γ c) : W₄))
      (∑ j, valueL ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      valueL ((discA₂₃In M γ c j (discB₃₂In M γ c j u) : discSourceSpace M γ c) : W₄),
    hP, hO, ae_all_iff.2 hI, ae_restrict_mem isOpen_ball.measurableSet] with w h1 h2 h3 h4 h5 h6 hw
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j (_ : j ∈ Finset.univ) ↦ h6 j
  refine h1.trans ((congrArg₂ (· + ·) h4 (h2.trans (congrArg₂ (· + ·) h5
    (h3.trans hsum)))).trans ?_)
  exact excision_partition_value M c hw _

end One₃

/-! ### Targets: `one₂`, `one₃` -/

section Targets

variable {L : ℝ} (c : ExcisionCut M L)

theorem openDisc_mem_capSurface (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    w ∈ (excisionCapDomain d₀ hn k).surface :=
  openDisc_subset_excisionCapSurface k hw

set_option synthInstance.maxHeartbeats 400000 in
/-- **The value formula of `Q.a₂₃`**: `Σ_k σ_k excisionCapTarget_k (y_k)`. -/
theorem discA₂₃Y_ae (y : capTargetSpace M L) :
    (discA₂₃Y M c y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun w ↦
      excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w (y.1 w) +
        ∑ j : Fin n, excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w (y.2 j w) := by
  refine (EventuallyEq.of_eq (congrArg (fun f : DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞) ↦
    (f : ℂ → Fin rk → ℂ)) (discA₂₃Y_apply M c y))).trans ?_
  filter_upwards [Lp.coeFn_add (discA₂₃OutY M c y.1) (∑ j, discA₂₃InY M c j (y.2 j)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ discA₂₃InY M c j (y.2 j),
    discA₂₃OutY_ae M c y.1, ae_all_iff.2 fun j ↦ discA₂₃InY_ae M c j (y.2 j)] with w h1 h2 h3 h4
  exact h1.trans (congrArg₂ (· + ·) h3 (h2.trans (Finset.sum_congr rfl fun j _ ↦ h4 j)))

/-- Pointwise: the output component of `Q.b₃₂ ∘ Q.a₂₃`. -/
theorem capTargetInv_sum_out {w : ℂ} (hw : w ∈ Floer.openDisc) (a : Fibre) (b : Fin n → Fibre) :
    excisionCapCutoff M c 0 w • excisionCapTargetInv M L 0 w
        (excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w a +
          ∑ j : Fin n, excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w (b j)) =
      excisionCapCutoff M c 0 w ^ 2 • a := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  rw [map_add, map_sum, map_smul, (excisionCapTarget_inv M c.L_nonneg 0
    (openDisc_mem_capSurface 0 hw)).1, smul_add, Finset.smul_sum, smul_smul, ← sq]
  rw [Finset.sum_eq_zero fun j _ ↦ by
    rw [map_smul, smul_smul, capCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c)
      (Fin.succ_ne_zero j).symm hwS, zero_smul], add_zero]

/-- Pointwise: the input component `j` of `Q.b₃₂ ∘ Q.a₂₃`. -/
theorem capTargetInv_sum_in {w : ℂ} (hw : w ∈ Floer.openDisc) (j : Fin n) (a : Fibre)
    (b : Fin n → Fibre) :
    excisionCapCutoff M c j.succ w • excisionCapTargetInv M L j.succ w
        (excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w a +
          ∑ i : Fin n, excisionCapCutoff M c i.succ w • excisionCapTarget M L i.succ w (b i)) =
      excisionCapCutoff M c j.succ w ^ 2 • b j := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  rw [map_add, map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul,
    capCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) (Fin.succ_ne_zero j) hwS, zero_smul,
    zero_add, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [map_smul, smul_smul, capCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c)
        (fun h ↦ hij (Fin.succ_injective _ h).symm) hwS, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ j) h),
    map_smul, (excisionCapTarget_inv M c.L_nonneg j.succ (openDisc_mem_capSurface j.succ hw)).1,
    smul_smul, ← sq]

/-- **Disc half of `one₂`, output cap, targets**: multiplication by `σ₀²` (no contribution of the
input caps). -/
theorem discOne₂OutY_ae (y : capTargetSpace M L) :
    ((((discB₃₂Y M c).comp (discA₂₃Y M c)) y).1 : ℂ → Fibre)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      fun w ↦ excisionCapCutoff M c 0 w ^ 2 • y.1 w := by
  have hac : (outputCapSobolevData (Rh) L (δ⋆)).measure ≪ discMeasure :=
    polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₂OutY_ae M c (discA₂₃Y M c y), hac.ae_eq (discA₂₃Y_ae M c y),
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w h1 h2 hw
  exact h1.trans ((congrArg (fun v ↦ excisionCapCutoff M c 0 w • excisionCapTargetInv M L 0 w v)
    h2).trans (capTargetInv_sum_out M c hw _ _))

/-- **Disc half of `one₂`, input cap `j`, targets**: multiplication by `σ_{j+1}²`. -/
theorem discOne₂InY_ae (y : capTargetSpace M L) (j : Fin n) :
    ((((discB₃₂Y M c).comp (discA₂₃Y M c)) y).2 j : ℂ → Fibre)
      =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure]
      fun w ↦ excisionCapCutoff M c j.succ w ^ 2 • y.2 j w := by
  have hac : (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure ≪ discMeasure :=
    polygonMeasure_absolutelyContinuous_disc _
  filter_upwards [discB₃₂InY_ae M c j (discA₂₃Y M c y), hac.ae_eq (discA₂₃Y_ae M c y),
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w h1 h2 hw
  exact h1.trans ((congrArg (fun v ↦ excisionCapCutoff M c j.succ w •
    excisionCapTargetInv M L j.succ w v) h2).trans (capTargetInv_sum_in M c hw j _ _))

/-- **Pointwise partition of unity of the disc targets.** -/
theorem excision_partition_target {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fin rk → ℂ) :
    excisionPolyCutoff M c w • excisionTarget M w (excisionPolyCutoff M c w • excisionTargetInv M w y) +
        (excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w
            (excisionCapCutoff M c 0 w • excisionCapTargetInv M L 0 w y) +
          ∑ j : Fin n, excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w
            (excisionCapCutoff M c j.succ w • excisionCapTargetInv M L j.succ w y)) = y := by
  have hwS : w ∈ d₀.val.surface := openDisc_subset_surface' hw
  have hcap (k : Fin (n + 1)) : excisionCapCutoff M c k w • excisionCapTarget M L k w
      (excisionCapCutoff M c k w • excisionCapTargetInv M L k w y) =
      excisionCapCutoff M c k w ^ 2 • y := by
    rw [map_smul, (excisionCapTarget_inv M c.L_nonneg k (openDisc_mem_capSurface k hw)).2,
      smul_smul, sq]
  rw [map_smul, (excisionTarget_inv M hwS).2, smul_smul, ← sq, hcap,
    Finset.sum_congr rfl fun j _ ↦ hcap j.succ, ← Finset.sum_smul, ← add_smul, ← add_smul]
  have h := bodyCutoffOf_sq_add (R := Rh) (excisionCut_nonneg M c) hwS
  rw [Fin.sum_univ_succ] at h
  rw [h, one_smul]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`one₃` on the glued disc, targets**: `a₁₃ b₃₁ + a₂₃ b₃₂ = id`. -/
theorem discOne₃Y : (discA₁₃Y M c).comp (discB₃₁Y M c) + (discA₂₃Y M c).comp (discB₃₂Y M c) =
    ContinuousLinearMap.id ℝ (discTargetSpace M) := by
  refine ContinuousLinearMap.ext fun y ↦ Lp.ext ?_
  have hS := selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn)
  have hacP : discMeasure ≪ (Sₕ).measure := polygonVolume_absolutelyContinuous hS
  have hacO : discMeasure ≪ (outputCapSobolevData (Rh) L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (outputCapData_valid M c)
  have hacI (j : Fin n) : discMeasure ≪ (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (inputCapData_valid M c j)
  filter_upwards [Lp.coeFn_add (discA₁₃Y M c (discB₃₁Y M c y)) (discA₂₃Y M c (discB₃₂Y M c y)),
    discA₁₃Y_ae M c (discB₃₁Y M c y), hacP.ae_eq (discB₃₁Y_ae M c y),
    discA₂₃Y_ae M c (discB₃₂Y M c y), hacO.ae_eq (discB₃₂OutY_ae M c y),
    ae_all_iff.2 fun j ↦ (hacI j).ae_eq (discB₃₂InY_ae M c j y),
    ae_restrict_mem isOpen_ball.measurableSet] with w h1 h2 h3 h4 h5 h6 hw
  refine h1.trans ((congrArg₂ (· + ·) (h2.trans (congrArg (fun v ↦ excisionPolyCutoff M c w •
    excisionTarget M w v) h3)) (h4.trans (congrArg₂ (· + ·)
      (congrArg (fun v ↦ excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w v) h5)
      (Finset.sum_congr rfl fun j _ ↦ congrArg (fun v ↦ excisionCapCutoff M c j.succ w •
        excisionCapTarget M L j.succ w v) (h6 j))))).trans ?_)
  exact excision_partition_target M c hw _

end Targets

/-! ### The value of `R.a₂₃` -/

section A₂₃Value

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The value formula of `R.a₂₃`**: `Σ_k σ_k Ĝ_k (η_k)`, read from the weighted cap jets. -/
theorem discA₂₃_value (η : capSourceSpace M L γ) :
    valueL ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) z (η.1.val z) +
        ∑ j : Fin n, discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆))
          (excisionCapField M c j.succ) z ((η.2 j).val z) := by
  have hC : ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =
      ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) +
        ∑ j, ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) :=
    (congrArg Subtype.val (discA₂₃_apply M γ c η)).trans ((Submodule.coe_add _ _).trans
      (congrArg (_ + ·) (Submodule.coe_sum _ _ _)))
  have hV : valueL ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =
      valueL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) +
        ∑ j, valueL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) :=
    (congrArg valueL hC).trans ((map_add (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _).trans
      (congrArg (_ + ·) (map_sum (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))) _ _)))
  refine (EventuallyEq.of_eq (congrArg (fun f : DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞) ↦
    (f : ℂ → Fin rk → ℂ)) hV)).trans ?_
  filter_upwards [Lp.coeFn_add (valueL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄))
      (∑ j, valueL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      valueL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄),
    discA₂₃Out_value M γ c η.1, ae_all_iff.2 fun j ↦ discA₂₃In_value M γ c j (η.2 j)]
    with w h1 h2 h3 h4
  exact h1.trans (congrArg₂ (· + ·) h3 (h2.trans (Finset.sum_congr rfl fun j _ ↦ h4 j)))

end A₂₃Value

end JainFirst.Unconditional.Polygon.Caps.Excision
