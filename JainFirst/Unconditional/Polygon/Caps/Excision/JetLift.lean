module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscTransplant
public import JainFirst.Native.BlockF2FibreFieldTransport

/-!
# Jet lifts of multiplication operators (node `linear-excision`, disc half)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156): in the
excision proof every composite of two transplant maps acts on the raw weighted jets of a completed
field as the jet lift of a multiplication operator (a cutoff, or a cutoff times a frame change).
This module fixes ONE canonical form of these lifts, for a Sobolev datum `S` on a domain `d`:

* `jetMul S d Θ z`: the lift of `ξ ↦ Θ ξ` for an operator field `Θ : ℂ → V →L W`,
  `(a, b, c) ↦ (Θ a, Θ b + DΘ(S.first) a, Θ c + DΘ(S.second) a)`;
* `jetLift S d χ z`: the lift of multiplication by a real function `χ`,
  `(a, b, c) ↦ (χ a, χ b + Dχ(S.first) a, χ c + Dχ(S.second) a)` (derivatives within `d.surface`);
* defining properties: `weightedJet_smul` (`weightedJet (χ • ξ) = jetLift χ (weightedJet ξ)`) and
  `weightedJet_clm_apply` (`weightedJet (Θ ξ) = jetMul Θ (weightedJet ξ)`), `jetMul_smul_id`
  (`jetMul (χ • id) = jetLift χ`), germ invariance and the constant cases;
* `discBackwardJet_forward`: the jet of `backward ∘ forward` (`DiscTransplant`) is `jetMul` of the
  composite field, for two data that agree at the point up to a real factor `ε` on the frame
  (`ε = 1` on the polygon/cap necks, `ε = -1` on the reflected output neck);
* **the bridge to the chart form**: `jetMul_eq_stripFibreJetField`, `jetLift_eq_stripFibreJetField`:
  in a chart `Γ` in which the frame of `S` is the coordinate frame (`DΓ(S.first) = (1, 0)`,
  `DΓ(S.second) = (0, 1)`), the disc form is the chart form `stripFibreJetField` of the strip agent
  and of the neck maps of `cap-end-identification`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.NativeInterface
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {n : ℕ} {S : SobolevData} {d : Domain n}

/-! ### The two lifts -/

/-- **The jet lift of an operator field** `Θ`: `(a, b, c) ↦ (Θ a, Θ b + DΘ(S.first) a,
Θ c + DΘ(S.second) a)`, derivatives within the punctured surface. -/
@[expose] def jetMul (S : SobolevData) (d : Domain n) (Θ : ℂ → V →L[ℝ] W) (z : ℂ) :
    (V × V × V) →L[ℝ] (W × W × W) :=
  ((Θ z).comp (ContinuousLinearMap.fst ℝ V (V × V))).prod
    (((Θ z).comp ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        (fderivWithin ℝ Θ d.surface z (S.first z)).comp
          (ContinuousLinearMap.fst ℝ V (V × V))).prod
      ((Θ z).comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        (fderivWithin ℝ Θ d.surface z (S.second z)).comp
          (ContinuousLinearMap.fst ℝ V (V × V))))

theorem jetMul_apply (Θ : ℂ → V →L[ℝ] W) (z : ℂ) (a : V × V × V) :
    jetMul S d Θ z a = (Θ z a.1, Θ z a.2.1 + fderivWithin ℝ Θ d.surface z (S.first z) a.1,
      Θ z a.2.2 + fderivWithin ℝ Θ d.surface z (S.second z) a.1) := rfl

/-- **The jet lift of multiplication by a real function** `χ`:
`(a, b, c) ↦ (χ a, χ b + Dχ(S.first) a, χ c + Dχ(S.second) a)`. -/
@[expose] def jetLift (S : SobolevData) (d : Domain n) (χ : ℂ → ℝ) (z : ℂ) :
    (V × V × V) →L[ℝ] (V × V × V) :=
  (χ z • ContinuousLinearMap.fst ℝ V (V × V)).prod
    ((χ z • (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
        fderivWithin ℝ χ d.surface z (S.first z) • ContinuousLinearMap.fst ℝ V (V × V)).prod
      (χ z • (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
        fderivWithin ℝ χ d.surface z (S.second z) • ContinuousLinearMap.fst ℝ V (V × V)))

theorem jetLift_apply (χ : ℂ → ℝ) (z : ℂ) (a : V × V × V) :
    jetLift S d χ z a = (χ z • a.1, χ z • a.2.1 + fderivWithin ℝ χ d.surface z (S.first z) • a.1,
      χ z • a.2.2 + fderivWithin ℝ χ d.surface z (S.second z) • a.1) := rfl

/-! ### Defining properties -/

/-- **The defining property of `jetLift`**: the weighted jet of `χ • ξ` is the lift of the weighted
jet of `ξ`. -/
theorem weightedJet_smul {χ : ℂ → ℝ} {ξ : ℂ → V} {z : ℂ}
    (hz : UniqueDiffWithinAt ℝ d.surface z) (hχ : DifferentiableWithinAt ℝ χ d.surface z)
    (hξ : DifferentiableWithinAt ℝ ξ d.surface z) :
    weightedJet S d (fun w ↦ χ w • ξ w) z = jetLift S d χ z (weightedJet S d ξ z) := by
  have h := fderivWithin_fun_smul hz hχ hξ
  rw [weightedJet, weightedJet, h, jetLift_apply]
  simp only [Prod.smul_mk, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_add, Prod.mk.injEq]
  refine ⟨smul_comm _ _ _, ?_, ?_⟩ <;> module

/-- **The defining property of `jetMul`**: the weighted jet of `Θ ξ` is the lift of the weighted
jet of `ξ`. -/
theorem weightedJet_clm_apply {Θ : ℂ → V →L[ℝ] W} {ξ : ℂ → V} {z : ℂ}
    (hz : UniqueDiffWithinAt ℝ d.surface z) (hΘ : DifferentiableWithinAt ℝ Θ d.surface z)
    (hξ : DifferentiableWithinAt ℝ ξ d.surface z) :
    weightedJet S d (fun w ↦ Θ w (ξ w)) z = jetMul S d Θ z (weightedJet S d ξ z) := by
  rw [weightedJet, weightedJet, fderivWithin_clm_apply hz hΘ hξ, jetMul_apply]
  simp only [Prod.smul_mk, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply, map_smul, smul_add]

/-- `jetMul` of a scalar multiple of the identity is `jetLift`. -/
theorem jetMul_smul_id {χ : ℂ → ℝ} {z : ℂ} (hz : UniqueDiffWithinAt ℝ d.surface z)
    (hχ : DifferentiableWithinAt ℝ χ d.surface z) :
    jetMul S d (fun w ↦ χ w • ContinuousLinearMap.id ℝ V) z = jetLift S d χ z := by
  have h := fderivWithin_smul_const hz hχ (ContinuousLinearMap.id ℝ V)
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetMul_apply, jetLift_apply, h]
  simp

/-- The lift depends only on the germ of the field. -/
theorem jetMul_congr {Θ Θ' : ℂ → V →L[ℝ] W} {z : ℂ} (h : Θ =ᶠ[𝓝 z] Θ') :
    jetMul S d Θ z = jetMul S d Θ' z := by
  have h0 : Θ z = Θ' z := h.eq_of_nhds
  have h1 : fderivWithin ℝ Θ d.surface z = fderivWithin ℝ Θ' d.surface z :=
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h0
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetMul_apply, jetMul_apply, h0, h1]

/-- The scalar lift depends only on the germ of the function. -/
theorem jetLift_congr {χ χ' : ℂ → ℝ} {z : ℂ} (h : χ =ᶠ[𝓝 z] χ') :
    jetLift (V := V) S d χ z = jetLift S d χ' z := by
  have h0 : χ z = χ' z := h.eq_of_nhds
  have h1 : fderivWithin ℝ χ d.surface z = fderivWithin ℝ χ' d.surface z :=
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h0
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetLift_apply, jetLift_apply, h0, h1]

/-- A field vanishing near the point has vanishing lift. -/
theorem jetMul_eq_zero {Θ : ℂ → V →L[ℝ] W} {z : ℂ} (h : Θ =ᶠ[𝓝 z] fun _ ↦ 0) :
    jetMul S d Θ z = 0 := by
  rw [jetMul_congr h]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetMul_apply, fderivWithin_const_apply]
  simp

/-- A function equal to `1` near the point has the identity as lift. -/
theorem jetLift_eq_id {χ : ℂ → ℝ} {z : ℂ} (h : χ =ᶠ[𝓝 z] fun _ ↦ 1) :
    jetLift (V := V) S d χ z = ContinuousLinearMap.id ℝ (V × V × V) := by
  rw [jetLift_congr h]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetLift_apply, fderivWithin_const_apply]
  simp

/-- A function vanishing near the point has vanishing lift. -/
theorem jetLift_eq_zero {χ : ℂ → ℝ} {z : ℂ} (h : χ =ᶠ[𝓝 z] fun _ ↦ 0) :
    jetLift (V := V) S d χ z = 0 := by
  rw [jetLift_congr h]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetLift_apply, fderivWithin_const_apply]
  simp

/-- The scalar lift is additive in the function. -/
theorem jetLift_add {χ₁ χ₂ : ℂ → ℝ} {z : ℂ} (hz : UniqueDiffWithinAt ℝ d.surface z)
    (h₁ : DifferentiableWithinAt ℝ χ₁ d.surface z) (h₂ : DifferentiableWithinAt ℝ χ₂ d.surface z) :
    jetLift (V := V) S d (fun w ↦ χ₁ w + χ₂ w) z = jetLift S d χ₁ z + jetLift S d χ₂ z := by
  have h := fderivWithin_add hz h₁ h₂
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [add_apply, jetLift_apply, jetLift_apply, jetLift_apply]
  change _ = ((_ : V) + _, (_ : V) + _, (_ : V) + _)
  have h' : fderivWithin ℝ (fun w ↦ χ₁ w + χ₂ w) d.surface z =
      fderivWithin ℝ χ₁ d.surface z + fderivWithin ℝ χ₂ d.surface z := h
  rw [h']
  simp only [add_apply, add_smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> module

/-! ### Composites of the disc transplants -/

section Disc

variable {V₁ V₂ E : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {m : ℕ} {S' : SobolevData} {d' : Domain m}

/-- **The jet of `backward ∘ forward`** (`DiscTransplant`): at an open-disc point where both fields are
differentiable, the backward coefficient of a datum `S'` applied to the value and derivative of the
forward transplant (datum `S`) of a jet `a` is `jetMul S'` of the composite field `Ψ ∘ Φ`, applied to
`a` with its derivative slots multiplied by `ε`, when the frames of the data agree at `z` up to the
real factor `ε` and the weights agree. -/
theorem discBackwardJet_forward {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂} (hS : S.Valid d)
    {z : ℂ} (hz : z ∈ Floer.openDisc) (hΦ : DifferentiableAt ℝ Φ z)
    (hΨ : DifferentiableAt ℝ Ψ z) (ε : ℝ) (h1 : S'.first z = ε • S.first z)
    (h2 : S'.second z = ε • S.second z) (hw : S'.weight z = S.weight z) (a : V₁ × V₁ × V₁) :
    discBackwardJet S' d' Ψ z (discForwardValue S Φ z a, discForwardDeriv S d Φ z a) =
      jetMul S' d' (fun w ↦ (Ψ w).comp (Φ w)) z (a.1, ε • a.2.1, ε • a.2.2) := by
  have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hn : d.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hn' : d'.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d')
  have hcomp := fderiv_clm_comp hΨ hΦ
  rw [discBackwardJet_apply, jetMul_apply, fderivWithin_of_mem_nhds hn',
    fderivWithin_of_mem_nhds hn', hcomp, discForwardValue_apply, discForwardDeriv_apply,
    discForwardDeriv_apply, fderivWithin_of_mem_nhds hn]
  have hrec : S.weight z • ((polygonEuclideanJetCoefficient S z a).1,
      (polygonEuclideanJetCoefficient S z a).2 (S.first z),
      (polygonEuclideanJetCoefficient S z a).2 (S.second z)) = a :=
    weightedSlots_polygonEuclideanJetCoefficient hS hzS a
  generalize polygonEuclideanJetCoefficient S z a = j at hrec ⊢
  subst hrec
  simp only [h1, h2, hw, Prod.smul_mk, map_smul, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    smul_add, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;>
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul] <;> module

/-- **The value of `forward ∘ backward`**: when the two data have the same positive weight at `z`,
the forward value of the backward jet of a disc pair `p` is `Φ (Ψ p.1)`. -/
theorem discForwardValue_backward {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₁} {z : ℂ}
    (hw0 : S.weight z ≠ 0) (hw : S'.weight z = S.weight z) (p : E × (ℂ →L[ℝ] E)) :
    discForwardValue S Φ z (discBackwardJet S' d' Ψ z p) = Φ z (Ψ z p.1) := by
  rw [discForwardValue_apply, discBackwardJet_apply, polygonEuclideanJetCoefficient_apply, hw]
  simp only [Prod.smul_fst, smul_smul, inv_mul_cancel₀ hw0, one_smul]

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable [FiniteDimensional ℂ E]
  {F₁ : Fin (n + 1) → ℂ → Submodule ℝ V₁} {F₂ : Fin (m + 1) → ℂ → Submodule ℝ V₂}
  {Λ : Circle → Submodule ℝ E} {hp : (2 : ℝ≥0) < 4}

/-- **`backward ∘ forward` almost everywhere**, from the formulas of the two transplants. -/
theorem backward_forward_ae {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂}
    {Ta : PolygonW1p S d F₁ 4 →L[ℝ] boundarySubmodule hp id Λ}
    {Tb : boundarySubmodule hp id Λ →L[ℝ] PolygonW1p S' d' F₂ 4}
    (hTa₁ : ∀ x : PolygonW1p S d F₁ 4,
      valueL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardValue S Φ z (x.val z))
    (hTa₂ : ∀ x : PolygonW1p S d F₁ 4,
      derivativeL ((Ta x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardDeriv S d Φ z (x.val z))
    (hTb : ∀ u : boundarySubmodule hp id Λ, ((Tb u).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S'.measure]
      fun z ↦ discBackwardJet S' d' Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z,
        derivativeL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z))
    (x : PolygonW1p S d F₁ 4) :
    ((Tb (Ta x)).val : ℂ → V₂ × V₂ × V₂) =ᵐ[S'.measure] fun z ↦
      discBackwardJet S' d' Ψ z (discForwardValue S Φ z (x.val z),
        discForwardDeriv S d Φ z (x.val z)) := by
  have hac : S'.measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc S'
  filter_upwards [hTb (Ta x), hac.ae_eq (hTa₁ x), hac.ae_eq (hTa₂ x)] with z h1 h2 h3
  rw [h1, h2, h3]

/-- **The value of `forward ∘ backward` almost everywhere**, from the formulas of the two
transplants (the polygon datum `S` valid, so the disc measure is absolutely continuous). -/
theorem forward_backward_value_ae (hS : S.Valid d) {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₁}
    {Λ' : Circle → Submodule ℝ E}
    {Tb : boundarySubmodule hp id Λ →L[ℝ] PolygonW1p S d F₁ 4}
    {Ta : PolygonW1p S d F₁ 4 →L[ℝ] boundarySubmodule hp id Λ'}
    (hTa₁ : ∀ x : PolygonW1p S d F₁ 4,
      valueL ((Ta x : boundarySubmodule hp id Λ') : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
        =ᵐ[discMeasure] fun z ↦ discForwardValue S Φ z (x.val z))
    (hTb : ∀ u : boundarySubmodule hp id Λ, ((Tb u).val : ℂ → V₁ × V₁ × V₁) =ᵐ[S.measure]
      fun z ↦ discBackwardJet S d Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z,
        derivativeL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z))
    (u : boundarySubmodule hp id Λ) :
    valueL ((Ta (Tb u) : boundarySubmodule hp id Λ') : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
      =ᵐ[discMeasure] fun z ↦ Φ z (Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z)) := by
  have hac : discMeasure ≪ S.measure := polygonVolume_absolutelyContinuous hS
  filter_upwards [hTa₁ (Tb u), hac.ae_eq (hTb u), ae_restrict_mem isOpen_ball.measurableSet]
    with z h1 h2 hz
  have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  rw [h1, h2, discForwardValue_backward (hS.2.2.2.2.2 z hzS).1.ne' rfl]

end Disc

/-! ### The bridge to the chart form -/

/-- **Bridge to the chart form.** In a chart `Γ` in which the frame of `S` is the coordinate frame,
the lift of a field that is a chart pullback `A ∘ Γ` near `z` is `stripFibreJetField A` at `Γ z`. -/
theorem jetMul_eq_stripFibreJetField {Θ : ℂ → V →L[ℝ] W} {A : (ℝ × ℝ) → V →L[ℝ] W}
    {Γ : ℂ → ℝ × ℝ} {z : ℂ} (hz : d.surface ∈ 𝓝 z) (hΓ : DifferentiableAt ℝ Γ z)
    (hA : DifferentiableAt ℝ A (Γ z)) (h1 : fderiv ℝ Γ z (S.first z) = (1, 0))
    (h2 : fderiv ℝ Γ z (S.second z) = (0, 1)) (hΘ : Θ =ᶠ[𝓝 z] fun w ↦ A (Γ w)) :
    jetMul S d Θ z = stripFibreJetField A (Γ z) := by
  rw [jetMul_congr hΘ]
  have hd : fderivWithin ℝ (fun w ↦ A (Γ w)) d.surface z =
      (fderiv ℝ A (Γ z)).comp (fderiv ℝ Γ z) := by
    rw [fderivWithin_of_mem_nhds hz]
    exact fderiv_comp z hA hΓ
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [jetMul_apply, stripFibreJetField_apply, hd]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h1, h2]

/-- **Bridge to the chart form, scalar case.** If `χ` is a chart pullback `g ∘ Γ` near `z`, its lift
is `stripFibreJetField (g • id)` at `Γ z`. -/
theorem jetLift_eq_stripFibreJetField {χ : ℂ → ℝ} {g : ℝ × ℝ → ℝ} {Γ : ℂ → ℝ × ℝ} {z : ℂ}
    (hz : d.surface ∈ 𝓝 z) (hΓ : DifferentiableAt ℝ Γ z) (hg : DifferentiableAt ℝ g (Γ z))
    (h1 : fderiv ℝ Γ z (S.first z) = (1, 0)) (h2 : fderiv ℝ Γ z (S.second z) = (0, 1))
    (hχ : χ =ᶠ[𝓝 z] fun w ↦ g (Γ w)) :
    jetLift (V := V) S d χ z =
      stripFibreJetField (fun q ↦ g q • ContinuousLinearMap.id ℝ V) (Γ z) := by
  have hχd : DifferentiableAt ℝ χ z := (hg.comp z hΓ).congr_of_eventuallyEq hχ
  rw [← jetMul_smul_id (uniqueDiffWithinAt_of_mem_nhds hz) hχd.differentiableWithinAt]
  refine jetMul_eq_stripFibreJetField hz hΓ (hg.smul_const _) h1 h2 ?_
  filter_upwards [hχ] with w hw
  rw [hw]

end JainFirst.Unconditional.Polygon.Caps.Excision
