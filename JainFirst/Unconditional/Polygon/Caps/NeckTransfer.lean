module

public import JainFirst.Unconditional.Polygon.Caps.CapTransfer
public import JainFirst.NativeInterface.PolygonEndLpInsertion

/-!
# Transfer of weighted completions across a neck (Seidel (11.9), the excision transplant)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, proof of (11.9): two surfaces with
strip-like ends are cut along a neck, and fields are moved from one surface to the other by a cutoff of
the neck coordinate. Where the two weighted norms (8.15)–(8.18) are given by the same density and the
same raw jets, the move is an identification in the ORIGINAL norms of both sides. This module is the
abstract measure-theoretic part, for two polygon completions `PolygonW1p S₁ d₁ F₁ 4`,
`PolygonW1p S₂ d₂ F₂ 4` and a measurable set `U` of the open disc on which the two measures agree:

* `measure_restrict_eq_of_density`: equal densities on `U ⊆ openDisc` give
  `S₁.measure.restrict U = S₂.measure.restrict U`;
* `neckTransferL`: the bounded map `f ↦ U.indicator f` from `L⁴(μ₁)` to `L⁴(μ₂)`, with its formula
  `neckTransferL_ae` and the isometry `norm_neckTransferL_of_ae_zero` on classes vanishing off `U`;
* `neckLpMap`: transfer after multiplication by an `L∞` field supported in `U` (target maps);
* `IsCoreField`, `neckJetMap`: transfer of raw jets after an `L∞` jet multiplier, codomain-restricted to
  the second completion as soon as every smooth generating field is sent to a smooth generating field
  (`neckJetMap_ae`);
* `indicator_comp_ae`: the formula of a composition of two such transfers.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.PolygonBodyLocalization

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Two polygon measures agree on a set of the open disc where their densities agree.** -/
theorem measure_restrict_eq_of_density (S₁ S₂ : SobolevData) {U : Set ℂ} (hU : MeasurableSet U)
    (hUD : U ⊆ openDisc) (hρ : ∀ z ∈ U, S₁.density z = S₂.density z) :
    S₁.measure.restrict U = S₂.measure.restrict U := by
  simp only [SobolevData.measure]
  rw [Measure.restrict_restrict hU, Measure.restrict_restrict hU, inter_eq_left.2 hUD,
    restrict_withDensity hU, restrict_withDensity hU]
  exact withDensity_congr_ae (ae_restrict_of_forall_mem hU hρ)

section Transfer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ₁ μ₂ : Measure ℂ} {U : Set ℂ}

/-- **The neck transfer** `f ↦ U.indicator f` from `L⁴(μ₁)` to `L⁴(μ₂)`, for measures agreeing on `U`. -/
@[expose] def neckTransferL (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U) :
    Lp E 4 μ₁ →L[ℝ] Lp E 4 μ₂ :=
  let restrict := LpToLpRestrictCLM ℂ E ℝ μ₁ 4 U
  let cast := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 4) h
  let insert := extendByZeroLpₗᵢ (F := E) (p := 4) ℝ μ₂ hU.nullMeasurableSet (subset_univ U)
  let E' := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 4) (Measure.restrict_univ (μ := μ₂))
  E'.toLinearIsometry.toContinuousLinearMap.comp (insert.toContinuousLinearMap.comp
    (cast.toLinearIsometry.toContinuousLinearMap.comp restrict))

/-- The neck transfer is the indicator of `U`. -/
theorem neckTransferL_ae (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    (f : Lp E 4 μ₁) : (neckTransferL hU h f : ℂ → E) =ᵐ[μ₂] U.indicator f := by
  set g := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 4) h (LpToLpRestrictCLM ℂ E ℝ μ₁ 4 U f) with hgdef
  have hg : (g : ℂ → E) =ᵐ[μ₂.restrict U] f := by
    have hA := ae_mono (le_of_eq h.symm)
    filter_upwards [(LpToLpRestrictCLM_coeFn ℝ U f).filter_mono hA] with z hz
    exact (coeFn_castLpₗᵢ (𝕜 := ℝ) h _ z).trans hz
  have hIns := coeFn_extendByZeroLpₗᵢ ℝ (t := (univ : Set ℂ)) hU.nullMeasurableSet
    (subset_univ _) g
  have hOn : (neckTransferL hU h f : ℂ → E) =ᵐ[μ₂] U.indicator g := by
    filter_upwards [ae_imp_of_ae_restrict hIns] with z hz
    change castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := μ₂))
      (extendByZeroLpₗᵢ ℝ μ₂ hU.nullMeasurableSet (subset_univ _) g) z = _
    rw [coeFn_castLpₗᵢ]
    exact hz (mem_univ _)
  exact hOn.trans ((ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1 hg)

/-- Almost-everywhere identities on `U` pass from `μ₁` to `μ₂`. -/
theorem indicator_ae_of_restrict_eq (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    {E' : Type} {f g : ℂ → E'} [Zero E'] (hfg : f =ᵐ[μ₁] g) :
    U.indicator f =ᵐ[μ₂] U.indicator g := by
  have h₁ : f =ᵐ[μ₁.restrict U] g := ae_restrict_of_ae hfg
  rw [h] at h₁
  exact (ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1 h₁

/-- **The neck transfer preserves the original norm** of every class vanishing off `U`. -/
theorem norm_neckTransferL_of_ae_zero (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    (f : Lp E 4 μ₁) (hf : ∀ᵐ z ∂μ₁, z ∉ U → f z = 0) : ‖neckTransferL hU h f‖ = ‖f‖ := by
  have hfU : (f : ℂ → E) =ᵐ[μ₁] U.indicator f := by
    filter_upwards [hf] with z hz
    by_cases hzU : z ∈ U
    · rw [indicator_of_mem hzU]
    · rw [indicator_of_notMem hzU, hz hzU]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (neckTransferL_ae hU h f),
    eLpNorm_congr_ae hfU, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet, h]

end Transfer

section Maps

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ₁ μ₂ : Measure ℂ} {U : Set ℂ}

/-- **Neck map of `L⁴` targets**: multiplication by an `L∞` field supported in `U`, then transfer. -/
@[expose] def neckLpMap (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    (τ : ℂ → E →L[ℝ] F) (hτ : MemLp (U.indicator τ) ∞ μ₁) : Lp E 4 μ₁ →L[ℝ] Lp F 4 μ₂ :=
  (neckTransferL hU h).comp (Lp.operatorMultiplication 4 (hτ.toLp _))

/-- The formula of a neck target map. -/
theorem neckLpMap_ae (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    (τ : ℂ → E →L[ℝ] F) (hτ : MemLp (U.indicator τ) ∞ μ₁) (y : Lp E 4 μ₁) :
    (neckLpMap hU h τ hτ y : ℂ → F) =ᵐ[μ₂] U.indicator (fun z ↦ τ z (y z)) := by
  have hm : (Lp.operatorMultiplication 4 (hτ.toLp _) y : ℂ → F) =ᵐ[μ₁]
      fun z ↦ U.indicator τ z (y z) := by
    filter_upwards [Lp.operatorMultiplication_ae (hτ.toLp _) y, hτ.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  refine (neckTransferL_ae hU h _).trans ((indicator_ae_of_restrict_eq hU h hm).trans ?_)
  refine EventuallyEq.of_eq (funext fun z ↦ ?_)
  by_cases hz : z ∈ U
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz]

end Maps

section Jets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n₁ n₂ : ℕ} {S₁ S₂ : SobolevData}
  {d₁ : Domain n₁} {d₂ : Domain n₂} {F₁ : Fin (n₁ + 1) → ℂ → Submodule ℝ V}
  {F₂ : Fin (n₂ + 1) → ℂ → Submodule ℝ V} {U : Set ℂ}

variable (d₁ F₁) in
/-- **Smooth generating fields** of a polygon completion (`polygonCore`): smooth on the punctured
closed disc, compactly supported in it, with the boundary condition on every side. -/
@[expose] def IsCoreField (ξ : ℂ → V) : Prop :=
  ContDiffOn ℝ ∞ ξ d₁.surface ∧ (∃ C : Set ℂ, IsCompact C ∧ C ⊆ d₁.surface ∧ tsupport ξ ⊆ C) ∧
    ∀ i z, z ∈ d₁.side i → ξ z ∈ F₁ i z

/-- The raw-jet map before restriction of the codomain. -/
@[expose] def neckJetLp (hU : MeasurableSet U) (h : S₁.measure.restrict U = S₂.measure.restrict U)
    (σ : ℂ → (V × V × V) →L[ℝ] (V × V × V)) (hσ : MemLp (U.indicator σ) ∞ S₁.measure) :
    Lp (V × V × V) 4 S₁.measure →L[ℝ] Lp (V × V × V) 4 S₂.measure :=
  neckLpMap hU h σ hσ

theorem neckJetLp_mapsTo_core (hU : MeasurableSet U)
    (h : S₁.measure.restrict U = S₂.measure.restrict U)
    (σ : ℂ → (V × V × V) →L[ℝ] (V × V × V)) (hσ : MemLp (U.indicator σ) ∞ S₁.measure)
    (hcore : ∀ ξ, IsCoreField d₁ F₁ ξ → ∃ ξ', IsCoreField d₂ F₂ ξ' ∧ ∀ z ∈ openDisc,
      weightedJet S₂ d₂ ξ' z = U.indicator (fun z ↦ σ z (weightedJet S₁ d₁ ξ z)) z) :
    MapsTo (neckJetLp hU h σ hσ) (polygonCore S₁ d₁ F₁ 4) (polygonCore S₂ d₂ F₂ 4) := by
  rintro x ⟨ξ, hξ, hsupp, hF, hx⟩
  obtain ⟨ξ', ⟨hξ', hsupp', hF'⟩, hjet⟩ := hcore ξ ⟨hξ, hsupp, hF⟩
  refine ⟨ξ', hξ', hsupp', hF', ?_⟩
  have h1 := neckLpMap_ae hU h σ hσ x
  have h2 : (fun z ↦ σ z (x z)) =ᵐ[S₁.measure] fun z ↦ σ z (weightedJet S₁ d₁ ξ z) := by
    filter_upwards [hx] with z hz
    rw [hz]
  have h3 := indicator_ae_of_restrict_eq hU h h2
  filter_upwards [h1, h3, ae_mem_polygonOpenDisc S₂] with z hz1 hz3 hzD
  change (neckLpMap hU h σ hσ x : ℂ → V × V × V) z = _
  rw [hz1, hz3, hjet z hzD]

/-- **The neck jet map** `PolygonW1p S₁ d₁ F₁ 4 → PolygonW1p S₂ d₂ F₂ 4`: multiplication of the raw
jet by `σ` on `U`, transferred, when every smooth generating field goes to a smooth generating field. -/
@[expose] def neckJetMap (hU : MeasurableSet U) (h : S₁.measure.restrict U = S₂.measure.restrict U)
    (σ : ℂ → (V × V × V) →L[ℝ] (V × V × V)) (hσ : MemLp (U.indicator σ) ∞ S₁.measure)
    (hcore : ∀ ξ, IsCoreField d₁ F₁ ξ → ∃ ξ', IsCoreField d₂ F₂ ξ' ∧ ∀ z ∈ openDisc,
      weightedJet S₂ d₂ ξ' z = U.indicator (fun z ↦ σ z (weightedJet S₁ d₁ ξ z)) z) :
    PolygonW1p S₁ d₁ F₁ 4 →L[ℝ] PolygonW1p S₂ d₂ F₂ 4 :=
  ((neckJetLp hU h σ hσ).comp (PolygonW1p S₁ d₁ F₁ 4).subtypeL).codRestrict
    (PolygonW1p S₂ d₂ F₂ 4) (fun x ↦ mapsTo_closedSpan_of_mapsTo_core _
      (neckJetLp_mapsTo_core hU h σ hσ hcore) x.property)

/-- **The formula of a neck jet map** on every completed field. -/
theorem neckJetMap_ae (hU : MeasurableSet U) (h : S₁.measure.restrict U = S₂.measure.restrict U)
    (σ : ℂ → (V × V × V) →L[ℝ] (V × V × V)) (hσ : MemLp (U.indicator σ) ∞ S₁.measure)
    (hcore : ∀ ξ, IsCoreField d₁ F₁ ξ → ∃ ξ', IsCoreField d₂ F₂ ξ' ∧ ∀ z ∈ openDisc,
      weightedJet S₂ d₂ ξ' z = U.indicator (fun z ↦ σ z (weightedJet S₁ d₁ ξ z)) z)
    (x : PolygonW1p S₁ d₁ F₁ 4) :
    ((neckJetMap hU h σ hσ hcore x : PolygonW1p S₂ d₂ F₂ 4) : ℂ → V × V × V) =ᵐ[S₂.measure]
      U.indicator (fun z ↦ σ z (x.val z)) :=
  neckLpMap_ae hU h σ hσ x.val

end Jets

section Compose

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {μ₁ μ₂ : Measure ℂ} {U : Set ℂ}

/-- **Composition of two neck formulas**: if `g = U.indicator (σ f)` `μ₂`-a.e. and the measures agree on
`U`, then `U.indicator (τ g) = U.indicator (τ σ f)` `μ₁`-a.e. -/
theorem indicator_comp_ae (hU : MeasurableSet U) (h : μ₁.restrict U = μ₂.restrict U)
    {g : ℂ → F} {f : ℂ → E} (σ : ℂ → E →L[ℝ] F) (τ : ℂ → F →L[ℝ] G)
    (hg : g =ᵐ[μ₂] U.indicator (fun z ↦ σ z (f z))) :
    U.indicator (fun z ↦ τ z (g z)) =ᵐ[μ₁] U.indicator (fun z ↦ τ z (σ z (f z))) := by
  have h' : g =ᵐ[μ₂.restrict U] fun z ↦ σ z (f z) := by
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem hU] with z hz hzU
    rw [hz, indicator_of_mem hzU]
  rw [← h] at h'
  apply (ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1
  filter_upwards [h'] with z hz
  rw [hz]

end Compose

end JainFirst.Unconditional.Polygon.Caps
