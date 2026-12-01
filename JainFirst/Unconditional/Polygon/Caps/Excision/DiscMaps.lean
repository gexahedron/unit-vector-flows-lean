module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficientBound
public import JainFirst.Unconditional.Polygon.Caps.Excision.JetLift
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscMapsCutoff

/-!
# The disc transplants of the excision (node `linear-excision`, disc half, items 1–3)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) (printed pp. 154–156), applied
to all ends at once as in (12.3), proved by excision: the polygon and the caps are moved to the glued
closed disc of McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Theorem C.1.10 (`excisionOperator M γ c`,
loop `excisionLoop M γ c`) by the cutoffs `β = Π_k cos θ_k(dep_k)` (polygon) and `σ_k = sin θ_k(dep_k)`
(cap of end `k`, `1` at the filled puncture), `θ_k = excisionAngle (c.ρ k)`, and the gauges
(`excisionGauge M`, constant cap gauges `excisionCapGauge M k`); targets by the transports
`excisionTarget M`, `excisionCapTarget M L k`. All maps in the ORIGINAL norms, through the generic
`exists_discForward`, `exists_discBackward`, `exists_discTarget`, `exists_polygonTarget`; every hypothesis is
discharged from the literal data:

* smoothness: the cutoffs are smooth on the whole closed disc (`contDiffOn_bodyCutoffOf`,
  `contDiffOn_capCutoffOf`), the gauges on the surface;
* compact support in the surface: `bodyRegionOf`, `capRegionOf`;
* plane conditions on the circle: `excisionLoop_polygon` (polygon), `excisionLoop_cap` (caps),
  `excisionLoop_smooth` for the backward maps.

Sources: `discA₁₃`, `discB₃₁`, `discA₂₃Out`, `discA₂₃In j`, `discB₃₂Out`, `discB₃₂In j`, assembled
`discA₂₃`, `discB₃₂`; targets: `discA₁₃Y`, `discB₃₁Y`, `discA₂₃OutY`, `discA₂₃InY j`, `discB₃₂OutY`,
`discB₃₂InY j`, assembled `discA₂₃Y`, `discB₃₂Y`; each with its almost-everywhere formula.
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

/-! ### The spaces of the glued problem -/

/-- **`X₃`**: the disc Sobolev space `W^{1,4}` with trace in the glued loop. -/
abbrev discSourceSpace (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L) : Type :=
  boundarySubmodule two_lt_four id (circlePlanes (excisionLoop M γ c))

/-- **`Y₃`**: the disc `L⁴` target. -/
abbrev discTargetSpace (_M : SelectedLocalModel G φ a hn X d₀ x z u) : Type :=
  DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

/-! ### The cutoffs and fields -/

section Fields

variable {L : ℝ} (c : ExcisionCut M L)

theorem excisionCut_pos : ∀ k, 0 < c.ρ k := fun k ↦ by linarith [c.four_lt k]

theorem excisionCut_nonneg : ∀ k, 0 ≤ c.ρ k := fun k ↦ (excisionCut_pos M c k).le

/-- **The polygon cutoff** `β = Π_k cos θ_k(dep_k)` of the cut. -/
abbrev excisionPolyCutoff : ℂ → ℝ := bodyCutoffOf (Rh) c.ρ

/-- **The cap cutoff of end `k`** `σ_k = sin θ_k(dep_k)` (`1` at `ζ_k`) of the cut. -/
abbrev excisionCapCutoff (k : Fin (n + 1)) : ℂ → ℝ := capCutoffOf (Rh) c.ρ k

/-- The forward polygon field `β • G`. -/
abbrev excisionPolyField (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  excisionPolyCutoff M c w • excisionGauge M w

/-- The backward polygon field `β • G⁻¹`. -/
abbrev excisionPolyFieldInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionPolyCutoff M c w • excisionGaugeInv M w

/-- The forward cap field `σ_k • Ĝ_k`. -/
abbrev excisionCapField (k : Fin (n + 1)) (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  excisionCapCutoff M c k w • excisionCapGauge M k

/-- The backward cap field `σ_k • Ĝ_k⁻¹`. -/
abbrev excisionCapFieldInv (k : Fin (n + 1)) (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionCapCutoff M c k w • (excisionCapGauge M k).inverse

/-- The polygon target field `β • excisionTarget`. -/
abbrev excisionPolyTargetField (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  excisionPolyCutoff M c w • excisionTarget M w

/-- The inverse polygon target field `β • excisionTarget⁻¹`. -/
abbrev excisionPolyTargetFieldInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionPolyCutoff M c w • excisionTargetInv M w

/-- The cap target field `σ_k • excisionCapTarget`. -/
abbrev excisionCapTargetField (k : Fin (n + 1)) (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  excisionCapCutoff M c k w • excisionCapTarget M L k w

/-- The inverse cap target field `σ_k • excisionCapTarget⁻¹`. -/
abbrev excisionCapTargetFieldInv (k : Fin (n + 1)) (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionCapCutoff M c k w • excisionCapTargetInv M L k w

theorem surface_subset_closedBall {m : ℕ} (e : Domain m) : e.surface ⊆ closedBall (0 : ℂ) 1 :=
  fun _ hw ↦ (mem_surface_iff'.1 hw).1

theorem contDiffOn_excisionPolyCutoff :
    ContDiffOn ℝ ∞ (excisionPolyCutoff M c) (closedBall (0 : ℂ) 1) := contDiffOn_bodyCutoffOf

theorem contDiffOn_excisionCapCutoff (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (excisionCapCutoff M c k) (closedBall (0 : ℂ) 1) :=
  contDiffOn_capCutoffOf (excisionCut_pos M c) k

/-- The cap region of end `k` lies in the surface of the cap of end `k`. -/
theorem capRegion_subset_capSurface (k : Fin (n + 1)) :
    capRegionOf (Rh) c.ρ k ⊆ (excisionCapDomain d₀ hn k).surface := by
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

end Fields

/-! ### Polygon ↔ disc, sources -/

section Polygon

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

theorem selectedSobolev_valid : (Sₕ).Valid d₀.val :=
  harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)

theorem excisionPolyCutoff_ne_zero_mem {w : ℂ} (h : excisionPolyCutoff M c w ≠ 0) :
    w ∈ bodyRegionOf (Rh) c.ρ := by
  by_contra hw
  exact h (bodyCutoffOf_eq_zero_of_not_mem hw)

theorem excisionCapCutoff_ne_zero_mem {k : Fin (n + 1)} {w : ℂ}
    (h : excisionCapCutoff M c k w ≠ 0) : w ∈ capRegionOf (Rh) c.ρ k := by
  by_contra hw
  exact h (capCutoffOf_eq_zero_of_not_mem hw)

theorem exists_discA₁₃ : ∃ T : M.W →L[ℝ] discSourceSpace M γ c,
    (∀ v : M.W, valueL ((T v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun z ↦ discForwardValue (Sₕ) (excisionPolyField M c) z (v.val z)) ∧
    (∀ v : M.W, derivativeL ((T v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun z ↦ discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) z (v.val z)) := by
  refine exists_discForward (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
    (((contDiffOn_excisionPolyCutoff M c).mono (surface_subset_closedBall _)).smul
      (contDiffOn_excisionGauge M)) (isCompact_bodyRegionOf (R := Rh) (ρ := c.ρ)) (bodyRegionOf_subset (R := Rh) (ρ := c.ρ)) ?_ two_lt_four ?_
  · intro w hw
    simp [bodyCutoffOf_eq_zero_of_not_mem hw]
  · intro i w hw v hv
    by_cases hβ : excisionPolyCutoff M c w = 0
    · simp [hβ]
    · have hr := excisionPolyCutoff_ne_zero_mem M c hβ
      rw [excisionLoop_polygon M γ c hw fun k ↦ hr.2 k]
      exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)

/-- **`R.a₁₃`: the polygon → disc transplant** `ξ ↦ β G ξ` (original norms). -/
@[expose] def discA₁₃ : M.W →L[ℝ] discSourceSpace M γ c := Classical.choose (exists_discA₁₃ M γ c)

/-- **Value of `R.a₁₃`**: `β G (ξ)`, the value read from the weighted jet. -/
theorem discA₁₃_value (v : M.W) :
    valueL ((discA₁₃ M γ c v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun z ↦ discForwardValue (Sₕ) (excisionPolyField M c) z (v.val z) :=
  (Classical.choose_spec (exists_discA₁₃ M γ c)).1 v

/-- **Derivative of `R.a₁₃`**: `D(β G) ξ + β G Dξ`, read from the weighted jet. -/
theorem discA₁₃_deriv (v : M.W) :
    derivativeL ((discA₁₃ M γ c v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun z ↦ discForwardDeriv (Sₕ) d₀.val (excisionPolyField M c) z (v.val z) :=
  (Classical.choose_spec (exists_discA₁₃ M γ c)).2 v

theorem exists_discB₃₁ : ∃ T : discSourceSpace M γ c →L[ℝ] M.W,
    ∀ u : discSourceSpace M γ c, ((T u).val : ℂ → Jet) =ᵐ[(Sₕ).measure] fun z ↦
      discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) z
        (valueL (u : W₄) z, derivativeL (u : W₄) z) := by
  refine exists_discBackward (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
    (((contDiffOn_excisionPolyCutoff M c).mono (surface_subset_closedBall _)).smul
      (contDiffOn_excisionGaugeInv M)) (isCompact_bodyRegionOf (R := Rh) (ρ := c.ρ)) (bodyRegionOf_subset (R := Rh) (ρ := c.ρ)) ?_ two_lt_four
    (excisionLoop_smooth M γ c) ?_
  · intro w hw
    simp [bodyCutoffOf_eq_zero_of_not_mem hw]
  · intro i w hw v hv
    by_cases hβ : excisionPolyCutoff M c w = 0
    · simp [hβ]
    · have hr := excisionPolyCutoff_ne_zero_mem M c hβ
      rw [excisionLoop_polygon M γ c hw fun k ↦ hr.2 k] at hv
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
      change excisionPolyCutoff M c w • excisionGaugeInv M w (excisionGauge M w p) ∈ _
      rw [excisionGaugeInv_apply M hr.1 p]
      exact Submodule.smul_mem _ _ hp

/-- **`R.b₃₁`: the disc → polygon transplant** `ζ ↦ β G⁻¹ ζ` (original norms). -/
@[expose] def discB₃₁ : discSourceSpace M γ c →L[ℝ] M.W := Classical.choose (exists_discB₃₁ M γ c)

/-- **Jet of `R.b₃₁`**: the weighted jet of `β G⁻¹ ζ`, from the value and derivative of `ζ`. -/
theorem discB₃₁_ae (u : discSourceSpace M γ c) :
    ((discB₃₁ M γ c u).val : ℂ → Jet) =ᵐ[(Sₕ).measure] fun z ↦
      discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) z
        (valueL (u : W₄) z, derivativeL (u : W₄) z) :=
  Classical.choose_spec (exists_discB₃₁ M γ c) u

end Polygon

/-! ### Polygon ↔ disc, targets -/

section PolygonTarget

variable {L : ℝ} (c : ExcisionCut M L)

theorem exists_discA₁₃Y : ∃ Q : PolygonLp (V := Fibre) (Sₕ) 4 →L[ℝ] discTargetSpace M,
    ∀ y, (Q y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦ excisionPolyTargetField M c z (y z) := by
  refine exists_discTarget (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
    (((contDiffOn_excisionPolyCutoff M c).mono (surface_subset_closedBall _)).continuousOn.smul
      (contDiffOn_excisionTarget M).continuousOn) (isCompact_bodyRegionOf (R := Rh) (ρ := c.ρ)) (bodyRegionOf_subset (R := Rh) (ρ := c.ρ)) ?_
  intro w hw
  simp [excisionPolyTargetField, bodyCutoffOf_eq_zero_of_not_mem hw]

/-- **`Q.a₁₃`: the polygon target → disc target transplant** `y ↦ β excisionTarget y`. -/
@[expose] def discA₁₃Y : PolygonLp (V := Fibre) (Sₕ) 4 →L[ℝ] discTargetSpace M :=
  Classical.choose (exists_discA₁₃Y M c)

theorem discA₁₃Y_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (discA₁₃Y M c y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun z ↦ excisionPolyCutoff M c z • excisionTarget M z (y z) :=
  Classical.choose_spec (exists_discA₁₃Y M c) y

theorem exists_discB₃₁Y : ∃ Q : discTargetSpace M →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4,
    ∀ y, (Q y : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun z ↦ excisionPolyTargetFieldInv M c z (y z) := by
  refine exists_polygonTarget (selectedSobolev_valid (G := G) (φ := φ) (d₀ := d₀) (hn := hn))
    (((contDiffOn_excisionPolyCutoff M c).mono (surface_subset_closedBall _)).continuousOn.smul
      (contDiffOn_excisionTargetInv M).continuousOn) (isCompact_bodyRegionOf (R := Rh) (ρ := c.ρ)) (bodyRegionOf_subset (R := Rh) (ρ := c.ρ)) ?_
  intro w hw
  simp [excisionPolyTargetFieldInv, bodyCutoffOf_eq_zero_of_not_mem hw]

/-- **`Q.b₃₁`: the disc target → polygon target transplant** `y ↦ β excisionTarget⁻¹ y`. -/
@[expose] def discB₃₁Y : discTargetSpace M →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  Classical.choose (exists_discB₃₁Y M c)

theorem discB₃₁Y_ae (y : discTargetSpace M) :
    (discB₃₁Y M c y : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      fun z ↦ excisionPolyCutoff M c z • excisionTargetInv M z (y z) :=
  Classical.choose_spec (exists_discB₃₁Y M c) y

end PolygonTarget

/-! ### Caps ↔ disc -/

section Caps

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

include c in
theorem capDataₖ_valid (k : Fin (n + 1)) : (excisionCapData d₀ hn (δ⋆) L k).Valid
    (excisionCapDomain d₀ hn k) :=
  excisionCapData_valid (δ⋆) c.L_nonneg k

include c in
/-- **The forward cap transplant of end `k`** for any plane field `F` equal to the literal cap planes. -/
theorem exists_discCapForward (k : Fin (n + 1)) {F : Fin 1 → ℂ → Submodule ℝ Fibre}
    (hF : ∀ w, F 0 w = excisionCapPlanes M γ L k w) :
    ∃ T : PolygonW1p (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) F 4 →L[ℝ]
        discSourceSpace M γ c,
      (∀ v : PolygonW1p (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) F 4,
        valueL ((T v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
          discForwardValue (excisionCapData d₀ hn (δ⋆) L k) (excisionCapField M c k) z (v.val z)) ∧
      (∀ v : PolygonW1p (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) F 4,
        derivativeL ((T v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
          discForwardDeriv (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k)
            (excisionCapField M c k) z (v.val z)) := by
  refine exists_discForward (capDataₖ_valid M c k)
    (((contDiffOn_excisionCapCutoff M c k).mono (surface_subset_closedBall _)).smul
      contDiffOn_const) (isCompact_capRegionOf (excisionCut_pos M c) k)
    (capRegion_subset_capSurface M c k) ?_ two_lt_four ?_
  · intro w hw
    simp [capCutoffOf_eq_zero_of_not_mem hw]
  · intro i w hw v hv
    by_cases hσ : excisionCapCutoff M c k w = 0
    · simp [hσ]
    · have hr := excisionCapCutoff_ne_zero_mem M c hσ
      rw [excisionLoop_cap M γ c hr]
      have hi : i = 0 := fin_one_eq_zero' i
      subst hi
      rw [hF] at hv
      exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)

include c in
/-- **The backward cap transplant of end `k`** for any plane field `F` equal to the literal cap planes. -/
theorem exists_discCapBackward (k : Fin (n + 1)) {F : Fin 1 → ℂ → Submodule ℝ Fibre}
    (hF : ∀ w, F 0 w = excisionCapPlanes M γ L k w) :
    ∃ T : discSourceSpace M γ c →L[ℝ]
        PolygonW1p (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) F 4,
      ∀ u : discSourceSpace M γ c, ((T u).val : ℂ → Jet) =ᵐ[(excisionCapData d₀ hn (δ⋆) L k).measure]
        fun z ↦ discBackwardJet (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k)
          (excisionCapFieldInv M c k) z (valueL (u : W₄) z, derivativeL (u : W₄) z) := by
  refine exists_discBackward (capDataₖ_valid M c k)
    (((contDiffOn_excisionCapCutoff M c k).mono (surface_subset_closedBall _)).smul
      contDiffOn_const) (isCompact_capRegionOf (excisionCut_pos M c) k)
    (capRegion_subset_capSurface M c k) ?_ two_lt_four (excisionLoop_smooth M γ c) ?_
  · intro w hw
    simp [capCutoffOf_eq_zero_of_not_mem hw]
  · intro i w hw v hv
    by_cases hσ : excisionCapCutoff M c k w = 0
    · simp [hσ]
    · have hr := excisionCapCutoff_ne_zero_mem M c hσ
      rw [excisionLoop_cap M γ c hr] at hv
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
      have hi : i = 0 := fin_one_eq_zero' i
      subst hi
      rw [hF]
      change excisionCapCutoff M c k w • (excisionCapGauge M k).inverse (excisionCapGauge M k p) ∈ _
      rw [ContinuousLinearMap.IsInvertible.inverse_apply_self (excisionCapGauge_isInvertible M k)]
      exact Submodule.smul_mem _ _ hp

/-- **`R.a₂₃`, output cap**: `η ↦ σ₀ Ĝ₀ η` (original norms). -/
@[expose] def discA₂₃Out : selectedOutputCapW M L γ.out →L[ℝ] discSourceSpace M γ c :=
  Classical.choose (exists_discCapForward M γ c 0 (F := outputCapPlanes (Rh) γ.out L)
    fun _ ↦ rfl)

theorem discA₂₃Out_value (v : selectedOutputCapW M L γ.out) :
    valueL ((discA₂₃Out M γ c v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardValue (outputCapSobolevData (Rh) L (δ⋆)) (excisionCapField M c 0) z (v.val z) :=
  (Classical.choose_spec (exists_discCapForward M γ c 0 (F := outputCapPlanes (Rh) γ.out L)
    fun _ ↦ rfl)).1 v

theorem discA₂₃Out_deriv (v : selectedOutputCapW M L γ.out) :
    derivativeL ((discA₂₃Out M γ c v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (outputCapSobolevData (Rh) L (δ⋆))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
        (excisionCapField M c 0) z (v.val z) :=
  (Classical.choose_spec (exists_discCapForward M γ c 0 (F := outputCapPlanes (Rh) γ.out L)
    fun _ ↦ rfl)).2 v

/-- **`R.a₂₃`, input cap `j`**: `η ↦ σ_{j+1} Ĝ_{j+1} η` (original norms). -/
@[expose] def discA₂₃In (j : Fin n) :
    selectedInputCapW M j.succ L (γ.inp j) →L[ℝ] discSourceSpace M γ c :=
  Classical.choose (exists_discCapForward M γ c j.succ
    (F := inputCapPlanes (Rh) (γ.inp j) j.succ L) fun _ ↦ rfl)

theorem discA₂₃In_value (j : Fin n) (v : selectedInputCapW M j.succ L (γ.inp j)) :
    valueL ((discA₂₃In M γ c j v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardValue (inputCapSobolevData (Rh) j.succ L (δ⋆)) (excisionCapField M c j.succ) z
        (v.val z) :=
  (Classical.choose_spec (exists_discCapForward M γ c j.succ
    (F := inputCapPlanes (Rh) (γ.inp j) j.succ L) fun _ ↦ rfl)).1 v

theorem discA₂₃In_deriv (j : Fin n) (v : selectedInputCapW M j.succ L (γ.inp j)) :
    derivativeL ((discA₂₃In M γ c j v : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (excisionCapField M c j.succ) z (v.val z) :=
  (Classical.choose_spec (exists_discCapForward M γ c j.succ
    (F := inputCapPlanes (Rh) (γ.inp j) j.succ L) fun _ ↦ rfl)).2 v

/-- **`R.b₃₂`, output cap**: `ζ ↦ σ₀ Ĝ₀⁻¹ ζ` (original norms). -/
@[expose] def discB₃₂Out : discSourceSpace M γ c →L[ℝ] selectedOutputCapW M L γ.out :=
  Classical.choose (exists_discCapBackward M γ c 0 (F := outputCapPlanes (Rh) γ.out L)
    fun _ ↦ rfl)

theorem discB₃₂Out_ae (u : discSourceSpace M γ c) :
    ((discB₃₂Out M γ c u).val : ℂ → Jet) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun z ↦
      discBackwardJet (outputCapSobolevData (Rh) L (δ⋆))
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
        (excisionCapFieldInv M c 0) z (valueL (u : W₄) z, derivativeL (u : W₄) z) :=
  Classical.choose_spec (exists_discCapBackward M γ c 0 (F := outputCapPlanes (Rh) γ.out L)
    fun _ ↦ rfl) u

/-- **`R.b₃₂`, input cap `j`**: `ζ ↦ σ_{j+1} Ĝ_{j+1}⁻¹ ζ` (original norms). -/
@[expose] def discB₃₂In (j : Fin n) :
    discSourceSpace M γ c →L[ℝ] selectedInputCapW M j.succ L (γ.inp j) :=
  Classical.choose (exists_discCapBackward M γ c j.succ
    (F := inputCapPlanes (Rh) (γ.inp j) j.succ L) fun _ ↦ rfl)

theorem discB₃₂In_ae (j : Fin n) (u : discSourceSpace M γ c) :
    ((discB₃₂In M γ c j u).val : ℂ → Jet) =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure]
      fun z ↦ discBackwardJet (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
        (excisionCapFieldInv M c j.succ) z (valueL (u : W₄) z, derivativeL (u : W₄) z) :=
  Classical.choose_spec (exists_discCapBackward M γ c j.succ
    (F := inputCapPlanes (Rh) (γ.inp j) j.succ L) fun _ ↦ rfl) u

set_option synthInstance.maxHeartbeats 400000 in
/-- **`R.a₂₃`: all caps → disc**, `η ↦ Σ_k σ_k Ĝ_k η_k`. -/
@[expose] def discA₂₃ : capSourceSpace M L γ →L[ℝ] discSourceSpace M γ c :=
  ((discA₂₃Out M γ c).comp (ContinuousLinearMap.fst ℝ (selectedOutputCapW M L γ.out)
      (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))) :
      capSourceSpace M L γ →L[ℝ] discSourceSpace M γ c) +
    ∑ j : Fin n, (((discA₂₃In M γ c j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j))
        j)).comp (ContinuousLinearMap.snd ℝ (selectedOutputCapW M L γ.out)
          (∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))) :
      capSourceSpace M L γ →L[ℝ] discSourceSpace M γ c)

set_option synthInstance.maxHeartbeats 400000 in
theorem discA₂₃_apply (η : capSourceSpace M L γ) :
    discA₂₃ M γ c η = discA₂₃Out M γ c η.1 + ∑ j : Fin n, discA₂₃In M γ c j (η.2 j) := by
  simp [discA₂₃]

/-- **`R.b₃₂`: disc → all caps**, `ζ ↦ (σ_k Ĝ_k⁻¹ ζ)_k`. -/
@[expose] def discB₃₂ : discSourceSpace M γ c →L[ℝ] capSourceSpace M L γ :=
  (discB₃₂Out M γ c).prod (ContinuousLinearMap.pi fun j ↦ discB₃₂In M γ c j)

theorem discB₃₂_apply (u : discSourceSpace M γ c) :
    discB₃₂ M γ c u = (discB₃₂Out M γ c u, fun j ↦ discB₃₂In M γ c j u) := rfl

end Caps

/-! ### Caps ↔ disc, targets -/

section CapTargets

variable {L : ℝ} (c : ExcisionCut M L)

include c in
/-- The target transplant cap `k` → disc, `y ↦ σ_k excisionCapTarget y`. -/
theorem exists_discCapTarget (k : Fin (n + 1)) :
    ∃ Q : PolygonLp (V := Fibre) (excisionCapData d₀ hn (δ⋆) L k) 4 →L[ℝ] discTargetSpace M,
      ∀ y, (Q y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦ excisionCapTargetField M c k z (y z) := by
  refine exists_discTarget (capDataₖ_valid M c k)
    (((contDiffOn_excisionCapCutoff M c k).mono (surface_subset_closedBall _)).continuousOn.smul
      (contDiffOn_excisionCapTarget M c.L_nonneg k).continuousOn)
    (isCompact_capRegionOf (excisionCut_pos M c) k) (capRegion_subset_capSurface M c k) ?_
  intro w hw
  simp [capCutoffOf_eq_zero_of_not_mem hw]

include c in
/-- The target transplant disc → cap `k`, `y ↦ σ_k excisionCapTarget⁻¹ y`. -/
theorem exists_discCapTargetInv (k : Fin (n + 1)) :
    ∃ Q : discTargetSpace M →L[ℝ] PolygonLp (V := Fibre) (excisionCapData d₀ hn (δ⋆) L k) 4,
      ∀ y, (Q y : ℂ → Fibre) =ᵐ[(excisionCapData d₀ hn (δ⋆) L k).measure]
        fun z ↦ excisionCapTargetFieldInv M c k z (y z) := by
  refine exists_polygonTarget (capDataₖ_valid M c k)
    (((contDiffOn_excisionCapCutoff M c k).mono (surface_subset_closedBall _)).continuousOn.smul
      (contDiffOn_excisionCapTargetInv M c.L_nonneg k).continuousOn)
    (isCompact_capRegionOf (excisionCut_pos M c) k) (capRegion_subset_capSurface M c k) ?_
  intro w hw
  simp [capCutoffOf_eq_zero_of_not_mem hw]

/-- **`Q.a₂₃`, output cap**: `y ↦ σ₀ excisionCapTarget₀ y`. -/
@[expose] def discA₂₃OutY : selectedOutputCapY M L →L[ℝ] discTargetSpace M :=
  Classical.choose (exists_discCapTarget M c 0)

theorem discA₂₃OutY_ae (y : selectedOutputCapY M L) :
    (discA₂₃OutY M c y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun z ↦ excisionCapCutoff M c 0 z • excisionCapTarget M L 0 z (y z) :=
  Classical.choose_spec (exists_discCapTarget M c 0) y

/-- **`Q.a₂₃`, input cap `j`**: `y ↦ σ_{j+1} excisionCapTarget_{j+1} y`. -/
@[expose] def discA₂₃InY (j : Fin n) : selectedInputCapY M j.succ L →L[ℝ] discTargetSpace M :=
  Classical.choose (exists_discCapTarget M c j.succ)

theorem discA₂₃InY_ae (j : Fin n) (y : selectedInputCapY M j.succ L) :
    (discA₂₃InY M c j y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun z ↦ excisionCapCutoff M c j.succ z • excisionCapTarget M L j.succ z (y z) :=
  Classical.choose_spec (exists_discCapTarget M c j.succ) y

/-- **`Q.b₃₂`, output cap**: `y ↦ σ₀ excisionCapTarget₀⁻¹ y`. -/
@[expose] def discB₃₂OutY : discTargetSpace M →L[ℝ] selectedOutputCapY M L :=
  Classical.choose (exists_discCapTargetInv M c 0)

theorem discB₃₂OutY_ae (y : discTargetSpace M) :
    (discB₃₂OutY M c y : ℂ → Fibre) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      fun z ↦ excisionCapCutoff M c 0 z • excisionCapTargetInv M L 0 z (y z) :=
  Classical.choose_spec (exists_discCapTargetInv M c 0) y

/-- **`Q.b₃₂`, input cap `j`**: `y ↦ σ_{j+1} excisionCapTarget_{j+1}⁻¹ y`. -/
@[expose] def discB₃₂InY (j : Fin n) : discTargetSpace M →L[ℝ] selectedInputCapY M j.succ L :=
  Classical.choose (exists_discCapTargetInv M c j.succ)

theorem discB₃₂InY_ae (j : Fin n) (y : discTargetSpace M) :
    (discB₃₂InY M c j y : ℂ → Fibre) =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure]
      fun z ↦ excisionCapCutoff M c j.succ z • excisionCapTargetInv M L j.succ z (y z) :=
  Classical.choose_spec (exists_discCapTargetInv M c j.succ) y

set_option synthInstance.maxHeartbeats 400000 in
/-- **`Q.a₂₃`: all cap targets → disc target**, `y ↦ Σ_k σ_k excisionCapTarget_k y_k`. -/
@[expose] def discA₂₃Y : capTargetSpace M L →L[ℝ] discTargetSpace M :=
  ((discA₂₃OutY M c).comp (ContinuousLinearMap.fst ℝ (selectedOutputCapY M L)
      (∀ j : Fin n, selectedInputCapY M j.succ L)) :
      capTargetSpace M L →L[ℝ] discTargetSpace M) +
    ∑ j : Fin n, (((discA₂₃InY M c j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin n ↦ selectedInputCapY M j.succ L)
        j)).comp (ContinuousLinearMap.snd ℝ (selectedOutputCapY M L)
          (∀ j : Fin n, selectedInputCapY M j.succ L)) :
      capTargetSpace M L →L[ℝ] discTargetSpace M)

set_option synthInstance.maxHeartbeats 400000 in
theorem discA₂₃Y_apply (y : capTargetSpace M L) :
    discA₂₃Y M c y = discA₂₃OutY M c y.1 + ∑ j : Fin n, discA₂₃InY M c j (y.2 j) := by
  simp [discA₂₃Y]

/-- **`Q.b₃₂`: disc target → all cap targets**, `y ↦ (σ_k excisionCapTarget_k⁻¹ y)_k`. -/
@[expose] def discB₃₂Y : discTargetSpace M →L[ℝ] capTargetSpace M L :=
  (discB₃₂OutY M c).prod (ContinuousLinearMap.pi fun j ↦ discB₃₂InY M c j)

theorem discB₃₂Y_apply (y : discTargetSpace M) :
    discB₃₂Y M c y = (discB₃₂OutY M c y, fun j ↦ discB₃₂InY M c j y) := rfl

end CapTargets

end JainFirst.Unconditional.Polygon.Caps.Excision
