module

public import JainFirst.Unconditional.Polygon.Caps.Excision.MixedCross

/-!
# The mixed excision identities into the strips (node `linear-excision`, assembly)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3), proved by excision: the second mixed identity
`cross₄ : a₁₄ b₃₁ = a₂₄ b₃₂` of `Caps/ExcisionAlgebra.lean` (the two routes glued disc → strips agree).

Both routes carry the cutoff `cos θ_k · sin θ_k (dep_k)`: the polygon route the strip read cutoff `sin θ_k`
(frame `C_k`, targets the LITERAL `T_k`) times the body cutoff `β` (field `β G⁻¹`), the cap route the strip read
cutoff `cos θ_k` times the cap cutoff `σ_k` (field `σ_k Ĝ_k⁻¹`). On the support `[ρ_k, ρ_k + 1] ⊂ (a_k + 1, L)`
the composite fields agree near every point (`G⁻¹ = Ci_k ∘ Ĝ_k⁻¹`, `C_k ∘ Ci_k = 1`), the cap weight ratio is
`1`, the polygon and the cap data agree (the output cap frame is minus the polygon frame, whence `jetSign`), and
the target transports are related by `excisionCapTargetInv_excisionTarget`. Strip jets are compared through the
chain rule `stripFibreJetField A (Γ z) ∘ discBackwardJet S d Ψ z = discBackwardJet S d ((A ∘ Γ) Ψ) z`
(`mixed_stripFibreJetField_discBackwardJet`), in the chart `Γ_k` in which the polygon frame is the coordinate frame
(`fderiv_chartCoordinate_frame`).

* `mixedCross₄ : (stripA₁₄ M c).comp (discB₃₁ M γ c) = (stripA₂₄ M γ c).comp (discB₃₂ M γ c)`;
* `mixedCross₄Y : (stripA₁₄Y M c).comp (discB₃₁Y M c) = (stripA₂₄Y M c).comp (discB₃₂Y M c)`.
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
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "EJet" => ((Fin rk → ℂ) × (ℂ →L[ℝ] (Fin rk → ℂ)))

/-! ### Jet calculus of the backward disc transplant -/

section Generic

/-- **Chain rule of the backward transplant**: in a chart `Γ` in which the frame of `S` is the coordinate
frame, the strip jet lift of a frame field `A` composed with the backward coefficient of `Ψ` is the backward
coefficient of the composite field `(A ∘ Γ) Ψ`. -/
theorem mixed_stripFibreJetField_discBackwardJet {m : ℕ} {S : SobolevData} {d : Domain m}
    {A : Point → Fibre →L[ℝ] Fibre} {Ψ : ℂ → (Fin rk → ℂ) →L[ℝ] Fibre} {Γ : ℂ → Point} {w : ℂ}
    (hd : d.surface ∈ 𝓝 w) (hΓ : DifferentiableAt ℝ Γ w) (hA : DifferentiableAt ℝ A (Γ w))
    (hΨ : DifferentiableAt ℝ Ψ w) (h1 : fderiv ℝ Γ w (S.first w) = (1, 0))
    (h2 : fderiv ℝ Γ w (S.second w) = (0, 1)) (p : EJet) :
    stripFibreJetField A (Γ w) (discBackwardJet S d Ψ w p) =
      discBackwardJet S d (fun y ↦ (A (Γ y)).comp (Ψ y)) w p := by
  have hAΓ : DifferentiableAt ℝ (fun y ↦ A (Γ y)) w := hA.comp w hΓ
  have hcomp := fderiv_clm_comp hAΓ hΨ
  have hAd : fderiv ℝ (fun y ↦ A (Γ y)) w = (fderiv ℝ A (Γ w)).comp (fderiv ℝ Γ w) :=
    fderiv_comp w hA hΓ
  rw [discBackwardJet_apply, discBackwardJet_apply, fderivWithin_of_mem_nhds hd,
    fderivWithin_of_mem_nhds hd, hcomp, hAd, stripFibreJetField_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, h1, h2, smul_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_add] <;> abel

/-- The backward coefficient depends only on the germ of the field. -/
theorem mixed_discBackwardJet_congr {m : ℕ} {S : SobolevData} {d : Domain m}
    {Ψ Ψ' : ℂ → (Fin rk → ℂ) →L[ℝ] Fibre} {w : ℂ} (h : Ψ =ᶠ[𝓝 w] Ψ') :
    discBackwardJet S d Ψ w = discBackwardJet S d Ψ' w := by
  have h0 : Ψ w = Ψ' w := h.eq_of_nhds
  have h1 : fderivWithin ℝ Ψ d.surface w = fderivWithin ℝ Ψ' d.surface w :=
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h0
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [discBackwardJet_apply, discBackwardJet_apply, h0, h1]

/-- A field vanishing near the point has vanishing backward coefficient. -/
theorem mixed_discBackwardJet_eq_zero {m : ℕ} {S : SobolevData} {d : Domain m}
    {Ψ : ℂ → (Fin rk → ℂ) →L[ℝ] Fibre} {w : ℂ} (h : Ψ =ᶠ[𝓝 w] fun _ ↦ 0) (p : EJet) :
    discBackwardJet S d Ψ w p = 0 := by
  rw [mixed_discBackwardJet_congr h, discBackwardJet_apply, fderivWithin_const_apply]
  simp

/-- Two data with the same frame and weight at an interior point have the same backward coefficient. -/
theorem mixed_discBackwardJet_eq_of_frame {m m' : ℕ} {S S' : SobolevData} {d : Domain m} {d' : Domain m'}
    {Ψ : ℂ → (Fin rk → ℂ) →L[ℝ] Fibre} {w : ℂ} (hd : d.surface ∈ 𝓝 w) (hd' : d'.surface ∈ 𝓝 w)
    (h1 : S'.first w = S.first w) (h2 : S'.second w = S.second w) (hw : S'.weight w = S.weight w) :
    discBackwardJet S' d' Ψ w = discBackwardJet S d Ψ w := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [discBackwardJet_apply, discBackwardJet_apply, fderivWithin_of_mem_nhds hd,
    fderivWithin_of_mem_nhds hd', h1, h2, hw]

/-- **A datum with the reflected frame**: if the frame of `S'` is minus the frame of `S` (same weight), the
backward coefficient of `S'` is the jet reflection `jetSign` of that of `S`. -/
theorem mixed_jetSign_discBackwardJet {m m' : ℕ} {S S' : SobolevData} {d : Domain m} {d' : Domain m'}
    {Ψ : ℂ → (Fin rk → ℂ) →L[ℝ] Fibre} {w : ℂ} (hd : d.surface ∈ 𝓝 w) (hd' : d'.surface ∈ 𝓝 w)
    (h1 : S'.first w = -S.first w) (h2 : S'.second w = -S.second w) (hw : S'.weight w = S.weight w)
    (p : EJet) :
    jetSign (discBackwardJet S' d' Ψ w p) = discBackwardJet S d Ψ w p := by
  rw [discBackwardJet_apply, discBackwardJet_apply, fderivWithin_of_mem_nhds hd,
    fderivWithin_of_mem_nhds hd', h1, h2, hw, jetSign_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, map_neg, neg_apply] <;> module

end Generic

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "W₄" => DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-! ### The neck fields -/

/-- The common field of the two routes on the neck of end `k`: `cos θ_k sin θ_k (dep_k) • Ĝ_k⁻¹`. -/
abbrev mixedNeckField (k : Fin (n + 1)) (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionCosSin (c.ρ k) ((Rh).endDepth k w) • (excisionCapGauge M k).inverse

theorem mixed_surface_mem_nhds {m : ℕ} (d : Domain m) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    d.surface ∈ 𝓝 w :=
  mem_of_superset (isOpen_ball.mem_nhds hw) (openDisc_subset_surface' (d := d))

/-- **The inverse gauge on the neck**: `G⁻¹ = Ci_k ∘ Ĝ_k⁻¹` beyond `a_k + 1`. -/
theorem mixed_excisionGaugeInv_deep {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (hk : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w) (y : Fin rk → ℂ) :
    excisionGaugeInv M w y =
      (selectedEndModel M k).Ci ((Rh).chartCoordinate k w) ((excisionCapGauge M k).inverse y) := by
  have hq : (Rh).chartCoordinate k w ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    endDeep_of_collar M k ((Rh).chartCoordinate_mem_closedStrip k hw)
      (by rw [← endDepth_eq_signed]; linarith)
  have hG : excisionGauge M w ((selectedEndModel M k).Ci ((Rh).chartCoordinate k w)
      ((excisionCapGauge M k).inverse y)) = y := by
    rw [excisionGauge_deep M hw hk, ContinuousLinearMap.comp_apply,
      ((selectedEndModel M k).C_inv _ hq _).2,
      ContinuousLinearMap.IsInvertible.self_apply_inverse (excisionCapGauge_isInvertible M k)]
  conv_lhs => rw [← hG]
  exact excisionGaugeInv_apply M hw _

/-- Near a neck point, an open set of neck points. -/
theorem mixed_eventually_neck {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M k + 1 < (Rh).endDepth k w) (h2 : (Rh).endDepth k w < L) :
    ∀ᶠ y in 𝓝 w, y ∈ Floer.openDisc ∧ selectedDeepDepth M k + 1 < (Rh).endDepth k y ∧
      (Rh).endDepth k y < L := by
  have hc := ((Rh).endDepth_contDiffAt k (openDisc_subset_surface' hw)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hw, hc.eventually (Ioi_mem_nhds h1),
    hc.eventually (Iio_mem_nhds h2)] with y hy hy1 hy2
  exact ⟨hy, hy1, hy2⟩

/-- **The polygon route on the neck**: `sin θ_k C_k` read after `β G⁻¹` is the neck field. -/
theorem mixed_polyComposite (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M k + 1 < (Rh).endDepth k w) (h2 : (Rh).endDepth k w < L) :
    (fun y ↦ (windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).C
        ((Rh).chartCoordinate k y)).comp (excisionPolyFieldInv M c y)) =ᶠ[𝓝 w]
      mixedNeckField M c k := by
  filter_upwards [mixed_eventually_neck M hw h1 h2] with y ⟨hy, hy1, hy2⟩
  have hys := openDisc_subset_surface' (d := d₀.val) hy
  have hq : (Rh).chartCoordinate k y ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    endDeep_of_collar M k ((Rh).chartCoordinate_mem_closedStrip k hys)
      (by rw [← endDepth_eq_signed]; linarith)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, windowFrame_apply, ← endDepth_eq_signed, smul_apply,
    map_smul, mixed_excisionGaugeInv_deep M hys hy1.le, ((selectedEndModel M k).C_inv _ hq _).2, smul_smul,
    mul_comm, mixed_polyCutoff_mul M c k hy, mixedNeckField, smul_apply]

/-- **The polygon route on the neck, jets**. -/
theorem mixed_polyJet (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M k + 1 < (Rh).endDepth k w) (h2 : (Rh).endDepth k w < L) (p : EJet) :
    stripFibreJetField (windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).C)
        ((Rh).chartCoordinate k w) (discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) w p) =
      discBackwardJet (Sₕ) d₀.val (mixedNeckField M c k) w p := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  set q := (Rh).chartCoordinate k w with hqdef
  have hqC : q ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip k hws
  have hst : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q := by
    rw [← endDepth_eq_signed]
    linarith [selectedDeep_start_lt M k (le_refl (selectedDeepDepth M k + 1))]
  have hI : q ∈ endInterior k :=
    (capNeckRegion_spec (Rh) k (selectedDeepDepth_add_one_nonneg M k)
      (show w ∈ capNeckRegion (Rh) k (selectedDeepDepth M k + 1) L from
        ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
  have hqO : q ∈ openStrip := endInterior_subset_openStrip _ hI
  have he : ((Kd).endChart k).toFun q = w := endChart_chartCoordinate_of_mem M hw hI
  obtain ⟨hf1, hf2⟩ := fderiv_chartCoordinate_frame M hqO hst
  rw [he] at hf1 hf2
  have hN : closedStrip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hqO) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hA : DifferentiableAt ℝ (windowFrame (decide (k = 0)) (excisionSin (c.ρ k))
      (selectedEndModel M k).C) q :=
    (((tailFrame_spec (selectedEndModel M k) (polySinCutoff M c k) (selectedEndModel M k).C
      (selectedEndModel M k).C_smooth (endFrame_bound_C (selectedEndModel M k))).1).contDiffAt
        hN).differentiableAt (by simp)
  have hΓ : DifferentiableAt ℝ ((Rh).chartCoordinate k) w :=
    ((Rh).chartCoordinate_contDiffAt k hws).differentiableAt (by simp)
  have hΨ : DifferentiableAt ℝ (excisionPolyFieldInv M c) w :=
    ((contDiffAt_bodyCutoffOf hw).differentiableAt (by simp)).smul
      (((contDiffOn_excisionGaugeInv M).contDiffAt (mixed_surface_mem_nhds d₀.val hw)).differentiableAt
        (by simp))
  rw [mixed_stripFibreJetField_discBackwardJet (mixed_surface_mem_nhds d₀.val hw) hΓ hA hΨ hf1 hf2,
    mixed_discBackwardJet_congr (mixed_polyComposite M c k hw h1 h2)]

/-- **The polygon route beyond the neck vanishes**: `β = 0` near points deeper than `ρ_k + 1`. -/
theorem mixed_polyJet_deep (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h : c.ρ k + 1 < (Rh).endDepth k w) (p : EJet) :
    discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) w p = 0 := by
  refine mixed_discBackwardJet_eq_zero ?_ p
  have hβ := bodyCutoffOf_eventually_zero (R := Rh) (ρ := c.ρ) hw fun hr ↦ (not_le.2 h) (hr.2 k)
  filter_upwards [hβ] with y hy
  change excisionPolyCutoff M c y • excisionGaugeInv M y = 0
  rw [show excisionPolyCutoff M c y = 0 from hy]
  exact zero_smul ℝ (excisionGaugeInv M y)

/-- **The cap route before the neck vanishes**: `σ_k = 0` near points shallower than `ρ_k`. -/
theorem mixed_capJet_shallow {m : ℕ} {S : SobolevData} {d : Domain m} (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ Floer.openDisc) (h : (Rh).endDepth k w < c.ρ k) (p : EJet) :
    discBackwardJet S d (excisionCapFieldInv M c k) w p = 0 := by
  refine mixed_discBackwardJet_eq_zero ?_ p
  have hσ := capCutoffOf_eventually_zero (R := Rh) (ρ := c.ρ) (k := k) hw fun hr ↦ by
    rcases hr with hr | ⟨-, hr⟩
    · exact (ne_of_lt (mem_ball_zero_iff.1 hw))
        (mem_sphere_zero_iff_norm.1 (hr ▸ d₀.val.puncture_mem_discBoundary k))
    · exact (not_le.2 h) hr
  filter_upwards [hσ] with y hy
  change excisionCapCutoff M c k y • (excisionCapGauge M k).inverse = 0
  rw [show excisionCapCutoff M c k y = 0 from hy]
  exact zero_smul ℝ (excisionCapGauge M k).inverse

/-- **The input cap route on the neck, jets**: `cos θ` read after `σ_{j+1} Ĝ_{j+1}⁻¹` (cap datum) is the
neck field (polygon datum). -/
theorem mixed_inputCapJet (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M j.succ + 1 < (Rh).endDepth j.succ w) (h2 : (Rh).endDepth j.succ w < L)
    (p : EJet) :
    stripFibreJetField (stripCosFrame (c.ρ j.succ)) ((Rh).chartCoordinate j.succ w)
        (discBackwardJet (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
          (excisionCapFieldInv M c j.succ) w p) =
      discBackwardJet (Sₕ) d₀.val (mixedNeckField M c j.succ) w p := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  set q := (Rh).chartCoordinate j.succ w with hqdef
  have hqC : q ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip j.succ hws
  have hdep : ∀ y, (Rh).endDepth j.succ y = ((Rh).chartCoordinate j.succ y).1 := fun y ↦ by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  have hst : (selectedEndModel M j.succ).start < signedStripTailLength (decide (j.succ = 0)) q := by
    rw [← endDepth_eq_signed]
    linarith [selectedDeep_start_lt M j.succ (le_refl (selectedDeepDepth M j.succ + 1))]
  have hI : q ∈ endInterior j.succ :=
    (capNeckRegion_spec (Rh) j.succ (selectedDeepDepth_add_one_nonneg M j.succ)
      (show w ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L from
        ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
  have hqO : q ∈ openStrip := endInterior_subset_openStrip _ hI
  have he : ((Kd).endChart j.succ).toFun q = w := endChart_chartCoordinate_of_mem M hw hI
  obtain ⟨hf1, hf2⟩ := fderiv_chartCoordinate_frame M hqO hst
  rw [he] at hf1 hf2
  have hsep : 1 ≤ q.1 := by
    have := selectedDeep_start_add_four_le M j.succ (le_refl (selectedDeepDepth M j.succ + 1))
    rw [hdep] at h1
    linarith [(selectedEndModel M j.succ).start_nonneg]
  have h2' : q.1 ≤ L := by rw [hdep] at h2; exact h2.le
  obtain ⟨hc1, hc2, -, hcw⟩ := inputCapSobolevData_eq_polygon (Rh) j.succ (Fin.succ_ne_zero j)
    (L := L) (δ := δ⋆) hsep h2' hqC
  rw [strip_chartCoordinate_of_openDisc (Rh) j.succ hw, ← harmonicPolygonSobolevData_eq] at hc1 hc2 hcw
  rw [mixed_discBackwardJet_eq_of_frame (mixed_surface_mem_nhds d₀.val hw)
    (mixed_surface_mem_nhds (inputCapDomain d₀.val) hw) hc1 hc2 hcw]
  have hA : DifferentiableAt ℝ (stripCosFrame (V := Fibre) (c.ρ j.succ)) q := by
    rw [stripCosFrame_eq_windowFrame]
    exact differentiable_windowFrame_id false (contDiff_excisionCos _) q
  have hΓ : DifferentiableAt ℝ ((Rh).chartCoordinate j.succ) w :=
    ((Rh).chartCoordinate_contDiffAt j.succ hws).differentiableAt (by simp)
  have hΨ : DifferentiableAt ℝ (excisionCapFieldInv M c j.succ) w :=
    ((contDiffAt_capCutoffOf j.succ hw).differentiableAt (by simp)).smul_const _
  rw [mixed_stripFibreJetField_discBackwardJet (mixed_surface_mem_nhds d₀.val hw) hΓ hA hΨ hf1 hf2]
  refine congrArg (fun T ↦ T p) (mixed_discBackwardJet_congr ?_)
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, stripCosFrame, smul_apply, ContinuousLinearMap.id_apply,
    smul_apply, mixed_capCutoff M c j.succ hy, smul_smul, ← hdep, mixedNeckField, smul_apply,
    excisionCosSin]

/-- **The output cap route on the neck, jets** (`jetSign` reflects the cap jet into the polygon frame). -/
theorem mixed_outputCapJet {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M 0 + 1 < (Rh).endDepth 0 w) (h2 : (Rh).endDepth 0 w < L) (p : EJet) :
    stripFibreJetField (stripCosFrameRev (c.ρ 0)) ((Rh).chartCoordinate 0 w)
        (jetSign (discBackwardJet (outputCapSobolevData (Rh) L (δ⋆))
          (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
          (excisionCapFieldInv M c 0) w p)) =
      discBackwardJet (Sₕ) d₀.val (mixedNeckField M c 0) w p := by
  have hws := openDisc_subset_surface' (d := d₀.val) hw
  set q := (Rh).chartCoordinate 0 w with hqdef
  have hqC : q ∈ closedStrip := (Rh).chartCoordinate_mem_closedStrip 0 hws
  have hdep : ∀ y, (Rh).endDepth 0 y = -((Rh).chartCoordinate 0 y).1 := fun y ↦ by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength]
  have hst : (selectedEndModel M 0).start < signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q := by
    rw [← endDepth_eq_signed]
    linarith [selectedDeep_start_lt M 0 (le_refl (selectedDeepDepth M 0 + 1))]
  have hI : q ∈ endInterior (0 : Fin (n + 1)) :=
    (capNeckRegion_spec (Rh) 0 (selectedDeepDepth_add_one_nonneg M 0)
      (show w ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L from
        ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
  have hqO : q ∈ openStrip := endInterior_subset_openStrip _ hI
  have he : ((Kd).endChart 0).toFun q = w := endChart_chartCoordinate_of_mem M hw hI
  obtain ⟨hf1, hf2⟩ := fderiv_chartCoordinate_frame M hqO hst
  rw [he] at hf1 hf2
  have hsep : 1 ≤ -q.1 := by
    have := selectedDeep_start_add_four_le M 0 (le_refl (selectedDeepDepth M 0 + 1))
    rw [hdep] at h1
    linarith [(selectedEndModel M 0).start_nonneg]
  have h2' : -q.1 ≤ L := by rw [hdep] at h2; exact h2.le
  obtain ⟨hc1, hc2, -, hcw⟩ := outputCapSobolevData_eq_polygon_reflect (Rh) (L := L) (δ := δ⋆)
    hsep h2' hqC
  rw [strip_chartCoordinate_of_openDisc (Rh) 0 hw, ← harmonicPolygonSobolevData_eq] at hc1 hc2 hcw
  rw [mixed_jetSign_discBackwardJet (mixed_surface_mem_nhds d₀.val hw)
    (mixed_surface_mem_nhds (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) hw) hc1 hc2 hcw]
  have hA : DifferentiableAt ℝ (stripCosFrameRev (V := Fibre) (c.ρ 0)) q := by
    rw [stripCosFrameRev_eq_windowFrame]
    exact differentiable_windowFrame_id true (contDiff_excisionCos _) q
  have hΓ : DifferentiableAt ℝ ((Rh).chartCoordinate 0) w :=
    ((Rh).chartCoordinate_contDiffAt 0 hws).differentiableAt (by simp)
  have hΨ : DifferentiableAt ℝ (excisionCapFieldInv M c 0) w :=
    ((contDiffAt_capCutoffOf 0 hw).differentiableAt (by simp)).smul_const _
  rw [mixed_stripFibreJetField_discBackwardJet (mixed_surface_mem_nhds d₀.val hw) hΓ hA hΨ hf1 hf2]
  refine congrArg (fun T ↦ T p) (mixed_discBackwardJet_congr ?_)
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, stripCosFrameRev, smul_apply, ContinuousLinearMap.id_apply,
    smul_apply, mixed_capCutoff M c 0 hy, smul_smul, ← hdep, mixedNeckField, smul_apply,
    excisionCosSin]

/-! ### `cross₄` on sources, pointwise -/

theorem mixed_signed_false (q : Point) : signedStripTailLength false q = q.1 := by
  simp [signedStripTailLength]

theorem mixed_signed_true (q : Point) : signedStripTailLength true q = -q.1 := by
  simp [signedStripTailLength]

/-- **`cross₄` at a strip point, input end `j.succ`**: the polygon read of `R.b₃₁ u` equals the cap read of
`R.b₃₂ u`, given the disc jet `p` of `u` at `Rh.strip j.succ q`. -/
theorem mixedCross₄_input_point (j : Fin n) {q : Point} (hqO : q ∈ openStrip) (p : EJet)
    (hzP : q ∈ endInterior j.succ → (Rh).strip j.succ q ∈ Floer.openDisc)
    (hzC : q.1 < L + 1 → (Rh).strip j.succ q ∈ Floer.openDisc) (F : Point → Jet)
    (hF : q ∈ endInterior j.succ → F q = stripFibreJetField (windowFrame (decide (j.succ = 0))
      (excisionSin (c.ρ j.succ)) (selectedEndModel M j.succ).C) q
        (discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) ((Rh).strip j.succ q) p))
    (Q : Jet) (hQ : q.1 < L + 1 → Q = discBackwardJet (inputCapSobolevData (Rh) j.succ L (δ⋆))
      (inputCapDomain d₀.val) (excisionCapFieldInv M c j.succ) ((Rh).strip j.succ q) p) :
    (endInterior j.succ).indicator F q = capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) q •
      stripFibreJetField (stripCosFrame (c.ρ j.succ)) q Q := by
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have hwq : (Rh).chartCoordinate j.succ ((Rh).strip j.succ q) = q := chartCoordinate_strip' (Rh) j.succ hqC
  have hdep : (Rh).endDepth j.succ ((Rh).strip j.succ q) = q.1 := by
    rw [endDepth_eq_signed, hwq]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  rcases lt_or_ge q.1 (c.ρ j.succ) with hs | hs
  · rw [hQ (by linarith [c.cap j.succ]), mixed_capJet_shallow M c j.succ
      (hzC (by linarith [c.cap j.succ])) (by rw [hdep]; exact hs) p, map_zero, smul_zero]
    by_cases hI : q ∈ endInterior j.succ
    · rw [indicator_of_mem hI, hF hI, hd]
      refine stripFibreJetField_windowFrame_eq_zero false _ (fun h ↦ (not_le.2 hs) ?_) _
      have := tsupport_excisionSin_subset h
      rwa [mixed_signed_false] at this
    · rw [indicator_of_notMem hI]
  · rcases lt_or_ge (c.ρ j.succ + 1) q.1 with hs' | hs'
    · rw [stripFibreJetField_stripCosFrame_eq_zero hs', smul_zero]
      by_cases hI : q ∈ endInterior j.succ
      · rw [indicator_of_mem hI, hF hI, mixed_polyJet_deep M c j.succ (hzP hI) (by rw [hdep]; exact hs') p,
          map_zero]
      · rw [indicator_of_notMem hI]
    · have hw := hzC (by linarith [c.cap j.succ])
      have h1 : selectedDeepDepth M j.succ + 1 < (Rh).endDepth j.succ ((Rh).strip j.succ q) := by
        rw [hdep]; linarith [c.deep j.succ]
      have h2 : (Rh).endDepth j.succ ((Rh).strip j.succ q) < L := by
        rw [hdep]; linarith [c.cap j.succ]
      have hI : q ∈ endInterior j.succ := by
        have := (capNeckRegion_spec (Rh) j.succ (selectedDeepDepth_add_one_nonneg M j.succ)
          (show (Rh).strip j.succ q ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L from
            ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
        rwa [hwq] at this
      rw [indicator_of_mem hI, hF hI, hQ (by linarith [c.cap j.succ]),
        capStripRatio_eq_one (Rh) j.succ hqC (by linarith [c.one_le_ρ j.succ]) (by linarith [c.cap j.succ]),
        one_smul]
      have e1 := mixed_polyJet M c j.succ hw h1 h2 p
      have e2 := mixed_inputCapJet M c j hw h1 h2 p
      rw [hwq] at e1 e2
      rw [e1, e2]

/-- **`cross₄` at a strip point, output end `0`** (`jetSign` on the cap jet). -/
theorem mixedCross₄_output_point {q : Point} (hqO : q ∈ openStrip) (p : EJet)
    (hzP : q ∈ endInterior (0 : Fin (n + 1)) → (Rh).strip 0 q ∈ Floer.openDisc)
    (hzC : -(L + 1) < q.1 → (Rh).strip 0 q ∈ Floer.openDisc) (F : Point → Jet)
    (hF : q ∈ endInterior (0 : Fin (n + 1)) → F q = stripFibreJetField (windowFrame
      (decide ((0 : Fin (n + 1)) = 0)) (excisionSin (c.ρ 0)) (selectedEndModel M 0).C) q
        (discBackwardJet (Sₕ) d₀.val (excisionPolyFieldInv M c) ((Rh).strip 0 q) p))
    (Q : Jet) (hQ : -(L + 1) < q.1 → Q = discBackwardJet (outputCapSobolevData (Rh) L (δ⋆))
      (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (excisionCapFieldInv M c 0)
        ((Rh).strip 0 q) p) :
    (endInterior (0 : Fin (n + 1))).indicator F q = outputCapStripRatio (Rh) (L := L) (δ := δ⋆) q •
      stripFibreJetField (stripCosFrameRev (c.ρ 0)) q (jetSign Q) := by
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have hwq : (Rh).chartCoordinate 0 ((Rh).strip 0 q) = q := chartCoordinate_strip' (Rh) 0 hqC
  have hdep : (Rh).endDepth 0 ((Rh).strip 0 q) = -q.1 := by
    rw [endDepth_eq_signed, hwq]
    simp [signedStripTailLength]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  rcases lt_or_ge (-q.1) (c.ρ 0) with hs | hs
  · rw [hQ (by linarith [c.cap 0]), mixed_capJet_shallow M c 0
      (hzC (by linarith [c.cap 0])) (by rw [hdep]; exact hs) p, map_zero, map_zero, smul_zero]
    by_cases hI : q ∈ endInterior (0 : Fin (n + 1))
    · rw [indicator_of_mem hI, hF hI, hd]
      refine stripFibreJetField_windowFrame_eq_zero true _ (fun h ↦ (not_le.2 hs) ?_) _
      have := tsupport_excisionSin_subset h
      rwa [mixed_signed_true] at this
    · rw [indicator_of_notMem hI]
  · rcases lt_or_ge (c.ρ 0 + 1) (-q.1) with hs' | hs'
    · rw [stripFibreJetField_stripCosFrameRev_eq_zero hs', smul_zero]
      by_cases hI : q ∈ endInterior (0 : Fin (n + 1))
      · rw [indicator_of_mem hI, hF hI, mixed_polyJet_deep M c 0 (hzP hI) (by rw [hdep]; exact hs') p,
          map_zero]
      · rw [indicator_of_notMem hI]
    · have hw := hzC (by linarith [c.cap 0])
      have h1 : selectedDeepDepth M 0 + 1 < (Rh).endDepth 0 ((Rh).strip 0 q) := by
        rw [hdep]; linarith [c.deep 0]
      have h2 : (Rh).endDepth 0 ((Rh).strip 0 q) < L := by
        rw [hdep]; linarith [c.cap 0]
      have hI : q ∈ endInterior (0 : Fin (n + 1)) := by
        have := (capNeckRegion_spec (Rh) 0 (selectedDeepDepth_add_one_nonneg M 0)
          (show (Rh).strip 0 q ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L from
            ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
        rwa [hwq] at this
      rw [indicator_of_mem hI, hF hI, hQ (by linarith [c.cap 0]),
        outputCapStripRatio_eq_one (Rh) hqC (by linarith [c.one_le_ρ 0]) (by linarith [c.cap 0]),
        one_smul]
      have e1 := mixed_polyJet M c 0 hw h1 h2 p
      have e2 := mixed_outputCapJet M c hw h1 h2 p
      rw [hwq] at e1 e2
      rw [e1, e2]

/-! ### `cross₄` on sources -/

/-- `cross₄` on the strip of the input end `j.succ`. -/
theorem mixedCross₄_succ (u : discSourceSpace M γ c) (j : Fin n) :
    stripA₁₄ M c (discB₃₁ M γ c u) j.succ = stripA₂₄ M γ c (discB₃₂ M γ c u) j.succ := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have e : stripA₂₄ M γ c (discB₃₂ M γ c u) j.succ = capReadIn M γ c j (discB₃₂In M γ c j u) := rfl
  rw [e]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [stripA₁₄_ae M c (discB₃₁ M γ c u) j.succ, capReadIn_ae M γ c j (discB₃₂In M γ c j u),
    ae_endInterior_of_ae (Kd) hS hC j.succ (discB₃₁_ae M γ c u),
    ae_endInterior_of_ae (Kd) hS hC j.succ (ae_mem_polygonOpenDisc (Sₕ)),
    ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (discB₃₂In_ae M γ c j u),
    ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀)
      (ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h3 h4 h5 h6 hqO
  rw [h1, h2]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have he : q ∈ endInterior j.succ → ((Kd).endChart j.succ).toFun q = (Rh).strip j.succ q := fun hI ↦
    ((selectedEndModel M j.succ).end_eq (interior_subset hI)).trans ((Rh).chart_apply j.succ hqC)
  refine mixedCross₄_input_point M c j hqO
    (valueL (u : W₄) ((Rh).strip j.succ q), derivativeL (u : W₄) ((Rh).strip j.succ q))
    (fun hI ↦ he hI ▸ h4 hI) h6 _ (fun hI ↦ ?_) _ h5
  rw [h3 hI, he hI]

/-- `cross₄` on the strip of the output end `0`. -/
theorem mixedCross₄_zero (u : discSourceSpace M γ c) :
    stripA₁₄ M c (discB₃₁ M γ c u) 0 = stripA₂₄ M γ c (discB₃₂ M γ c u) 0 := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have e : stripA₂₄ M γ c (discB₃₂ M γ c u) 0 = capReadOut M γ c (discB₃₂Out M γ c u) := rfl
  rw [e]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [stripA₁₄_ae M c (discB₃₁ M γ c u) 0, capReadOut_ae M γ c (discB₃₂Out M γ c u),
    ae_endInterior_of_ae (Kd) hS hC 0 (discB₃₁_ae M γ c u),
    ae_endInterior_of_ae (Kd) hS hC 0 (ae_mem_polygonOpenDisc (Sₕ)),
    ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (discB₃₂Out_ae M γ c u),
    ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn)
      (ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h3 h4 h5 h6 hqO
  rw [h1, h2]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have he : q ∈ endInterior (0 : Fin (n + 1)) → ((Kd).endChart 0).toFun q = (Rh).strip 0 q := fun hI ↦
    ((selectedEndModel M 0).end_eq (interior_subset hI)).trans ((Rh).chart_apply 0 hqC)
  refine mixedCross₄_output_point M c hqO
    (valueL (u : W₄) ((Rh).strip 0 q), derivativeL (u : W₄) ((Rh).strip 0 q))
    (fun hI ↦ he hI ▸ h4 hI) h6 _ (fun hI ↦ ?_) _ h5
  rw [h3 hI, he hI]

/-- **The mixed cross `cross₄` on sources**: the two routes glued disc → strips agree,
`R.a₁₄ ∘ R.b₃₁ = R.a₂₄ ∘ R.b₃₂`. -/
theorem mixedCross₄ :
    (stripA₁₄ M c).comp (discB₃₁ M γ c) = (stripA₂₄ M γ c).comp (discB₃₂ M γ c) := by
  refine ContinuousLinearMap.ext fun u ↦ funext fun k ↦ ?_
  cases k using Fin.cases with
  | zero => exact mixedCross₄_zero M γ c u
  | succ j => exact mixedCross₄_succ M γ c u j

/-! ### `cross₄` on targets -/

/-- **The LITERAL target frame on the neck**: `T_k (excisionTarget⁻¹ v) = ε_k excisionCapTarget_k⁻¹ v`. -/
theorem mixed_T_targetInv (hL : 0 ≤ L) {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (h1 : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w) (h2 : (Rh).endDepth k w ≤ L) (v : Fin rk → ℂ) :
    (selectedEndModel M k).T ((Rh).chartCoordinate k w) (excisionTargetInv M w v) =
      (if k = 0 then (-1 : ℝ) else 1) • excisionCapTargetInv M L k w v := by
  have h := excisionCapTargetInv_excisionTarget M hL hw h1 h2
    (excisionTargetInv M w v)
  rw [(excisionTarget_inv M hw).2 v] at h
  rw [h, smul_smul]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, neg_one_mul, neg_neg, one_smul]
  · rw [ite_eq_right hk, one_mul, one_smul]

/-- **`cross₄` on targets at a strip point, input end `j.succ`**. -/
theorem mixedCross₄Y_input_point (j : Fin n) {q : Point} (hqO : q ∈ openStrip) (v : Fin rk → ℂ)
    (hzC : q.1 < L + 1 → (Rh).strip j.succ q ∈ Floer.openDisc) (F : Point → Fibre)
    (hF : q ∈ endInterior j.succ → F q = windowFrame (decide (j.succ = 0)) (excisionSin (c.ρ j.succ))
      (selectedEndModel M j.succ).T q (excisionPolyCutoff M c ((Rh).strip j.succ q) •
        excisionTargetInv M ((Rh).strip j.succ q) v))
    (Q : Fibre) (hQ : q.1 < L + 1 → Q = excisionCapCutoff M c j.succ ((Rh).strip j.succ q) •
      excisionCapTargetInv M L j.succ ((Rh).strip j.succ q) v) :
    (endInterior j.succ).indicator F q =
      capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) q • (excisionCos (c.ρ j.succ) q.1 • Q) := by
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have hwq : (Rh).chartCoordinate j.succ ((Rh).strip j.succ q) = q := chartCoordinate_strip' (Rh) j.succ hqC
  have hdep : (Rh).endDepth j.succ ((Rh).strip j.succ q) = q.1 := by
    rw [endDepth_eq_signed, hwq]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  have hcs : ∀ Y : Fibre, excisionCos (c.ρ j.succ) q.1 • excisionSin (c.ρ j.succ) q.1 • Y =
      excisionCosSin (c.ρ j.succ) q.1 • Y := fun Y ↦ by rw [smul_smul]; rfl
  by_cases hlt : q.1 < L + 1
  · have hw := hzC hlt
    have hβ := mixed_polyCutoff_mul M c j.succ hw
    rw [hdep] at hβ
    rw [hQ hlt, mixed_capCutoff M c j.succ hw, hdep, hcs]
    have hF' : q ∈ endInterior j.succ → F q = excisionCosSin (c.ρ j.succ) q.1 •
        (selectedEndModel M j.succ).T q (excisionTargetInv M ((Rh).strip j.succ q) v) := fun hI ↦ by
      rw [hF hI, hd, windowFrame_apply, mixed_signed_false, map_smul, smul_smul, mul_comm, hβ]
    by_cases h0 : excisionCosSin (c.ρ j.succ) q.1 = 0
    · rw [h0, zero_smul, smul_zero]
      by_cases hI : q ∈ endInterior j.succ
      · rw [indicator_of_mem hI, hF' hI, h0, zero_smul]
      · rw [indicator_of_notMem hI]
    · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c j.succ h0
      rw [← hdep] at h1 h2
      have hI : q ∈ endInterior j.succ := by
        have := (capNeckRegion_spec (Rh) j.succ (selectedDeepDepth_add_one_nonneg M j.succ)
          (show (Rh).strip j.succ q ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L from
            ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
        rwa [hwq] at this
      have hT := mixed_T_targetInv M c.L_nonneg (openDisc_subset_surface' hw) h1.le h2.le v
      rw [hwq, ite_eq_right (Fin.succ_ne_zero j), one_smul] at hT
      rw [hdep] at h1 h2
      rw [indicator_of_mem hI, hF' hI, hT, capStripRatio_eq_one (Rh) j.succ hqC
        (by linarith [selectedDeep_start_add_four_le M j.succ (le_refl (selectedDeepDepth M j.succ + 1)),
          (selectedEndModel M j.succ).start_nonneg]) h2.le, one_smul]
  · have hge : c.ρ j.succ + 1 ≤ q.1 := by linarith [c.cap j.succ]
    rw [excisionCos_of_ge hge, zero_smul, smul_zero]
    by_cases hI : q ∈ endInterior j.succ
    · rw [indicator_of_mem hI, hF hI, show excisionPolyCutoff M c ((Rh).strip j.succ q) = 0 from
        bodyCutoffOf_eq_zero_of_deep (R := Rh) (ρ := c.ρ) (k := j.succ) (by rw [hdep]; exact hge),
        zero_smul, map_zero]
    · rw [indicator_of_notMem hI]

/-- **`cross₄` on targets at a strip point, output end `0`** (factor `−1`). -/
theorem mixedCross₄Y_output_point {q : Point} (hqO : q ∈ openStrip) (v : Fin rk → ℂ)
    (hzC : -(L + 1) < q.1 → (Rh).strip 0 q ∈ Floer.openDisc) (F : Point → Fibre)
    (hF : q ∈ endInterior (0 : Fin (n + 1)) → F q = windowFrame (decide ((0 : Fin (n + 1)) = 0))
      (excisionSin (c.ρ 0)) (selectedEndModel M 0).T q (excisionPolyCutoff M c ((Rh).strip 0 q) •
        excisionTargetInv M ((Rh).strip 0 q) v))
    (Q : Fibre) (hQ : -(L + 1) < q.1 → Q = excisionCapCutoff M c 0 ((Rh).strip 0 q) •
      excisionCapTargetInv M L 0 ((Rh).strip 0 q) v) :
    (endInterior (0 : Fin (n + 1))).indicator F q =
      -(outputCapStripRatio (Rh) (L := L) (δ := δ⋆) q • (excisionCos (c.ρ 0) (-q.1) • Q)) := by
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have hwq : (Rh).chartCoordinate 0 ((Rh).strip 0 q) = q := chartCoordinate_strip' (Rh) 0 hqC
  have hdep : (Rh).endDepth 0 ((Rh).strip 0 q) = -q.1 := by
    rw [endDepth_eq_signed, hwq]
    simp [signedStripTailLength]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  have hcs : ∀ Y : Fibre, excisionCos (c.ρ 0) (-q.1) • excisionSin (c.ρ 0) (-q.1) • Y =
      excisionCosSin (c.ρ 0) (-q.1) • Y := fun Y ↦ by rw [smul_smul]; rfl
  by_cases hlt : -(L + 1) < q.1
  · have hw := hzC hlt
    have hβ := mixed_polyCutoff_mul M c 0 hw
    rw [hdep] at hβ
    rw [hQ hlt, mixed_capCutoff M c 0 hw, hdep, hcs]
    have hF' : q ∈ endInterior (0 : Fin (n + 1)) → F q = excisionCosSin (c.ρ 0) (-q.1) •
        (selectedEndModel M 0).T q (excisionTargetInv M ((Rh).strip 0 q) v) := fun hI ↦ by
      rw [hF hI, hd, windowFrame_apply, mixed_signed_true, map_smul, smul_smul, mul_comm, hβ]
    by_cases h0 : excisionCosSin (c.ρ 0) (-q.1) = 0
    · rw [h0, zero_smul, smul_zero, neg_zero]
      by_cases hI : q ∈ endInterior (0 : Fin (n + 1))
      · rw [indicator_of_mem hI, hF' hI, h0, zero_smul]
      · rw [indicator_of_notMem hI]
    · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c 0 h0
      rw [← hdep] at h1 h2
      have hI : q ∈ endInterior (0 : Fin (n + 1)) := by
        have := (capNeckRegion_spec (Rh) 0 (selectedDeepDepth_add_one_nonneg M 0)
          (show (Rh).strip 0 q ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L from
            ⟨hw, by rw [← endDepth_eq_signed]; exact h1, by rw [← endDepth_eq_signed]; exact h2⟩)).2.1
        rwa [hwq] at this
      have hT := mixed_T_targetInv M c.L_nonneg (openDisc_subset_surface' hw) h1.le h2.le v
      rw [hwq, ite_eq_left rfl, neg_one_smul] at hT
      rw [hdep] at h1 h2
      rw [indicator_of_mem hI, hF' hI, hT, outputCapStripRatio_eq_one (Rh) hqC
        (by linarith [selectedDeep_start_add_four_le M 0 (le_refl (selectedDeepDepth M 0 + 1)),
          (selectedEndModel M 0).start_nonneg]) h2.le, one_smul, smul_neg]
  · have hge : c.ρ 0 + 1 ≤ -q.1 := by linarith [c.cap 0]
    rw [excisionCos_of_ge hge, zero_smul, smul_zero, neg_zero]
    by_cases hI : q ∈ endInterior (0 : Fin (n + 1))
    · rw [indicator_of_mem hI, hF hI, show excisionPolyCutoff M c ((Rh).strip 0 q) = 0 from
        bodyCutoffOf_eq_zero_of_deep (R := Rh) (ρ := c.ρ) (k := 0) (by rw [hdep]; exact hge),
        zero_smul, map_zero]
    · rw [indicator_of_notMem hI]

/-- `cross₄` on targets on the strip of the input end `j.succ`. -/
theorem mixedCross₄Y_succ (y : discTargetSpace M) (j : Fin n) :
    stripA₁₄Y M c (discB₃₁Y M c y) j.succ = stripA₂₄Y M c (discB₃₂Y M c y) j.succ := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have e : stripA₂₄Y M c (discB₃₂Y M c y) j.succ = capReadInY M c j (discB₃₂InY M c j y) := rfl
  rw [e]
  apply Lp.ext
  filter_upwards [stripA₁₄Y_ae M c (discB₃₁Y M c y) j.succ, capReadInY_ae M c j (discB₃₂InY M c j y),
    ae_endInterior_of_ae (Kd) hS hC j.succ (discB₃₁Y_ae M c y),
    ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (discB₃₂InY_ae M c j y),
    ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀)
      (ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h3 h5 h6 hqO
  rw [h1, h2]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have he : q ∈ endInterior j.succ → ((Kd).endChart j.succ).toFun q = (Rh).strip j.succ q := fun hI ↦
    ((selectedEndModel M j.succ).end_eq (interior_subset hI)).trans ((Rh).chart_apply j.succ hqC)
  refine mixedCross₄Y_input_point M c j hqO (y ((Rh).strip j.succ q)) h6 _ (fun hI ↦ ?_) _ h5
  rw [h3 hI, he hI]

/-- `cross₄` on targets on the strip of the output end `0`. -/
theorem mixedCross₄Y_zero (y : discTargetSpace M) :
    stripA₁₄Y M c (discB₃₁Y M c y) 0 = stripA₂₄Y M c (discB₃₂Y M c y) 0 := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have e : stripA₂₄Y M c (discB₃₂Y M c y) 0 = capReadOutY M c (discB₃₂OutY M c y) := rfl
  rw [e]
  apply Lp.ext
  filter_upwards [stripA₁₄Y_ae M c (discB₃₁Y M c y) 0, capReadOutY_ae M c (discB₃₂OutY M c y),
    ae_endInterior_of_ae (Kd) hS hC 0 (discB₃₁Y_ae M c y),
    ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (discB₃₂OutY_ae M c y),
    ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn)
      (ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 h3 h5 h6 hqO
  rw [h1, h2]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have he : q ∈ endInterior (0 : Fin (n + 1)) → ((Kd).endChart 0).toFun q = (Rh).strip 0 q := fun hI ↦
    ((selectedEndModel M 0).end_eq (interior_subset hI)).trans ((Rh).chart_apply 0 hqC)
  refine mixedCross₄Y_output_point M c hqO (y ((Rh).strip 0 q)) h6 _ (fun hI ↦ ?_) _ h5
  rw [h3 hI, he hI]

/-- **The mixed cross `cross₄` on targets**: `Q.a₁₄ ∘ Q.b₃₁ = Q.a₂₄ ∘ Q.b₃₂`. -/
theorem mixedCross₄Y :
    (stripA₁₄Y M c).comp (discB₃₁Y M c) = (stripA₂₄Y M c).comp (discB₃₂Y M c) := by
  refine ContinuousLinearMap.ext fun y ↦ funext fun k ↦ ?_
  cases k using Fin.cases with
  | zero => exact mixedCross₄Y_zero M c y
  | succ j => exact mixedCross₄Y_succ M c y j

end JainFirst.Unconditional.Polygon.Caps.Excision
