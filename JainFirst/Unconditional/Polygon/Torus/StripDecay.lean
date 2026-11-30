module

public import JainFirst.Unconditional.Polygon.Torus.DecayingFrames
public import JainFirst.NativeInterface.Ends
import all JainFirst.Floer.V4.PairExistence.GraphAxisSmooth

/-!
# Exponential decay of `∂ₛu` in the ambient space (gate2-torus2, package G6)

`exists_stripAmbient_s_decay`: if a strip of a height pair has exponential chord asymptotics at a
rate `κ` (in the manifold charts `extChartAt`, the form of `ChordDecayAcceptance`) and its two end
chords are height-flow lines, then `‖∂ₛua(z)‖ ≤ C e^{-κ|s|}` on the open strip, `ua` the ambient
reading of the strip.

The argument uses a single chart at each end: the stereographic product chart centred at the
antipode of a point that each dart component of the chord never meets (an axis point of the height
rotation, `exists_avoid_sphereAxisAmbient`). In that chart the first-order asymptotics bound
`∂ₛ` of the chart expression, and the inverse chart followed by the inclusion is smooth on the
whole (open) chart target, hence has bounded derivative on a compact neighbourhood of the chart
image of the chord. The middle part of the strip is compact.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti WithLp NormedSpace Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### The height rotation fixes its axis -/

theorem exp_smul_cross_mulVec_self (a : R³) (t : ℝ) :
    exp (t • crossProductMatrix ℝ a) *ᵥ a = a := by
  let A : M₃ := crossProductMatrix ℝ a
  let f : ℝ → R³ := fun t ↦ exp (t • A) *ᵥ a
  let L : M₃ →L[ℝ] R³ :=
    (show M₃ →ₗ[ℝ] R³ from
      { toFun := fun B ↦ B *ᵥ a
        map_add' := fun B C ↦ Matrix.add_mulVec B C a
        map_smul' := fun r B ↦ Matrix.smul_mulVec r B a }).toContinuousLinearMap
  have hd (s : ℝ) : HasDerivAt f (L (exp (s • A) * A)) s :=
    L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)
  have hz (s : ℝ) : L (exp (s • A) * A) = 0 := by
    change (exp (s • A) * A) *ᵥ a = 0
    rw [← mulVec_mulVec]
    change exp (s • A) *ᵥ (crossProductMatrix ℝ a *ᵥ a) = 0
    rw [crossProductMatrix_mulVec, cross_self, mulVec_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv.trans (hz s)) t 0
  change f t = a
  rw [hconst]
  change exp ((0 : ℝ) • A) *ᵥ a = a
  rw [zero_smul, NormedSpace.exp_zero, one_mulVec]

theorem sphereAxisAmbient_injective (a : R³) (t : ℝ) : Injective (sphereAxisAmbient a t) := by
  intro x y h
  rw [show a = ofLp (toLp 2 a) from (ofLp_toLp 2 a).symm, ← rotationIsometry_sphereHeightRotation,
    ← rotationIsometry_sphereHeightRotation] at h
  exact (rotationIsometry _).injective h

private theorem eq_zero_of_eq_neg' {v : Vec3} (h : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel v
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

/-- A point of the sphere that the height orbit of `x` never meets. -/
theorem exists_avoid_sphereAxisAmbient (a : R³) (x : UnitSphere) :
    ∃ p : UnitSphere, ∀ t : ℝ, sphereAxisAmbient a t (x : Vec3) ≠ (p : Vec3) := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨⟨-(x : Vec3), by simp⟩, fun t h ↦ ?_⟩
    rw [sphereAxisAmbient, map_zero, smul_zero, NormedSpace.exp_zero, one_mulVec, toLp_ofLp] at h
    exact ne_zero_of_mem_unit_sphere x (eq_zero_of_eq_neg' h)
  · have hna : ‖toLp 2 a‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun h ↦ ha (by simpa using congrArg ofLp h)
    let n : Vec3 := ‖toLp 2 a‖⁻¹ • toLp 2 a
    have hn : n ∈ sphere (0 : Vec3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna]
    have hfix (t : ℝ) (c : ℝ) : sphereAxisAmbient a t (c • toLp 2 a) = c • toLp 2 a := by
      rw [sphereAxisAmbient, ofLp_smul, ofLp_toLp, mulVec_smul, exp_smul_cross_mulVec_self,
        toLp_smul]
    by_cases hx : (x : Vec3) = n
    · refine ⟨⟨-n, by simpa using hn⟩, fun t h ↦ ?_⟩
      change sphereAxisAmbient a t (x : Vec3) = -n at h
      rw [hx, hfix] at h
      exact ne_zero_of_mem_unit_sphere ⟨n, hn⟩ (eq_zero_of_eq_neg' h)
    · refine ⟨⟨n, hn⟩, fun t h ↦ hx ?_⟩
      change sphereAxisAmbient a t (x : Vec3) = ‖toLp 2 a‖⁻¹ • toLp 2 a at h
      rw [← hfix t (‖toLp 2 a‖⁻¹)] at h
      exact sphereAxisAmbient_injective a t h

/-! ### Product chart sources -/

variable {D : Type} [Fintype D]

theorem mem_extChartAt_source_sphereProduct (x₀ y : D → UnitSphere) :
    y ∈ (extChartAt (sphereProductModel D) x₀).source ↔ ∀ d, (y d : Vec3) ≠ -(x₀ d : Vec3) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  rw [extChartAt_source]
  simp [piChartedSpace_chartAt, OpenPartialHomeomorph.pi]
  refine forall_congr' fun d ↦ ?_
  change y d ∈ (stereographic' 2 (-x₀ d)).source ↔ _
  rw [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff, ← Subtype.coe_inj,
    coe_neg_sphere]

/-! ### Decay at one end -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private theorem uniqueDiffOn_closedStrip₆ : UniqueDiffOn ℝ (closedStrip : Set Point) := by
  have heq : (closedStrip : Set Point) = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

private theorem closedStrip_mem_nhds₆ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- Eventually small exponentials. -/
private theorem exists_exp_le {C r κ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hκ : 0 < κ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : ℝ, R ≤ |s| → C * Real.exp (-κ * |s|) ≤ r := by
  refine ⟨Real.log (C / r + 1) / κ, div_nonneg (Real.log_nonneg (by
    have : 0 ≤ C / r := div_nonneg hC hr.le
    linarith)) hκ.le, fun s hs ↦ ?_⟩
  have hpos : 0 < C / r + 1 := by have : 0 ≤ C / r := div_nonneg hC hr.le; linarith
  have h1 : Real.exp (-κ * |s|) ≤ (C / r + 1)⁻¹ := by
    rw [← Real.exp_log hpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := (div_le_iff₀ hκ).mp hs
    linarith
  calc C * Real.exp (-κ * |s|) ≤ C * (C / r + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ r := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have : C / r * r = C := div_mul_cancel₀ C hr.ne'
      nlinarith

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

/-- **Decay of the ambient `s`-derivative at one end.** -/
theorem exists_stripAmbient_s_decay_end {rate : ℝ} (hrate : 0 < rate)
    (hA : NativeInterface.ExponentialChordAsymptotics (roundGraphHeightPairData G φ X Y) u rate)
    (out : Bool)
    (hflow : ∀ t ∈ Icc (0 : ℝ) 1, (if out then output else input).val (chordParameter t) =
      chordFlow (roundGraphHeightPairData G φ X Y) 0 t
        ((if out then output else input).val chordStart)) :
    ∃ K R : ℝ, 0 ≤ R ∧ ∀ z ∈ openStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖ ≤ K * Real.exp (-rate * |z.1|) := by
  classical
  let g := if out then output else input
  let x := g.val chordStart
  choose p hp using fun d : Dart E ↦
    exists_avoid_sphereAxisAmbient (ofLp (roundGraphHeightAxes G φ X Y d)) (x d)
  let x₀ : Dart E → UnitSphere := fun d ↦ ⟨-(p d : Vec3), by simp⟩
  let I := sphereProductModel (Dart E)
  let ψc := extChartAt I x₀
  have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, g.val (chordParameter t) ∈ ψc.source := by
    intro t ht
    rw [mem_extChartAt_source_sphereProduct]
    intro d
    have hg : g.val (chordParameter t) = chordFlow (roundGraphHeightPairData G φ X Y) 0 t x :=
      hflow t ht
    rw [hg, roundGraphHeight_chordFlow_eq_axisRotation, ← sphereAxisAmbient_eq_graphAxisRotation]
    simpa [x₀] using hp d t
  obtain ⟨C₀, R₀, hC₀, hR₀, h0⟩ := hA out x₀ (Icc 0 1) isCompact_Icc subset_rfl hsrc 0
  obtain ⟨C₁, R₁, hC₁, hR₁, h1⟩ := hA out x₀ (Icc 0 1) isCompact_Icc subset_rfl hsrc 1
  let γ : ℝ → Dart E → EuclideanSpace ℝ (Fin 2) := fun t ↦ ψc (g.val (chordParameter t))
  have hγc : ContinuousOn γ (Icc 0 1) := by
    have hc : Continuous (fun t : ℝ ↦ g.val (chordParameter t)) :=
      g.val.continuous.comp continuous_projIcc
    exact (continuousOn_extChartAt x₀).comp hc.continuousOn (fun t ht ↦ hsrc t ht)
  let Kc := γ '' Icc 0 1
  have hKc : IsCompact Kc := isCompact_Icc.image_of_continuousOn hγc
  have hopen : IsOpen ψc.target := isOpen_extChartAt_target x₀
  have hsub : Kc ⊆ ψc.target := by
    rintro _ ⟨t, ht, rfl⟩
    exact (extChartAt I x₀).map_source (hsrc t ht)
  obtain ⟨r, hr, hthick⟩ := hKc.exists_cthickening_subset_open hopen hsub
  have hBc : IsCompact (cthickening r Kc) := hKc.cthickening
  let ψ : (Dart E → EuclideanSpace ℝ (Fin 2)) → (Dart E → Vec3) :=
    sphereProductInclusion (Dart E) ∘ ψc.symm
  have hψ : ContDiffOn ℝ ∞ ψ ψc.target :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hψd : ContinuousOn (fderiv ℝ ψ) ψc.target := hψ.continuousOn_fderiv_of_isOpen hopen (by simp)
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuousOn (hψd.mono hthick)
  obtain ⟨R₂, hR₂, hsmall⟩ := exists_exp_le hC₀ hr hrate
  refine ⟨max M 0 * C₁, max R₀ (max R₁ R₂), le_max_of_le_left hR₀, fun z hz hside ↦ ?_⟩
  have hside₀ : if out then z.1 ≤ -R₀ else R₀ ≤ z.1 := by
    cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;>
      [exact le_trans (le_max_left _ _) hside; linarith [le_max_left R₀ (max R₁ R₂)]]
  have hside₁ : if out then z.1 ≤ -R₁ else R₁ ≤ z.1 := by
    cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;>
      [exact le_trans ((le_max_left _ _).trans (le_max_right _ _)) hside;
        linarith [(le_max_left R₁ R₂).trans (le_max_right R₀ (max R₁ R₂))]]
  have habs : R₂ ≤ |z.1| := by
    have h2 : R₂ ≤ max R₀ (max R₁ R₂) := (le_max_right _ _).trans (le_max_right _ _)
    cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside
    · exact h2.trans (hside.trans (le_abs_self _))
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have hzt : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  obtain ⟨hzsrc, hv0⟩ := h0 z.1 z.2 hzt hside₀
  obtain ⟨-, hv1⟩ := h1 z.1 z.2 hzt hside₁
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hN := closedStrip_mem_nhds₆ hz
  rw [Prod.mk.eta, norm_iteratedFDerivWithin_zero (𝕜 := ℝ)] at hv0
  rw [Prod.mk.eta, norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip₆ _ hzC),
    fderivWithin_of_mem_nhds hN] at hv1
  rw [Prod.mk.eta] at hzsrc
  -- the chart point lies in the compact thickening
  have hy : ψc (stripMap u.map z) ∈ cthickening r Kc := by
    refine mem_cthickening_of_dist_le _ (γ z.2) r Kc (mem_image_of_mem γ hzt) ?_
    rw [dist_eq_norm]
    exact hv0.trans (hsmall _ habs)
  -- differentiability of the chart expression of the strip
  have hum : ContMDiffAt 𝓘(ℝ, Point) I ∞ (stripMap u.map) z :=
    (u.smooth z hzC).contMDiffAt hN
  have hφ : ContMDiffAt I 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) ∞ ψc (stripMap u.map z) :=
    contMDiffAt_extChartAt' (I := I) (x := x₀) (by rw [← extChartAt_source (I := I)]; exact hzsrc)
  have hu1 : DifferentiableAt ℝ (ψc ∘ stripMap u.map) z :=
    ((hφ.comp z hum).mdifferentiableAt (by simp)).differentiableAt
  -- the chord part has no `s`-derivative
  let h : ℝ → Dart E → EuclideanSpace ℝ (Fin 2) := fun t ↦ ψc (g.val (chordParameter t))
  have hgt : ContMDiffAt 𝓘(ℝ) I ∞ (g.val ∘ chordParameter) z.2 :=
    (g.property.2.2.1 z.2 hzt).contMDiffAt (Icc_mem_nhds hz.1 hz.2)
  have hφg : ContMDiffAt I 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) ∞ ψc
      (g.val (chordParameter z.2)) :=
    contMDiffAt_extChartAt' (I := I) (x := x₀)
      (by rw [← extChartAt_source (I := I)]; exact hsrc z.2 hzt)
  have hhd : DifferentiableAt ℝ h z.2 :=
    ((hφg.comp z.2 hgt).mdifferentiableAt (by simp)).differentiableAt
  have hc2 : HasFDerivAt (fun w : Point ↦ h w.2) ((fderiv ℝ h z.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := hhd.hasFDerivAt.comp z hasFDerivAt_snd
  have hfd : fderiv ℝ (fun w : Point ↦ ψc (stripMap u.map w) - h w.2) z (1, 0) =
      fderiv ℝ (ψc ∘ stripMap u.map) z (1, 0) := by
    have hsub : HasFDerivAt (fun w : Point ↦ ψc (stripMap u.map w) - h w.2)
        (fderiv ℝ (ψc ∘ stripMap u.map) z - (fderiv ℝ h z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := hu1.hasFDerivAt.sub hc2
    rw [hsub.fderiv]
    simp
  -- the inverse chart followed by the inclusion
  have hyT : ψc (stripMap u.map z) ∈ ψc.target := (extChartAt I x₀).map_source hzsrc
  have hψz : DifferentiableAt ℝ ψ (ψc (stripMap u.map z)) :=
    ((hψ _ hyT).contDiffAt (hopen.mem_nhds hyT)).differentiableAt (by simp)
  have heq : stripAmbient u.map =ᶠ[𝓝 z] ψ ∘ (ψc ∘ stripMap u.map) := by
    have hsrcO : IsOpen ψc.source := isOpen_extChartAt_source x₀
    filter_upwards [hum.continuousAt.preimage_mem_nhds (hsrcO.mem_nhds hzsrc)] with w hw
    change sphereProductInclusion (Dart E) (stripMap u.map w) =
      sphereProductInclusion (Dart E) (ψc.symm (ψc (stripMap u.map w)))
    rw [(extChartAt I x₀).left_inv hw]
  rw [heq.fderiv_eq, fderiv_comp z hψz hu1, ContinuousLinearMap.comp_apply, ← hfd]
  have hM' : ‖fderiv ℝ ψ (ψc (stripMap u.map z))‖ ≤ max M 0 :=
    (hM _ hy).trans (le_max_left _ _)
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  calc ‖fderiv ℝ ψ (ψc (stripMap u.map z))
        (fderiv ℝ (fun w : Point ↦ ψc (stripMap u.map w) - h w.2) z (1, 0))‖
      ≤ max M 0 * ‖fderiv ℝ (fun w : Point ↦ ψc (stripMap u.map w) - h w.2) z (1, 0)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
    _ ≤ max M 0 * (C₁ * Real.exp (-rate * |z.1|)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        calc _ ≤ ‖fderiv ℝ (fun w : Point ↦ ψc (stripMap u.map w) - h w.2) z‖ *
              ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fun w : Point ↦ ψc (stripMap u.map w) - h w.2) z‖ * 1 :=
              mul_le_mul_of_nonneg_left h10 (norm_nonneg _)
          _ ≤ C₁ * Real.exp (-rate * |z.1|) := by rw [mul_one]; exact hv1
    _ = max M 0 * C₁ * Real.exp (-rate * |z.1|) := by ring

/-- **G6: exponential decay of the ambient `s`-derivative** on the whole open strip. -/
theorem exists_stripAmbient_s_decay {rate : ℝ} (hrate : 0 < rate)
    (hA : NativeInterface.ExponentialChordAsymptotics (roundGraphHeightPairData G φ X Y) u rate)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, input.val (chordParameter t) =
      chordFlow (roundGraphHeightPairData G φ X Y) 0 t (input.val chordStart))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, output.val (chordParameter t) =
      chordFlow (roundGraphHeightPairData G φ X Y) 0 t (output.val chordStart)) :
    ∃ C : ℝ, ∀ z ∈ openStrip,
      ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖ ≤ C * Real.exp (-rate * |z.1|) := by
  obtain ⟨K₀, R₀, hR₀, h₀⟩ := exists_stripAmbient_s_decay_end G φ u hrate hA false
    (by simpa using hin)
  obtain ⟨K₁, R₁, hR₁, h₁⟩ := exists_stripAmbient_s_decay_end G φ u hrate hA true
    (by simpa using hout)
  let R := max R₀ R₁
  let Q : Set Point := Icc (-R) R ×ˢ Icc 0 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQC : Q ⊆ closedStrip := fun w hw ↦ hw.2
  have hcont : ContinuousOn (fun w ↦ fderivWithin ℝ (stripAmbient u.map) closedStrip w (1, 0))
      closedStrip :=
    ((contDiffOn_stripAmbient G φ u).continuousOn_fderivWithin uniqueDiffOn_closedStrip₆
      (by simp)).clm_apply continuousOn_const
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hcont.mono hQC)
  refine ⟨max K₀ (max K₁ (B * Real.exp (rate * R))), fun z hz ↦ ?_⟩
  have hepos : 0 < Real.exp (-rate * |z.1|) := Real.exp_pos _
  by_cases hr : R ≤ z.1
  · have h := h₀ z hz (by simpa using (le_max_left R₀ R₁).trans hr)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hepos.le)
  by_cases hl : z.1 ≤ -R
  · have h := h₁ z hz (by simpa using hl.trans (neg_le_neg (le_max_right R₀ R₁)))
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      hepos.le)
  push Not at hr hl
  have hzQ : z ∈ Q := ⟨⟨hl.le, hr.le⟩, Ioo_subset_Icc_self hz⟩
  have hb := hB z hzQ
  rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds₆ hz)] at hb
  have habs : |z.1| ≤ R := abs_le.mpr ⟨hl.le, hr.le⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
  have hgrow : 1 ≤ Real.exp (rate * R) * Real.exp (-rate * |z.1|) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  calc ‖fderiv ℝ (stripAmbient u.map) z (1, 0)‖ ≤ B := hb
    _ ≤ B * (Real.exp (rate * R) * Real.exp (-rate * |z.1|)) := le_mul_of_one_le_right hB0 hgrow
    _ = B * Real.exp (rate * R) * Real.exp (-rate * |z.1|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hepos.le

end JainFirst.Unconditional.Polygon.Torus
