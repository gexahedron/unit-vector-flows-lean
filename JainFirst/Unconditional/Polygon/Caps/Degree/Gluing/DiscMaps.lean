module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscSetup

/-!
# The disc maps of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the pieces of the
broken problem are moved to the glued closed disc (McDuff–Salamon Theorem C.1.10) by a cutoff and the constant
complex frame `A`, in the original norms on both sides, through the generic transplants `exists_discForward`,
`exists_discBackward`, `exists_discTarget`, `exists_polygonTarget` of `Caps/Excision/DiscTransplant.lean`.

* the strip body: `gzA₁₃ = (disc forward of the input cap carrier with Φ = χ A) ∘ bodyWrite`,
  `gzB₃₁ = bodyRead ∘ (disc backward with Ψ = χ A⁻¹)`; targets `gzA₁₃Y`, `gzB₃₁Y` through the cap target transport
  of the carrier datum;
* the caps: `gzA₂₃ (η_in, η_out) = σ_in A η_in + σ_out A η_out`, `gzB₃₂ u = (σ_in A⁻¹ u, σ_out A⁻¹ u)`, targets
  `gzA₂₃Y`, `gzB₃₂Y`;
* the a.e. formulas of values, derivatives and jets.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R

/-! ### The disc cutoffs -/

section Cutoffs

/-- The depth family `ρ ≡ 1` of the necks. -/
abbrev gzRho (n : ℕ) : Fin (n + 1) → ℝ := fun _ ↦ 1

/-- The depth family `ρ ≡ 3` of the wide body cutoff. -/
abbrev gzRhoWide (n : ℕ) : Fin (n + 1) → ℝ := fun _ ↦ 3

/-- **The input cap cutoff on the disc**: `sin θ(s)`, `1` at `ζ₁`. -/
abbrev gzSigmaIn : ℂ → ℝ := capCutoffOf R (gzRho n) (firstInput hn)

/-- **The output cap cutoff on the disc**: `sin θ(dep₀)`, `1` at `ζ₀`. -/
abbrev gzSigmaOut : ℂ → ℝ := capCutoffOf R (gzRho n) 0

open scoped Classical in
/-- **The wide body cutoff** `1 − sin² θ₃(dep₀)` on the input cap surface (`1` on `dep₀ ≤ 3`, `0` near `ζ₀`),
`0` off it. -/
@[expose] def gzChi (w : ℂ) : ℝ :=
  if w ∈ (inputCapDomain d).surface then 1 - capCutoffOf R (gzRhoWide n) 0 w ^ 2 else 0

theorem surface_subset_closedBall' {m : ℕ} (e : Domain m) : e.surface ⊆ closedBall (0 : ℂ) 1 :=
  fun _ hw ↦ (mem_surface_iff'.1 hw).1

theorem contDiffOn_gzChi : ContDiffOn ℝ ∞ (gzChi R) (inputCapDomain d).surface := by
  have h := ((contDiffOn_capCutoffOf (R := R) (ρ := gzRhoWide n) (fun _ ↦ by norm_num) 0).mono
    (surface_subset_closedBall' (inputCapDomain d)))
  refine ((contDiffOn_const (c := (1 : ℝ))).sub (h.pow 2)).congr fun w hw ↦ ?_
  simp [gzChi, hw]

theorem gzChi_of_mem {w : ℂ} (hw : w ∈ (inputCapDomain d).surface) :
    gzChi R w = 1 - capCutoffOf R (gzRhoWide n) 0 w ^ 2 := by
  simp [gzChi, hw]

/-- The wide body cutoff has compact support in the input cap surface. -/
theorem exists_compact_gzChi :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ (inputCapDomain d).surface ∧ ∀ w ∉ K, gzChi R w = 0 := by
  obtain ⟨U, hU, h0U, hdep⟩ := exists_nhds_puncture_depth R 0 4
  let U₂ : Set ℂ := (d.puncture '' {j | j ≠ 0})ᶜ
  have hU₂ : IsOpen U₂ := ((Set.toFinite _).image _).isClosed.isOpen_compl
  have h0U₂ : d.puncture 0 ∈ U₂ := by
    rintro ⟨j, hj, hj0⟩
    exact hj (Floer.V4.polygonDomain_puncture_injective _ hj0)
  refine ⟨closedBall (0 : ℂ) 1 ∩ (U ∩ U₂)ᶜ,
    (isCompact_closedBall 0 1).inter_right (hU.inter hU₂).isClosed_compl, ?_, ?_⟩
  · rintro w ⟨hwb, hwU⟩
    rw [inputCapDomain, mem_capDomain_surface]
    exact ⟨hwb, fun e ↦ hwU (e ▸ ⟨h0U, h0U₂⟩)⟩
  · intro w hw
    by_cases hS : w ∈ (inputCapDomain d).surface
    · rw [gzChi_of_mem R hS]
      have hwb : w ∈ closedBall (0 : ℂ) 1 := surface_subset_closedBall' _ hS
      have hwU : w ∈ U ∩ U₂ := by
        by_contra h
        exact hw ⟨hwb, h⟩
      have hwS : w ∈ d.surface := by
        refine mem_surface_iff'.2 ⟨hwb, fun j e ↦ ?_⟩
        by_cases hj : j = 0
        · subst hj
          rw [inputCapDomain, mem_capDomain_surface] at hS
          exact hS.2 e
        · exact hwU.2 ⟨j, hj, e.symm⟩
      rw [capCutoffOf_eq_one hwS (by linarith [hdep w ⟨hwU.1, hwS⟩])]
      ring
    · simp [gzChi, hS]

/-- **`χ = 1` near open-disc points of output depth `< 3`.** -/
theorem gzChi_eventually_one {w : ℂ} (hw : w ∈ openDisc) (h3 : R.endDepth 0 w < 3) :
    gzChi R =ᶠ[𝓝 w] fun _ ↦ 1 := by
  have hwS : w ∈ d.surface := openDisc_subset_surface' hw
  have hc : ContinuousAt (R.endDepth 0) w := (R.endDepth_contDiffAt 0 hwS).continuousAt
  filter_upwards [hc.eventually (Iio_mem_nhds h3), isOpen_ball.mem_nhds hw] with y hy hyO
  have hyS : y ∈ d.surface := openDisc_subset_surface' hyO
  rw [gzChi_of_mem R (DiscBoundaryExpansion.openDisc_subset_surface _ hyO),
    capCutoffOf_eq_zero_of_le hyS hy.le]
  ring

theorem capRegion_subset_inputCap :
    capRegionOf R (gzRho n) (firstInput hn) ⊆ (inputCapDomain d).surface := by
  intro w hw
  obtain ⟨hwb, hwj⟩ := capRegionOf_subset hw
  rw [inputCapDomain, mem_capDomain_surface]
  exact ⟨hwb, hwj 0 (firstInput_ne_zero (hn := hn)).symm⟩

theorem capRegion_subset_outputCap :
    capRegionOf R (gzRho n) 0 ⊆ (outputCapDomain d hn).surface := by
  intro w hw
  obtain ⟨hwb, hwj⟩ := capRegionOf_subset hw
  rw [outputCapDomain, mem_capDomain_surface]
  exact ⟨hwb, hwj _ (firstInput_ne_zero (hn := hn))⟩

theorem gzSigmaIn_ne_zero_mem {w : ℂ} (h : gzSigmaIn R w ≠ 0) :
    w ∈ capRegionOf R (gzRho n) (firstInput hn) := by
  by_contra hw
  exact h (capCutoffOf_eq_zero_of_not_mem hw)

theorem gzSigmaOut_ne_zero_mem {w : ℂ} (h : gzSigmaOut R w ≠ 0) : w ∈ capRegionOf R (gzRho n) 0 := by
  by_contra hw
  exact h (capCutoffOf_eq_zero_of_not_mem hw)

end Cutoffs

/-! ### The maps -/

section Maps

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane}
  {γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A) {Fam : ℂ → Submodule ℝ V} (hF : GZFam R ci co γi γo P L L' A Fam)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

/-- The disc Sobolev space of `GZ`. -/
abbrev gzDiscW (rk : ℕ) := DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

/-- **The plane field of the body carrier**: the glued family on the input cap surface. -/
abbrev gzF (Fam : ℂ → Submodule ℝ V) : Fin 1 → ℂ → Submodule ℝ V := fun _ z ↦ Fam z

/-- **The glued source space `X₃`.** -/
abbrev gzX₃ := boundarySubmodule two_lt_four id (gzΛ R hF)

/-- **The glued target space `Y₃`.** -/
abbrev gzY₃ (rk : ℕ) := DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

theorem strip_side_mem_circle {s : ℝ} (b : Bool) :
    ‖R.strip i₁ (s, if b then 1 else 0)‖ = 1 := by
  have hp : ((-1 : ℝ), (if b then (1 : ℝ) else 0)) ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    refine ⟨by simp, ?_⟩
    cases b <;> simp
  have hb := (shiftedInputCapEnd R i₁ (s + 1)).boundary _ hp (by cases b <;> simp)
  rw [shiftedInputCapEnd_apply R i₁ (s + 1) hp.2] at hb
  have he : ((-1 : ℝ) + (s + 1), (if b then (1 : ℝ) else 0)) = (s, if b then 1 else 0) := by
    ext <;> simp
  rw [he] at hb
  exact mem_sphere_zero_iff_norm.1 hb

include h hF in
/-- **The body planes are the glued planes where the body cutoff lives.** -/
theorem gzF_body (b : Bool) (s : ℝ) (hs : gzBody τ s ≠ 0) :
    gzF Fam 0 (R.strip i₁ (s, if b then 1 else 0)) = P b s := by
  have hpC : ((s, if b then 1 else 0) : ℝ × ℝ) ∈ closedStrip := by cases b <;> simp [closedStrip]
  have hS := strip_mem_pairSurface R hpC
  have hΓ := gzCoord_strip R hpC
  have hs2 : s < 2 := lt_of_not_ge fun h2 ↦ hs (gzBody_of_ge h2)
  have hs2' : -2 - τ < s := lt_of_not_ge fun h2 ↦ hs (gzBody_of_le h2)
  have hside : gzSide R (R.strip i₁ (s, if b then 1 else 0)) = b := by
    simp only [gzSide, hΓ]
    cases b <;> simp
  change Fam _ = _
  rw [hF.body _ hS (strip_side_mem_circle R b) (by rw [hΓ]; linarith [h.hL])
    (by rw [endDepth_zero_eq R hS, hΓ]; linarith [h.hL']), hside, hΓ]

/-! #### The body -/

/-- The body write into the input cap carrier. -/
abbrev gzBodyWrite := bodyWrite R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in

/-- The input cap carrier read back into the body. -/
abbrev gzBodyRead := bodyRead R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in

/-- The disc field of the body. -/
abbrev gzBodyField (w : ℂ) : V →L[ℝ] (Fin rk → ℂ) := gzChi R w • (A : V →L[ℝ] (Fin rk → ℂ))

/-- The inverse disc field of the body. -/
abbrev gzBodyFieldInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] V := gzChi R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)

include h in
theorem exists_gzBodyFwd :
    ∃ T : bodyCarrier R (gzF Fam) (L := L) (δ := δ) →L[ℝ] gzX₃ R hF,
      (∀ v, valueL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardValue (Sin) (gzBodyField R (A := A)) z (v.val z)) ∧
      (∀ v, derivativeL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardDeriv (Sin) (inputCapDomain d) (gzBodyField R (A := A)) z (v.val z)) := by
  obtain ⟨K, hK, hKd, hχK⟩ := exists_compact_gzChi R
  refine exists_discForward (inputCapSobolevData_valid R i₁ (by linarith [h.hL]) δ)
    ((contDiffOn_gzChi R).smul contDiffOn_const) hK hKd (fun w hw ↦ by simp [hχK w hw]) two_lt_four ?_
  intro i z _ v hv
  rw [gzΛ_eq R hF]
  have hi : i = 0 := fin_one_eq_zero' i
  subst hi
  exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)

/-- The disc forward of the body carrier. -/
@[expose] def gzBodyFwd : bodyCarrier R (gzF Fam) (L := L) (δ := δ) →L[ℝ]
    gzX₃ R hF := Classical.choose (exists_gzBodyFwd R h hF)

theorem gzBodyFwd_value (v : bodyCarrier R (gzF Fam) (L := L) (δ := δ)) :
    valueL ((gzBodyFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardValue (Sin) (gzBodyField R (A := A)) z (v.val z) :=
  (Classical.choose_spec (exists_gzBodyFwd R h hF)).1 v

theorem gzBodyFwd_deriv (v : bodyCarrier R (gzF Fam) (L := L) (δ := δ)) :
    derivativeL ((gzBodyFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (Sin) (inputCapDomain d) (gzBodyField R (A := A)) z (v.val z) :=
  (Classical.choose_spec (exists_gzBodyFwd R h hF)).2 v

include h in
theorem exists_gzBodyBwd :
    ∃ T : gzX₃ R hF →L[ℝ] bodyCarrier R (gzF Fam) (L := L) (δ := δ),
      ∀ u : gzX₃ R hF, ((T u).val : ℂ → V × V × V) =ᵐ[(Sin).measure] fun z ↦
        discBackwardJet (Sin) (inputCapDomain d) (gzBodyFieldInv R (A := A)) z
          (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) := by
  obtain ⟨K, hK, hKd, hχK⟩ := exists_compact_gzChi R
  refine exists_discBackward (inputCapSobolevData_valid R i₁ (by linarith [h.hL]) δ)
    ((contDiffOn_gzChi R).smul contDiffOn_const) hK hKd (fun w hw ↦ by simp [hχK w hw]) two_lt_four
    (gzΛ_smooth R hF) ?_
  intro i z _ v hv
  rw [gzΛ_eq R hF] at hv
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
  have hi : i = 0 := fin_one_eq_zero' i
  subst hi
  change gzChi R z • A.symm (A p) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ hp

/-- The disc backward into the body carrier. -/
@[expose] def gzBodyBwd : gzX₃ R hF →L[ℝ]
    bodyCarrier R (gzF Fam) (L := L) (δ := δ) :=
  Classical.choose (exists_gzBodyBwd R h hF)

theorem gzBodyBwd_ae (u : gzX₃ R hF) :
    ((gzBodyBwd R h hF u).val : ℂ → V × V × V) =ᵐ[(Sin).measure] fun z ↦
      discBackwardJet (Sin) (inputCapDomain d) (gzBodyFieldInv R (A := A)) z
        (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) :=
  Classical.choose_spec (exists_gzBodyBwd R h hF) u

/-- **`R.a₁₃`**: the strip body to the glued disc. -/
@[expose] def gzA₁₃ : StripW1p δ P 4 →L[ℝ] gzX₃ R hF :=
  (gzBodyFwd R h hF).comp (gzBodyWrite R h hF K₀in)

/-- **`R.b₃₁`**: the glued disc back to the strip body. -/
@[expose] def gzB₃₁ : gzX₃ R hF →L[ℝ] StripW1p δ P 4 :=
  (gzBodyRead R h hF K₀in).comp (gzBodyBwd R h hF)

/-! #### The caps -/

include h in
theorem exists_gzInFwd :
    ∃ T : inputCapW R γi i₁ L δ →L[ℝ] gzX₃ R hF,
      (∀ v, valueL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardValue (Sin) (fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z)) ∧
      (∀ v, derivativeL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardDeriv (Sin) (inputCapDomain d)
          (fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z)) := by
  refine exists_discForward (inputCapSobolevData_valid R i₁ (by linarith [h.hL]) δ)
    (((contDiffOn_capCutoffOf (fun _ ↦ one_pos) _).mono (surface_subset_closedBall' (inputCapDomain d))).smul
      contDiffOn_const) (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_inputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw]) two_lt_four ?_
  intro i z _ v hv
  by_cases hσ : gzSigmaIn R z = 0
  · simp [hσ]
  · rw [gzΛ_eq R hF]
    have hi : i = 0 := fin_one_eq_zero' i
    subst hi
    have hr := gzSigmaIn_ne_zero_mem R hσ
    have hpl : Fam z = inputCapPlanes R γi i₁ L 0 z := by
      rcases hr with hz | ⟨hzS, hz⟩
      · exact hF.inp _ (Or.inl hz)
      · refine hF.inp _ (Or.inr ⟨?_, by simp, ?_⟩)
        · exact (mem_pairSurface_iff (hn := hn)).2 ⟨(mem_surface_iff'.1 hzS).1,
            (mem_surface_iff'.1 hzS).2 0, (mem_surface_iff'.1 hzS).2 _⟩
        · rw [← endDepth_firstInput_eq]
          exact hz
    rw [hpl]
    exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)

include h in
theorem exists_gzOutFwd :
    ∃ T : outputCapW R γo L' δ →L[ℝ] gzX₃ R hF,
      (∀ v, valueL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardValue (Sout) (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z)) ∧
      (∀ v, derivativeL ((T v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
        discForwardDeriv (Sout) (outputCapDomain d hn)
          (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z)) := by
  refine exists_discForward (outputCapSobolevData_valid R (by linarith [h.hL']) δ)
    (((contDiffOn_capCutoffOf (fun _ ↦ one_pos) _).mono (surface_subset_closedBall' (outputCapDomain d hn))).smul
      contDiffOn_const) (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_outputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw]) two_lt_four ?_
  intro i z _ v hv
  by_cases hσ : gzSigmaOut R z = 0
  · simp [hσ]
  · rw [gzΛ_eq R hF]
    have hi : i = 0 := fin_one_eq_zero' i
    subst hi
    have hr := gzSigmaOut_ne_zero_mem R hσ
    have hpl : Fam z = outputCapPlanes R γo L' 0 z := by
      rcases hr with hz | ⟨hzS, hz⟩
      · exact hF.out _ (Or.inl hz)
      · exact hF.out _ (Or.inr ⟨(mem_pairSurface_iff (hn := hn)).2 ⟨(mem_surface_iff'.1 hzS).1,
            (mem_surface_iff'.1 hzS).2 0, (mem_surface_iff'.1 hzS).2 _⟩, by simp, hz⟩)
    rw [hpl]
    exact Submodule.smul_mem _ _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)

include h in
theorem exists_gzInBwd :
    ∃ T : gzX₃ R hF →L[ℝ] inputCapW R γi i₁ L δ,
      ∀ u : gzX₃ R hF, ((T u).val : ℂ → V × V × V) =ᵐ[(Sin).measure] fun z ↦
        discBackwardJet (Sin) (inputCapDomain d)
          (fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) z
          (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) := by
  refine exists_discBackward (inputCapSobolevData_valid R i₁ (by linarith [h.hL]) δ)
    (((contDiffOn_capCutoffOf (fun _ ↦ one_pos) _).mono (surface_subset_closedBall' (inputCapDomain d))).smul
      contDiffOn_const) (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_inputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw]) two_lt_four (gzΛ_smooth R hF) ?_
  intro i z _ v hv
  by_cases hσ : gzSigmaIn R z = 0
  · simp [hσ]
  · rw [gzΛ_eq R hF] at hv
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
    have hi : i = 0 := fin_one_eq_zero' i
    subst hi
    have hr := gzSigmaIn_ne_zero_mem R hσ
    have hpl : Fam z = inputCapPlanes R γi i₁ L 0 z := by
      rcases hr with hz | ⟨hzS, hz⟩
      · exact hF.inp _ (Or.inl hz)
      · refine hF.inp _ (Or.inr ⟨?_, by simp, ?_⟩)
        · exact (mem_pairSurface_iff (hn := hn)).2 ⟨(mem_surface_iff'.1 hzS).1,
            (mem_surface_iff'.1 hzS).2 0, (mem_surface_iff'.1 hzS).2 _⟩
        · rw [← endDepth_firstInput_eq]
          exact hz
    rw [hpl] at hp
    change gzSigmaIn R z • A.symm (A p) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Submodule.smul_mem _ _ hp

include h in
theorem exists_gzOutBwd :
    ∃ T : gzX₃ R hF →L[ℝ] outputCapW R γo L' δ,
      ∀ u : gzX₃ R hF, ((T u).val : ℂ → V × V × V) =ᵐ[(Sout).measure] fun z ↦
        discBackwardJet (Sout) (outputCapDomain d hn)
          (fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) z
          (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) := by
  refine exists_discBackward (outputCapSobolevData_valid R (by linarith [h.hL']) δ)
    (((contDiffOn_capCutoffOf (fun _ ↦ one_pos) _).mono (surface_subset_closedBall' (outputCapDomain d hn))).smul
      contDiffOn_const) (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_outputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw]) two_lt_four (gzΛ_smooth R hF) ?_
  intro i z _ v hv
  by_cases hσ : gzSigmaOut R z = 0
  · simp [hσ]
  · rw [gzΛ_eq R hF] at hv
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
    have hi : i = 0 := fin_one_eq_zero' i
    subst hi
    have hr := gzSigmaOut_ne_zero_mem R hσ
    have hpl : Fam z = outputCapPlanes R γo L' 0 z := by
      rcases hr with hz | ⟨hzS, hz⟩
      · exact hF.out _ (Or.inl hz)
      · exact hF.out _ (Or.inr ⟨(mem_pairSurface_iff (hn := hn)).2 ⟨(mem_surface_iff'.1 hzS).1,
            (mem_surface_iff'.1 hzS).2 0, (mem_surface_iff'.1 hzS).2 _⟩, by simp, hz⟩)
    rw [hpl] at hp
    change gzSigmaOut R z • A.symm (A p) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Submodule.smul_mem _ _ hp

/-- The input cap to the disc. -/
@[expose] def gzInFwd : inputCapW R γi i₁ L δ →L[ℝ] gzX₃ R hF :=
  Classical.choose (exists_gzInFwd R h hF)

/-- The output cap to the disc. -/
@[expose] def gzOutFwd : outputCapW R γo L' δ →L[ℝ] gzX₃ R hF :=
  Classical.choose (exists_gzOutFwd R h hF)

/-- The disc to the input cap. -/
@[expose] def gzInBwd : gzX₃ R hF →L[ℝ] inputCapW R γi i₁ L δ :=
  Classical.choose (exists_gzInBwd R h hF)

/-- The disc to the output cap. -/
@[expose] def gzOutBwd : gzX₃ R hF →L[ℝ] outputCapW R γo L' δ :=
  Classical.choose (exists_gzOutBwd R h hF)

theorem gzInFwd_value (v : inputCapW R γi i₁ L δ) :
    valueL ((gzInFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardValue (Sin) (fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z) :=
  (Classical.choose_spec (exists_gzInFwd R h hF)).1 v

theorem gzInFwd_deriv (v : inputCapW R γi i₁ L δ) :
    derivativeL ((gzInFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (Sin) (inputCapDomain d)
        (fun w ↦ gzSigmaIn R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z) :=
  (Classical.choose_spec (exists_gzInFwd R h hF)).2 v

theorem gzOutFwd_value (v : outputCapW R γo L' δ) :
    valueL ((gzOutFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardValue (Sout) (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z) :=
  (Classical.choose_spec (exists_gzOutFwd R h hF)).1 v

theorem gzOutFwd_deriv (v : outputCapW R γo L' δ) :
    derivativeL ((gzOutFwd R h hF v : gzX₃ R hF) : gzDiscW rk) =ᵐ[discMeasure] fun z ↦
      discForwardDeriv (Sout) (outputCapDomain d hn)
        (fun w ↦ gzSigmaOut R w • (A : V →L[ℝ] (Fin rk → ℂ))) z (v.val z) :=
  (Classical.choose_spec (exists_gzOutFwd R h hF)).2 v

theorem gzInBwd_ae (u : gzX₃ R hF) :
    ((gzInBwd R h hF u).val : ℂ → V × V × V) =ᵐ[(Sin).measure] fun z ↦
      discBackwardJet (Sin) (inputCapDomain d) (fun w ↦ gzSigmaIn R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V))
        z (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) :=
  Classical.choose_spec (exists_gzInBwd R h hF) u

theorem gzOutBwd_ae (u : gzX₃ R hF) :
    ((gzOutBwd R h hF u).val : ℂ → V × V × V) =ᵐ[(Sout).measure] fun z ↦
      discBackwardJet (Sout) (outputCapDomain d hn)
        (fun w ↦ gzSigmaOut R w • (A.symm : (Fin rk → ℂ) →L[ℝ] V)) z
        (valueL (u : gzDiscW rk) z, derivativeL (u : gzDiscW rk) z) :=
  Classical.choose_spec (exists_gzOutBwd R h hF) u

/-- **`R.a₂₃`**: the two caps to the glued disc. -/
@[expose] def gzA₂₃ : (inputCapW R γi i₁ L δ × outputCapW R γo L' δ) →L[ℝ] gzX₃ R hF :=
  (gzInFwd R h hF).coprod (gzOutFwd R h hF)

/-- **`R.b₃₂`**: the glued disc to the two caps. -/
@[expose] def gzB₃₂ : gzX₃ R hF →L[ℝ] (inputCapW R γi i₁ L δ × outputCapW R γo L' δ) :=
  (gzInBwd R h hF).prod (gzOutBwd R h hF)

end Maps

end JainFirst.Unconditional.Polygon.Caps.Degree
