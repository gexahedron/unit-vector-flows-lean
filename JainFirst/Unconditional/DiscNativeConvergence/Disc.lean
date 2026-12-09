module

public import JainFirst.Unconditional.DiscNativeConvergence.Root

/-!
# Disc native convergence, D: the disc gauge is a boundary window

Blueprint action `collar-coverage--disc-native-convergence`.

`discMatrix u r₁ m = (upperGL d_m)⁻¹ * gaugeGL (r₁ m) * cayleyGL` is the disc gauge read in the upper
half-plane coordinates of the disc (`cayleyGL`, the node flag `1` at `∞`) and of the domain `d_m` of
`u m`. After the root translation `c m` (`root_nearIdentity`):

* `disc_normalForm` **(the disc gauge)**: `(shiftGL (c m))⁻¹ * discMatrix u r₁ m` acts eventually as
  `ξ ↦ B m + λ m · ξ/(ν m ξ + 1)` with `B → κ = 2t₀ - 1`, `λ > 0`, `λ → 0`, `ν → 0`. The inputs are the
  disc side clause (three boundary points of the disc go to real points), the disc landing clause (the
  centre `0` goes into the closed upper half-plane) and the two node-collapse clauses at the points `0` and
  `2κ` of the root, transported through the near-identity part of the root gauge
  (`nearId_inv_smul`). This is the published boundary window
  `boundaryWindowGauge (u m).domain σ_m κ ε_m` up to a Möbius map tending to the identity.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.DiscFaceBuildings
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Möbius preliminaries -/

theorem shiftGL_inv_smul_coe (c : ℝ) (w : ℂ) :
    (shiftGL c)⁻¹ • (w : OnePoint ℂ) = ((((Real.exp (Real.pi * c) : ℝ) : ℂ) * w : ℂ) : OnePoint ℂ) := by
  rw [inv_smul_eq_iff, shiftGL_smul_coe]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- The inverse of a near-identity Möbius map `w ↦ (w + p)/(q w + 1)` is `w ↦ (w - p)/(1 - q w)`. -/
theorem nearId_inv_smul {N : GL (Fin 2) ℂ} {p q : ℝ}
    (hN : ∀ w : ℂ, N • (w : OnePoint ℂ) = if (q : ℂ) * w + 1 = 0 then OnePoint.infty else
      (((w + p) / (q * w + 1) : ℂ) : OnePoint ℂ))
    (hpq : p * q ≠ 1) {om : ℂ} (hom : 1 - (q : ℂ) * om ≠ 0) :
    N⁻¹ • (om : OnePoint ℂ) = (((om - p) / (1 - q * om) : ℂ) : OnePoint ℂ) := by
  have hpq' : (1 : ℂ) - p * q ≠ 0 := by
    intro h0
    apply hpq
    exact_mod_cast (sub_eq_zero.1 h0).symm
  have hden : (q : ℂ) * ((om - p) / (1 - q * om)) + 1 = (1 - p * q) / (1 - q * om) := by
    field_simp
    ring
  have hnum : (om - p) / (1 - q * om) + p = om * ((1 - p * q) / (1 - q * om)) := by
    rw [mul_div_assoc', div_add' _ _ _ hom]
    congr 1
    ring
  rw [inv_smul_eq_iff, hN, ite_eq_right (by rw [hden]; exact div_ne_zero hpq' hom), hden]
  congr 1
  rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero hpq' hom)]

/-- Points of the real line are sent by the Cayley map to the boundary circle. -/
theorem cayley_real_mem_discBoundary (x : ℝ) : ((x : ℂ) - I) / ((x : ℂ) + I) ∈ discBoundary := by
  have hne : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [mem_sphere_zero_iff_norm, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  have h1 : ‖(x : ℂ) - I‖ ^ 2 = ‖(x : ℂ) + I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem cayley_real_ne_one (x : ℝ) : ((x : ℂ) - I) / ((x : ℂ) + I) ≠ 1 :=
  (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show (0 : ℝ) ≤ ((x : ℂ)).im by simp)).2

/-! ### The disc gauge -/

/-- The disc gauge in half-plane coordinates of the disc and of the domain of `u m`. -/
def discMatrix {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
    {a b : O} {z : D.Generators a b} (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (r₁ : ℕ → SphereAutomorphism) (m : ℕ) : GL (Fin 2) ℂ :=
  (upperGL (u m).val.1)⁻¹ * gaugeGL (r₁ m) * cayleyGL

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {z : D.Generators a b} {rootLim : ℂ → M} {flag : ℂ} {l : O} {discLim : ℂ → M}
  {area : ℝ} {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z}
  {r₀ r₁ : ℕ → SphereAutomorphism}

theorem discMatrix_smul (m : ℕ) (ξ : OnePoint ℂ) :
    discMatrix u r₁ m • ξ = (upperGL (u m).val.1)⁻¹ • r₁ m (cayleyGL • ξ) := by
  rw [discMatrix, mul_smul, mul_smul, gaugeGL_apply]

/-- The relative gauge: the root inverse after the disc gauge, in half-plane coordinates. -/
theorem levelMatrix_inv_mul_discMatrix_smul (m : ℕ) (ξ : OnePoint ℂ) :
    ((levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * discMatrix u r₁ m) • ξ =
      (upperGL canonicalDomain)⁻¹ • (r₀ m).symm (r₁ m (cayleyGL • ξ)) := by
  rw [mul_smul, discMatrix_smul, levelMatrix_inv_smul, smul_inv_smul]

/-- The κ of a side: `2 t₀ - 1` with `t₀ = sideTime upper`. -/
def sideKappa (upper : Bool) : ℝ := 2 * sideTime upper - 1

theorem sideKappa_eq (upper : Bool) : sideKappa upper = if upper then 1 else -1 := by
  cases upper <;> norm_num [sideKappa, sideTime]

theorem abs_sideKappa (upper : Bool) : |sideKappa upper| = 1 := by
  rw [sideKappa_eq]
  cases upper <;> norm_num

theorem sideKappa_ne_zero (upper : Bool) : sideKappa upper ≠ 0 := by
  rw [sideKappa_eq]
  cases upper <;> norm_num

theorem stripExp_zero_sideTime (upper : Bool) :
    stripExp 0 (sideTime upper) = ((sideKappa upper : ℝ) : ℂ) := by
  rw [sideKappa_eq]
  cases upper
  · simp [sideTime, stripExp_zero_zero]
  · simp [sideTime, stripExp_zero_one]

theorem sideTime_cases (upper : Bool) : sideTime upper = 0 ∨ sideTime upper = 1 := by
  cases upper <;> simp [sideTime]

/-- The flag of a side, in the half-plane coordinate of the canonical domain, is `κ`. -/
theorem upperGL_inv_smul_flag (upper : Bool) :
    (upperGL canonicalDomain)⁻¹ •
        ((unaryFullStripChart canonicalDomain (0, sideTime upper) : ℂ) : OnePoint ℂ) =
      (((sideKappa upper : ℝ) : ℂ) : OnePoint ℂ) := by
  rw [upperGL_inv_smul_chart _ (boundaryTime_mem_closedStrip (sideTime_cases upper)),
    stripExp_zero_sideTime]

/-- The inverse of the relative gauge. -/
theorem relMatrix_inv_smul (m : ℕ) (v : OnePoint ℂ) :
    ((levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * discMatrix u r₁ m)⁻¹ • v =
      cayleyGL⁻¹ • (r₁ m).symm (r₀ m (upperGL canonicalDomain • v)) := by
  rw [inv_smul_eq_iff, levelMatrix_inv_mul_discMatrix_smul, smul_inv_smul,
    Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply, inv_smul_smul]

/-- Near-identity Möbius maps with parameters tending to `0`: their inverses send a sequence converging
to a finite point to a sequence converging to the same point. -/
theorem tendsto_nearId_inv_smul {N : ℕ → GL (Fin 2) ℂ} {p q : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hN : ∀ᶠ m in atTop, ∀ w : ℂ, N m • (w : OnePoint ℂ) =
      if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
        (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ))
    {v : ℕ → OnePoint ℂ} {κ : ℂ} (hv : Tendsto v atTop (𝓝 (κ : OnePoint ℂ))) :
    Tendsto (fun m ↦ (N m)⁻¹ • v m) atTop (𝓝 (κ : OnePoint ℂ)) := by
  have hfin : ∀ᶠ m in atTop, v m ≠ OnePoint.infty :=
    hv (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty κ))
  set om : ℕ → ℂ := fun m ↦ (v m).elim 0 id with homdef
  have hvom : ∀ᶠ m in atTop, v m = (om m : OnePoint ℂ) := hfin.mono fun m hm ↦ by
    obtain ⟨z', hz'⟩ := OnePoint.ne_infty_iff_exists.1 hm
    simp only [homdef, ← hz']
    rfl
  have hom : Tendsto om atTop (𝓝 κ) := tendsto_of_coe (hv.congr' (hvom.mono fun m hm ↦ hm))
  have hq' : Tendsto (fun m ↦ (q m : ℂ)) atTop (𝓝 0) := by simpa using hq.ofReal
  have hp' : Tendsto (fun m ↦ (p m : ℂ)) atTop (𝓝 0) := by simpa using hp.ofReal
  have hden : Tendsto (fun m ↦ (1 : ℂ) - q m * om m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hq'.mul hom)
  have hden' : ∀ᶠ m in atTop, (1 : ℂ) - q m * om m ≠ 0 := hden.eventually_ne one_ne_zero
  have hpq : ∀ᶠ m in atTop, p m * q m ≠ 1 := by
    have h := hp.mul hq
    rw [mul_zero] at h
    exact h.eventually_ne zero_ne_one
  have hlim : Tendsto (fun m ↦ (om m - p m) / (1 - q m * om m)) atTop (𝓝 κ) := by
    have h := (hom.sub hp').div hden one_ne_zero
    rw [sub_zero, div_one] at h
    exact h
  refine ((OnePoint.continuous_coe.tendsto _).comp hlim).congr' ?_
  filter_upwards [hN, hvom, hden', hpq] with m hm hvm hdm hpqm
  rw [Function.comp_apply, hvm, nearId_inv_smul hm hpqm hdm]

/-- **The disc gauge after the root translation** (`disc_normalForm`): for a face on the side `upper`
(flag `unaryFullStripChart canonicalDomain (0, sideTime upper)`), with the
near-identity decomposition of the root gauge, `(shiftGL (c m))⁻¹ * discMatrix u r₁ m` acts eventually as
`ξ ↦ B m + λ m · ξ/(ν m ξ + 1)`, `B → κ`, `λ > 0`, `λ → 0`, `ν → 0`. -/
theorem disc_normalForm (upper : Bool)
    (hG : FaceGaugeData (I := I) rootLim flag l discLim area u r₀ r₁)
    (hflag : flag = unaryFullStripChart canonicalDomain (0, sideTime upper))
    {c p q : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hN : ∀ᶠ m in atTop, ∀ w : ℂ,
        ((levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * shiftGL (c m)) • (w : OnePoint ℂ) =
          if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
            (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ)) :
    ∃ B lam ν : ℕ → ℝ, Tendsto B atTop (𝓝 (sideKappa upper)) ∧ Tendsto lam atTop (𝓝 0) ∧
      Tendsto ν atTop (𝓝 0) ∧ (∀ᶠ m in atTop, 0 < lam m) ∧
      ∀ᶠ m in atTop, ∀ ξ : ℂ, ((shiftGL (c m))⁻¹ * discMatrix u r₁ m) • (ξ : OnePoint ℂ) =
        if (ν m : ℂ) * ξ + 1 = 0 then OnePoint.infty else
          ((((B m : ℂ) + lam m * (ξ / (ν m * ξ + 1))) : ℂ) : OnePoint ℂ) := by
  set κ := sideKappa upper with hκdef
  obtain ⟨Hm, hHm⟩ : ∃ Hm : ℕ → GL (Fin 2) ℂ,
      Hm = fun m ↦ (shiftGL (c m))⁻¹ * discMatrix u r₁ m := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → GL (Fin 2) ℂ,
      N = fun m ↦ (levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * shiftGL (c m) := ⟨_, rfl⟩
  obtain ⟨Bh, hBh⟩ : ∃ Bh : ℕ → GL (Fin 2) ℂ,
      Bh = fun m ↦ (levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * discMatrix u r₁ m :=
    ⟨_, rfl⟩
  have hHN : ∀ m, Hm m = (N m)⁻¹ * Bh m := by
    intro m
    simp only [hHm, hNdef, hBh]
    group
  have hN' : ∀ᶠ m in atTop, ∀ w : ℂ, N m • (w : OnePoint ℂ) =
      if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
        (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ) := by
    rw [hNdef]
    exact hN
  -- (i) Real values at real points.
  have hreal1 : ∀ x : ℝ, ∀ᶠ m in atTop, ∃ y : ℝ,
      Hm m • ((x : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ) := by
    intro x
    set w := ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) with hwdef
    filter_upwards [hG.discSide w (cayley_real_mem_discBoundary x) (cayley_real_ne_one x)] with m hm
    obtain ⟨j', -, hmem⟩ := hm
    have hfin : r₁ m (w : OnePoint ℂ) = (affineRead (r₁ m) w : OnePoint ℂ) := by
      cases hr : r₁ m (w : OnePoint ℂ) with
      | infty =>
        exfalso
        have h0 : affineRead (r₁ m) w = 0 := by simp only [affineRead, hr]; rfl
        exact side_ne_zero _ j' hmem h0
      | coe z' => simp only [affineRead, hr]; rfl
    obtain ⟨y, hy, -, -⟩ := side_upper (u m).val.1 j' hmem
    refine ⟨Real.exp (Real.pi * c m) * y, ?_⟩
    rw [hHm]
    dsimp only
    rw [mul_smul, discMatrix_smul, cayleyGL_smul_coe (by simp), ← hwdef, hfin, hy,
      shiftGL_inv_smul_coe]
    push_cast
    rfl
  have hreal : ∀ᶠ m in atTop,
      (∃ y : ℝ, Hm m • (((0 : ℝ) : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, Hm m • (((1 : ℝ) : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, Hm m • (((-1 : ℝ) : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) :=
    (hreal1 0).and ((hreal1 1).and (hreal1 (-1)))
  -- (ii) The centre of the disc goes into the closed upper half-plane.
  have hint : ∀ᶠ m in atTop, ∃ ζ : ℂ,
      Hm m • ((Complex.I : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ) ∧ 0 ≤ ζ.im := by
    have h0mem : (0 : ℂ) ∈ closedDisc ∩ {1}ᶜ := ⟨by simp, by simp⟩
    filter_upwards [hG.discLanding {0} isCompact_singleton (singleton_subset_iff.2 h0mem)] with m hm
    obtain ⟨z', hz', hze⟩ := hm 0 rfl
    have hcI : cayleyGL • ((Complex.I : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [cayleyGL_smul_coe (by simp)]
      congr 1
      simp
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, (upperGL (u m).val.1)⁻¹ • (z' : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
      cases hc : (upperGL (u m).val.1)⁻¹ • (z' : OnePoint ℂ) with
      | infty =>
        exfalso
        rw [inv_smul_eq_iff, upperGL_smul_infty] at hc
        exact hz'.2 ⟨0, (OnePoint.coe_injective hc).symm⟩
      | coe ζ => exact ⟨ζ, rfl⟩
    have hζim : 0 ≤ ζ.im := upperGL_im_nonneg (u m).val.1 (by
      rw [← hζ, smul_inv_smul]
      exact ⟨z', hz', rfl⟩)
    refine ⟨((Real.exp (Real.pi * c m) : ℝ) : ℂ) * ζ, ?_, ?_⟩
    · rw [hHm]
      dsimp only
      rw [mul_smul, discMatrix_smul, hcI, ← hze, hζ, shiftGL_inv_smul_coe]
    · rw [Complex.im_ofReal_mul]
      exact mul_nonneg (Real.exp_pos _).le hζim
  -- (iii) The point `0` of the disc collapses onto `κ`.
  have hBh0 : Tendsto (fun m ↦ Bh m • ((0 : ℂ) : OnePoint ℂ)) atTop
      (𝓝 ((κ : ℂ) : OnePoint ℂ)) := by
    have hc0 : cayleyGL • ((0 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
      rw [cayleyGL_smul_coe (by simp)]
      congr 1
      field_simp
      ring
    have hne : ((-1 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by
      intro h
      have h' := OnePoint.coe_injective h
      norm_num at h'
    have h1 := tendsto_of_collapses hG.collapseRoot
      (tendsto_const_nhds (x := ((-1 : ℂ) : OnePoint ℂ))) hne
    have h2 := ((continuous_gl_smul (upperGL canonicalDomain)⁻¹).tendsto _).comp h1
    rw [hflag, upperGL_inv_smul_flag] at h2
    refine h2.congr fun m ↦ ?_
    rw [hBh]
    dsimp only [Function.comp_apply]
    rw [levelMatrix_inv_mul_discMatrix_smul, hc0]
  have hH0 : Tendsto (fun m ↦ Hm m • ((0 : ℂ) : OnePoint ℂ)) atTop
      (𝓝 ((κ : ℂ) : OnePoint ℂ)) := by
    have h := tendsto_nearId_inv_smul (N := N) hp hq hN' hBh0
    refine h.congr fun m ↦ ?_
    rw [hHN m, mul_smul (N m)⁻¹ (Bh m)]
  -- (iv) The root off `κ` collapses onto the node `∞` of the disc.
  have hinv : ∀ x : ℝ, x ≠ κ → Tendsto (fun m ↦ (Hm m)⁻¹ • ((x : ℂ) : OnePoint ℂ)) atTop
      (𝓝 OnePoint.infty) := by
    intro x hx
    have hq' : Tendsto (fun m ↦ (q m : ℂ)) atTop (𝓝 0) := by simpa using hq.ofReal
    have hp' : Tendsto (fun m ↦ (p m : ℂ)) atTop (𝓝 0) := by simpa using hp.ofReal
    have hden : Tendsto (fun m ↦ (q m : ℂ) * x + 1) atTop (𝓝 1) := by
      simpa using (hq'.mul_const (x : ℂ)).add_const 1
    have hlim : Tendsto (fun m ↦ ((x : ℂ) + p m) / (q m * x + 1)) atTop (𝓝 (x : ℂ)) := by
      have h := (tendsto_const_nhds (x := (x : ℂ))).add hp' |>.div hden one_ne_zero
      rw [add_zero, div_one] at h
      exact h
    have hNx : Tendsto (fun m ↦ N m • ((x : ℂ) : OnePoint ℂ)) atTop (𝓝 ((x : ℂ) : OnePoint ℂ)) := by
      refine ((OnePoint.continuous_coe.tendsto _).comp hlim).congr' ?_
      filter_upwards [hN', hden.eventually_ne one_ne_zero] with m hm hd
      rw [Function.comp_apply, hm, ite_eq_right hd]
    have hU := ((continuous_gl_smul (upperGL canonicalDomain)).tendsto _).comp hNx
    have hneq : upperGL canonicalDomain • ((x : ℂ) : OnePoint ℂ) ≠ (flag : OnePoint ℂ) := by
      rw [hflag]
      intro h
      have h' := congrArg (fun w ↦ (upperGL canonicalDomain)⁻¹ • w) h
      simp only [inv_smul_smul] at h'
      rw [upperGL_inv_smul_flag] at h'
      exact hx (by exact_mod_cast OnePoint.coe_injective h')
    have h1 := tendsto_of_collapses hG.collapseDisc hU hneq
    have h2 := ((continuous_gl_smul cayleyGL⁻¹).tendsto _).comp h1
    have h1' : cayleyGL⁻¹ • ((1 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
      rw [inv_smul_eq_iff, cayleyGL_smul_infty]
    rw [h1'] at h2
    refine h2.congr fun m ↦ ?_
    have e : (Hm m)⁻¹ • ((x : ℂ) : OnePoint ℂ) = (Bh m)⁻¹ • (N m • ((x : ℂ) : OnePoint ℂ)) := by
      rw [hHN m, _root_.mul_inv_rev, inv_inv, mul_smul]
    rw [e, hBh, hNdef]
    dsimp only [Function.comp_apply]
    rw [relMatrix_inv_smul]
  have hκ0 : κ ≠ 0 := sideKappa_ne_zero upper
  have hres := exists_discNormalForm Hm (x₁ := 0) (x₂ := 1) (x₃ := -1) (by norm_num) (by norm_num)
    (by norm_num) hreal hint hκ0 hH0 (hinv 0 (Ne.symm hκ0))
    (hinv (2 * κ) (fun h ↦ hκ0 (by linarith)))
  rw [hHm] at hres
  exact hres

end JainFirst.Unconditional.DiscNativeConvergence
