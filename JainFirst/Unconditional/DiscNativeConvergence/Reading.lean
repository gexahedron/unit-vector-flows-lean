module

public import JainFirst.Unconditional.DiscNativeConvergence.Disc
public import JainFirst.Unconditional.DiscNativeConvergence.Transport
public import JainFirst.Unconditional.PuncturedLevels.Interfaces
public import JainFirst.Native.NativeDiscFacePreglueCutoff
import all JainFirst.StripCompactnessRescaling

/-!
# Disc native convergence, I: the strip-level reading identities

Blueprint action `collar-coverage--disc-native-convergence`.

* `HalfPlaneJetConverges F F₀`: smooth convergence on the closed upper half-plane: values uniformly on
  compact subsets, and every derivative within the closed upper half-plane in every chart, uniformly on
  compact subsets (the half-plane analogue of the published `PuncturedLevels.StripJetConvergesOff`).
* `sideNode upper = i t₀`: the node of a side in complex strip coordinates.
* `root_read_eq`: the translated native strip `p ↦ strip_m (p + σ)` is the gauged root map read through
  `rootRead` at the parameters of the near-identity decomposition of the root gauge and of the shift
  `σ - c`.
* `disc_read_eq`: the native strip at the rescaled point `rescaledPoint upper σ s ζ` of the published
  insertion convention is the gauged disc map read through `discRead` at `(ε, ν)`, `s = ε/π`, for the
  window centre `σ = c - log |B| / π` and scale `ε = λ/|B|` of the disc normal form.
* `gauged_contMDiffOn`, `tendstoUniformlyOn_of_jets`: smoothness of the gauged maps on compact sets that
  land in the punctured disc, and uniform convergence in `M` from the chart jets (compact manifold with
  `TwoPointCharts`).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.DiscFaceBuildings JainFirst.StripCompactness
  JainFirst.NativeDiscFacePreglue
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Defs

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [MetricSpace M] [ChartedSpace H M]

/-- **Smooth convergence on the closed upper half-plane**: values uniformly on every compact subset of
the closed upper half-plane, and every derivative within the closed upper half-plane in every target
chart, uniformly on every compact subset whose limit values lie in the chart. -/
def HalfPlaneJetConverges (F : ℕ → ℂ → M) (F₀ : ℂ → M) : Prop :=
  (∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane → TendstoUniformlyOn F F₀ atTop K) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane → ∀ y : M,
      (∀ ζ ∈ K, F₀ ζ ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ F m) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) boundaryHalfPlane) atTop K

end Defs

/-- The node of a side in complex strip coordinates: `i t₀`, `t₀ = sideTime upper`. -/
def sideNode (upper : Bool) : ℂ := ((sideTime upper : ℝ) : ℂ) * I

theorem eq_sideNode_of {upper : Bool} {z : ℂ} (h : (z.re, z.im) = ((0 : ℝ), sideTime upper)) :
    z = sideNode upper := by
  have h1 : z.re = 0 := congrArg Prod.fst h
  have h2 : z.im = sideTime upper := congrArg Prod.snd h
  apply Complex.ext <;> simp [sideNode, h1, h2]

/-! ### Strip exponentials of translated and rescaled points -/

theorem norm_stripExp (s t : ℝ) : ‖stripExp s t‖ = Real.exp (-Real.pi * s) := by
  rw [stripExp_eq, norm_neg, Complex.norm_exp]
  congr 1
  simp

theorem stripExp_shift (s c t : ℝ) :
    stripExp (s + c) t = ((Real.exp (-Real.pi * c) : ℝ) : ℂ) * stripExp s t := stripExp_add s c t

/-- The strip exponential of a rescaled point of the published insertion convention. -/
theorem stripExp_rescaledPoint (upper : Bool) (σ s : ℝ) (ζ : ℂ) :
    stripExp (rescaledPoint upper σ s ζ).1 (rescaledPoint upper σ s ζ).2 =
      ((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * (sideKappa upper : ℂ) *
        Complex.exp ((sideKappa upper : ℂ) * (Real.pi : ℂ) * (s : ℂ) * ζ) := by
  rw [sideKappa_eq]
  rw [stripExp_eq, Complex.ofReal_exp]
  cases upper
  · simp only [rescaledPoint, Bool.false_eq_true, ↓reduceIte]
    have h : -(Real.pi : ℂ) * (((σ + s * ζ.re : ℝ) : ℂ) + ((s * ζ.im : ℝ) : ℂ) * I) =
        ((-Real.pi * σ : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * (Real.pi : ℂ) * (s : ℂ) * ζ := by
      push_cast
      conv_rhs => rw [← Complex.re_add_im ζ]
      ring
    rw [h, Complex.exp_add]
    push_cast
    ring
  · simp only [rescaledPoint, ↓reduceIte]
    have h : -(Real.pi : ℂ) * (((σ - s * ζ.re : ℝ) : ℂ) + ((1 - s * ζ.im : ℝ) : ℂ) * I) =
        ((-Real.pi * σ : ℝ) : ℂ) + -((Real.pi : ℂ) * I) +
          ((1 : ℝ) : ℂ) * (Real.pi : ℂ) * (s : ℂ) * ζ := by
      push_cast
      conv_rhs => rw [← Complex.re_add_im ζ]
      ring
    rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast
    ring

section Readings

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {z : D.Generators a b} {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z}
  {r₀ r₁ : ℕ → SphereAutomorphism}

/-- **The root reading identity.** -/
theorem root_read_eq (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {m : ℕ} {c p q δ : ℝ}
    (hNm : ∀ w : ℂ,
      ((levelMatrix (u m).val.1 canonicalDomain (r₀ m))⁻¹ * shiftGL c) • (w : OnePoint ℂ) =
        if (q : ℂ) * w + 1 = 0 then OnePoint.infty else
          (((w + p) / (q * w + 1) : ℂ) : OnePoint ℂ))
    {x : ℂ} (hx : x ∈ complexStrip) (hpole : (q : ℂ) * shiftedExp δ x + 1 ≠ 0) (hpq : p * q < 1) :
    (unaryConfigurationStrip D a b z z hData (u m)).val.complexMap (x + ((c + δ : ℝ) : ℂ)) =
      gauged u r₀ m (rootRead canonicalDomain ((p, q), δ) x) := by
  set R := levelMatrix (u m).val.1 canonicalDomain (r₀ m) with hR
  set w' := nearId (p, q) (shiftedExp δ x) with hw'
  have hw'im : 0 ≤ w'.im := nearId_im_nonneg' hpq.le (shiftedExp_im_nonneg δ hx)
  have hNw : (R⁻¹ * shiftGL c) • ((shiftedExp δ x : ℂ) : OnePoint ℂ) = (w' : OnePoint ℂ) := by
    rw [hNm, ite_eq_right hpole]
    rfl
  have hxs : ((x.re + (c + δ) : ℝ), x.im) ∈ closedStrip := show x.im ∈ Icc (0 : ℝ) 1 from hx
  have hr : r₀ m ((rootRead canonicalDomain ((p, q), δ) x : ℂ) : OnePoint ℂ) =
      (unaryFullStripChart (u m).val.1 (x.re + (c + δ), x.im) : OnePoint ℂ) := by
    have h1 : ((rootRead canonicalDomain ((p, q), δ) x : ℂ) : OnePoint ℂ) =
        upperGL canonicalDomain • ((R⁻¹ * shiftGL c) • ((shiftedExp δ x : ℂ) : OnePoint ℂ)) := by
      rw [hNw]
      exact (upperGL_smul_coe_of_im_nonneg canonicalDomain hw'im).symm
    have h2 : r₀ m (upperGL canonicalDomain •
          ((R⁻¹ * shiftGL c) • ((shiftedExp δ x : ℂ) : OnePoint ℂ))) =
        upperGL (u m).val.1 • shiftGL c • ((shiftedExp δ x : ℂ) : OnePoint ℂ) := by
      have h3 := levelMatrix_smul (u m).val.1 canonicalDomain (r₀ m)
        ((R⁻¹ * shiftGL c) • ((shiftedExp δ x : ℂ) : OnePoint ℂ))
      rw [eq_inv_smul_iff] at h3
      rw [← h3, ← hR, ← mul_smul R (R⁻¹ * shiftGL c), mul_inv_cancel_left]
    have hexp : ((Real.exp (-Real.pi * c) : ℝ) : ℂ) * shiftedExp δ x =
        stripExp (x.re + (c + δ)) x.im := by
      rw [shiftedExp, stripExp_shift,
        show -Real.pi * (c + δ) = -Real.pi * c + -Real.pi * δ by ring, Real.exp_add,
        Complex.ofReal_mul]
      ring
    rw [h1, h2, shiftGL_smul_coe, hexp]
    exact upperGL_smul_stripExp _ hxs
  have hread : affineRead (r₀ m) (rootRead canonicalDomain ((p, q), δ) x) =
      unaryFullStripChart (u m).val.1 (x.re + (c + δ), x.im) := by
    unfold affineRead
    rw [hr]
    rfl
  have hb := (unaryConfigurationStrip_readback D a b z z hData (u m)).2.2.2 hxs
  unfold gauged
  rw [hread]
  change stripMap _ ((x + ((c + δ : ℝ) : ℂ)).re, (x + ((c + δ : ℝ) : ℂ)).im) = _
  have he : ((x + ((c + δ : ℝ) : ℂ)).re, (x + ((c + δ : ℝ) : ℂ)).im) =
      ((x.re + (c + δ) : ℝ), x.im) := by simp
  rw [he, hb]
  rfl

theorem sideKappa_mul_self (upper : Bool) : (sideKappa upper : ℂ) * sideKappa upper = 1 := by
  rw [← Complex.ofReal_mul, sideKappa_eq]
  cases upper <;> norm_num

/-- **The disc reading identity.** -/
theorem disc_read_eq (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {upper : Bool} {m : ℕ} {c B lam ν : ℝ}
    (hHm : ∀ ξ : ℂ, ((shiftGL c)⁻¹ * discMatrix u r₁ m) • (ξ : OnePoint ℂ) =
      if (ν : ℂ) * ξ + 1 = 0 then OnePoint.infty else
        ((((B : ℂ) + lam * (ξ / (ν * ξ + 1))) : ℂ) : OnePoint ℂ))
    (hBs : sideKappa upper * B = |B|) (hB0 : 0 < |B|)
    {ζ : ℂ} (hζ : 0 ≤ ζ.im) (hwin : ((lam / |B|, ν), ζ) ∈ discWindow (sideKappa upper))
    (hstrip : rescaledPoint upper (c - Real.log |B| / Real.pi) (lam / |B| / Real.pi) ζ ∈
      closedStrip) :
    stripMap (unaryConfigurationStrip D a b z z hData (u m)).val.map
        (rescaledPoint upper (c - Real.log |B| / Real.pi) (lam / |B| / Real.pi) ζ) =
      gauged u r₁ m (discRead (sideKappa upper) (lam / |B|, ν) ζ) := by
  set κ := sideKappa upper with hκ
  set ε := lam / |B| with hε
  set X := discX κ (ε, ν) ζ with hX
  set Ξ := discXi κ (ε, ν) ζ with hΞ
  set P := rescaledPoint upper (c - Real.log |B| / Real.pi) (ε / Real.pi) ζ with hP
  have hd : 1 - (ν : ℂ) * X ≠ 0 := discWindow_denom hwin
  have hΞim : 0 ≤ Ξ.im := im_discXi_nonneg (abs_sideKappa upper) hζ hwin.1
  obtain ⟨hνΞ, hNΞ⟩ := discXi_nearForm κ (ε, ν) ζ hd
  have hκκ : (κ : ℂ) * κ = 1 := sideKappa_mul_self upper
  have hlam : (lam : ℂ) = (ε : ℂ) * κ * B := by
    have h1 : lam = ε * (κ * B) := by rw [hBs, hε, div_mul_cancel₀ _ hB0.ne']
    rw [h1]
    push_cast
    ring
  have hval : (B : ℂ) + lam * X = B * Complex.exp ((κ : ℂ) * ε * ζ) := by
    have hm : (κ : ℂ) * ε * X = Complex.exp ((κ : ℂ) * ε * ζ) - 1 := mul_discX κ (ε, ν) ζ
    rw [hlam]
    linear_combination (B : ℂ) * hm
  have hmat : discMatrix u r₁ m • (Ξ : OnePoint ℂ) =
      shiftGL c • ((((B : ℂ) * Complex.exp ((κ : ℂ) * ε * ζ)) : ℂ) : OnePoint ℂ) := by
    have h1 := hHm Ξ
    rw [ite_eq_right hνΞ, hNΞ, hval] at h1
    rw [← h1, mul_smul, smul_inv_smul]
  have hσ : Real.exp (-Real.pi * (c - Real.log |B| / Real.pi)) = Real.exp (-Real.pi * c) * |B| := by
    rw [show -Real.pi * (c - Real.log |B| / Real.pi) = -Real.pi * c + Real.log |B| by
      field_simp; ring, Real.exp_add, Real.exp_log hB0]
  have hBκ : ((|B| : ℝ) : ℂ) * κ = B := by
    rw [← hBs]
    push_cast
    linear_combination (B : ℂ) * hκκ
  have hexp : shiftGL c • ((((B : ℂ) * Complex.exp ((κ : ℂ) * ε * ζ)) : ℂ) : OnePoint ℂ) =
      ((stripExp P.1 P.2 : ℂ) : OnePoint ℂ) := by
    rw [shiftGL_smul_coe, hP, stripExp_rescaledPoint, ← hκ, hσ]
    congr 1
    have hs : (κ : ℂ) * (Real.pi : ℂ) * ((ε / Real.pi : ℝ) : ℂ) * ζ = (κ : ℂ) * ε * ζ := by
      push_cast
      field_simp
    rw [hs, Complex.ofReal_mul]
    linear_combination (-((Real.exp (-Real.pi * c) : ℝ) : ℂ) * Complex.exp ((κ : ℂ) * ε * ζ)) * hBκ
  have hr : r₁ m ((discRead κ (ε, ν) ζ : ℂ) : OnePoint ℂ) =
      (unaryFullStripChart (u m).val.1 P : OnePoint ℂ) := by
    have h1 : ((discRead κ (ε, ν) ζ : ℂ) : OnePoint ℂ) = cayleyGL • (Ξ : OnePoint ℂ) :=
      (cayleyGL_smul_coe hΞim).symm
    have h2 := discMatrix_smul (u := u) (r₁ := r₁) m (Ξ : OnePoint ℂ)
    rw [h1, ← smul_inv_smul (upperGL (u m).val.1) (r₁ m (cayleyGL • (Ξ : OnePoint ℂ))), ← h2, hmat,
      hexp]
    exact upperGL_smul_stripExp _ hstrip
  have hread : affineRead (r₁ m) (discRead κ (ε, ν) ζ) = unaryFullStripChart (u m).val.1 P := by
    unfold affineRead
    rw [hr]
    rfl
  have hb := (unaryConfigurationStrip_readback D a b z z hData (u m)).2.2.2 hstrip
  unfold gauged
  rw [hread, hb]
  rfl

/-! ### Smoothness and values of the gauged maps -/

/-- The gauged maps are smooth on every set that eventually lands in the punctured disc. -/
theorem gauged_contMDiffOn (r : ℕ → SphereAutomorphism) {K : Set ℂ}
    (hland : ∀ᶠ m in atTop, ∀ w ∈ K, r m (w : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) :
    ∀ᶠ m in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (gauged u r m) K := by
  filter_upwards [hland] with m hm
  have hval : ∀ w ∈ K, r m (w : OnePoint ℂ) = (affineRead (r m) w : OnePoint ℂ) ∧
      affineRead (r m) w ∈ (u m).val.1.surface := by
    intro w hw
    obtain ⟨z', hz', he⟩ := hm w hw
    have he' : ((z' : ℂ) : OnePoint ℂ) = r m (w : OnePoint ℂ) := he
    have h1 : affineRead (r m) w = z' := by
      unfold affineRead
      rw [← he']
      rfl
    exact ⟨by rw [h1]; exact he'.symm, h1 ▸ hz'⟩
  have haff : ContDiffOn ℝ ∞ (affineRead (r m)) K := fun w hw ↦
    (Extraction.contDiffAt_affineRead (r m) (by rw [(hval w hw).1]; exact OnePoint.coe_ne_infty _)
      ).contDiffWithinAt
  exact (u m).val.2.solution.smooth.comp haff.contMDiffOn fun w hw ↦ (hval w hw).2

omit [IsManifold I ∞ M] in
/-- Uniform convergence in `M` from the chart jets, on a compact manifold with `TwoPointCharts`. -/
theorem tendstoUniformlyOn_of_jets [CompactSpace M] (hTP : TwoPointCharts I M)
    {G : ℕ → ℂ → M} {G₀ : ℂ → M} {Λ : Set ℂ} (hG₀ : ContinuousOn G₀ Λ)
    (hjets : ∀ K : Set ℂ, IsCompact K → K ⊆ Λ → ∀ y : M,
      (∀ w ∈ K, G₀ w ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ G m) Λ)
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ G₀) Λ) atTop K) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ Λ → TendstoUniformlyOn G G₀ atTop K :=
  fun _ hK hKΛ ↦ tendstoUniformlyOn_of_chartwise hTP hG₀
    (fun K' hK'Λ hK' y hy ↦ DiscVertexMapClauses.tendstoUniformlyOn_of_iteratedFDerivWithin_zero
      (hjets K' hK' hK'Λ y hy 0)) hK hKΛ

end Readings

end JainFirst.Unconditional.DiscNativeConvergence
