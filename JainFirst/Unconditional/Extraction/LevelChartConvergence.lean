module

public import JainFirst.Unconditional.Extraction.StripGauge
public import JainFirst.Unconditional.Extraction.JetPrecomposition
public import JainFirst.StripCompactnessRescaling
public import JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.StripCompactnessRescaling

/-!
# Gate 3, package G3-E1b (analytic part): from strip coordinates to every sphere chart

A level of a no-concentration strip limit is obtained in translated strip coordinates: the maps
`z ↦ u_m(χ_{d_m}(Re z + c_m, Im z))` converge to `z ↦ v(χ_{d'}(Re z, Im z))` with all
derivatives, uniformly on compact subsets of the closed strip (`StripJetConverges`).
`allChartMapConverges_of_stripJet` turns this into the literal clause
`NativeInterface.V2.AllChartMapConverges` of `ParametrizedConverges`, for the explicit gauges
`levelGauge d_m d' c_m`: smooth convergence in every chart `σ` of the Riemann sphere on the
punctured disc of the level, including at its labelled sides. This is the input `hmap` of
`parametrizedConverges_stripChain`.

The proof is local: near each point, `σ` is a Möbius map (`Diffeomorph.exists_coe_eq_smul`),
the preimage of the punctured disc has unique derivatives (image of the punctured disc under
the inverse Möbius map), and `tendstoUniformlyOn_iteratedFDerivWithin_comp` transports the jets.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.StripCompactness
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Affine reads of sphere automorphisms -/

theorem uniqueDiffOn_complexStrip : UniqueDiffOn ℝ complexStrip := by
  have hS : complexStrip = {c : ℂ | 0 ≤ c.im} ∩ {c : ℂ | c.im ≤ 1} := by
    ext z
    simp [complexStrip]
  rw [hS]
  apply uniqueDiffOn_convex
    ((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ)))
  rw [← hS]
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hz : Complex.I / 2 ∈ U := by norm_num [U]
  exact ⟨Complex.I / 2, interior_mono hUS (by rwa [hU.interior_eq])⟩

/-- Near a point with finite image, the affine read of a sphere automorphism is the fractional
linear formula of its Möbius matrix, and the automorphism takes finite values. -/
theorem affineRead_sphere_local (σ : SphereAutomorphism) {z : ℂ}
    (hz : σ (z : OnePoint ℂ) ≠ OnePoint.infty) :
    ∃ g : GL (Fin 2) ℂ, g 1 0 * z + g 1 1 ≠ 0 ∧
      (∀ᶠ w : ℂ in 𝓝 z, σ (w : OnePoint ℂ) = ((affineRead σ w : ℂ) : OnePoint ℂ)) ∧
      affineRead σ =ᶠ[𝓝 z] fun w ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
  obtain ⟨g, hg⟩ := σ.exists_coe_eq_smul (by simp)
  have hden : g 1 0 * z + g 1 1 ≠ 0 := by
    intro h0
    apply hz
    rw [hg]
    change g • (z : OnePoint ℂ) = OnePoint.infty
    rw [OnePoint.smul_some_eq_ite, ite_eq_left h0]
  have hopen : IsOpen {w : ℂ | g 1 0 * w + g 1 1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hval : ∀ w ∈ {w : ℂ | g 1 0 * w + g 1 1 ≠ 0},
      σ (w : OnePoint ℂ) = (((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) : ℂ) : OnePoint ℂ) := by
    intro w hw
    rw [hg]
    exact gl_smul_coe hw
  refine ⟨g, hden, ?_, ?_⟩
  · filter_upwards [hopen.mem_nhds hden] with w hw
    rw [hval w hw, affineRead, hval w hw]
    rfl
  · filter_upwards [hopen.mem_nhds hden] with w hw
    rw [affineRead, hval w hw]
    rfl

theorem contDiffAt_affineRead (σ : SphereAutomorphism) {z : ℂ}
    (hz : σ (z : OnePoint ℂ) ≠ OnePoint.infty) : ContDiffAt ℝ ∞ (affineRead σ) z := by
  obtain ⟨g, hden, -, he⟩ := affineRead_sphere_local σ hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  have hnum : ContDiffAt ℂ ∞ (fun w : ℂ ↦ g 0 0 * w + g 0 1) z := by fun_prop
  have hdenf : ContDiffAt ℂ ∞ (fun w : ℂ ↦ g 1 0 * w + g 1 1) z := by fun_prop
  exact (hnum.div hdenf hden).restrict_scalars ℝ

theorem eventually_coe_affineRead (σ : SphereAutomorphism) {z : ℂ}
    (hz : σ (z : OnePoint ℂ) ≠ OnePoint.infty) :
    ∀ᶠ w : ℂ in 𝓝 z, σ (w : OnePoint ℂ) = ((affineRead σ w : ℂ) : OnePoint ℂ) :=
  (affineRead_sphere_local σ hz).choose_spec.2.1

theorem coe_affineRead (σ : SphereAutomorphism) {z : ℂ}
    (hz : σ (z : OnePoint ℂ) ≠ OnePoint.infty) :
    σ (z : OnePoint ℂ) = ((affineRead σ z : ℂ) : OnePoint ℂ) :=
  (eventually_coe_affineRead σ hz).self_of_nhds

theorem isOpen_finite_sphere (σ : SphereAutomorphism) :
    IsOpen {z : ℂ | σ (z : OnePoint ℂ) ≠ OnePoint.infty} :=
  isOpen_compl_singleton.preimage (σ.continuous.comp OnePoint.continuous_coe)

/-- The preimage of a set with unique derivatives under the affine read of a sphere
automorphism, cut down to open sets where the map and its inverse are finite, has unique
derivatives. -/
theorem uniqueDiffOn_preimage_affineRead (σ : SphereAutomorphism) {A W B : Set ℂ}
    (hA : UniqueDiffOn ℝ A) (hW : IsOpen W) (hWσ : ∀ w ∈ W, σ (w : OnePoint ℂ) ≠ OnePoint.infty)
    (hB : IsOpen B) (hBσ : ∀ z ∈ B, σ.symm (z : OnePoint ℂ) ≠ OnePoint.infty) :
    UniqueDiffOn ℝ {w | w ∈ W ∧ affineRead σ w ∈ A ∩ B} := by
  set ψ := affineRead σ
  set φ := affineRead σ.symm
  have hφc : ContinuousOn φ B := fun z hz ↦
    (contDiffAt_affineRead σ.symm (hBσ z hz)).continuousAt.continuousWithinAt
  have hset : {w | w ∈ W ∧ ψ w ∈ A ∩ B} = φ '' (A ∩ (B ∩ φ ⁻¹' W)) := by
    ext w
    constructor
    · rintro ⟨hw, hA', hB'⟩
      refine ⟨ψ w, ⟨hA', hB', ?_⟩, ?_⟩
      · have h1 : σ.symm ((ψ w : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
          rw [← coe_affineRead σ (hWσ w hw), Diffeomorph.symm_apply_apply]
        have h2 := coe_affineRead σ.symm (hBσ _ hB')
        rw [h1] at h2
        have h3 : φ (ψ w) = w := (OnePoint.coe_injective h2).symm
        show φ (ψ w) ∈ W
        rw [h3]
        exact hw
      · have h1 : σ.symm ((ψ w : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
          rw [← coe_affineRead σ (hWσ w hw), Diffeomorph.symm_apply_apply]
        have h2 := coe_affineRead σ.symm (hBσ _ hB')
        rw [h1] at h2
        exact (OnePoint.coe_injective h2).symm
    · rintro ⟨z, ⟨hzA, hzB, hzW⟩, rfl⟩
      refine ⟨hzW, ?_⟩
      have h1 : σ ((φ z : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) := by
        rw [← coe_affineRead σ.symm (hBσ z hzB), Diffeomorph.apply_symm_apply]
      have h2 := coe_affineRead σ (hWσ _ hzW)
      rw [h1] at h2
      rw [show ψ (φ z) = z from (OnePoint.coe_injective h2).symm]
      exact ⟨hzA, hzB⟩
  rw [hset]
  have hopen : IsOpen (B ∩ φ ⁻¹' W) := hφc.isOpen_inter_preimage hB hW
  refine (hA.inter hopen).image (f' := fun z ↦ fderiv ℝ φ z) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact ((contDiffAt_affineRead σ.symm (hBσ z hz.2.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  · -- `ψ ∘ φ = id` near `z`, so the derivative of `φ` is injective, hence surjective.
    have hzB := hz.2.1
    have hzW : φ z ∈ W := hz.2.2
    have hleft : (ψ ∘ φ) =ᶠ[𝓝 z] id := by
      filter_upwards [hB.mem_nhds hzB, (hφc.continuousAt (hB.mem_nhds hzB)).preimage_mem_nhds
        (hW.mem_nhds hzW)] with z' hz'B hz'W
      have h1 : σ ((φ z' : ℂ) : OnePoint ℂ) = (z' : OnePoint ℂ) := by
        rw [← coe_affineRead σ.symm (hBσ z' hz'B), Diffeomorph.apply_symm_apply]
      have h2 := coe_affineRead σ (hWσ _ hz'W)
      rw [h1] at h2
      exact (OnePoint.coe_injective h2).symm
    have hφd := ((contDiffAt_affineRead σ.symm (hBσ z hzB)).differentiableAt
      (by simp)).hasFDerivAt
    have hψd := ((contDiffAt_affineRead σ (hWσ _ hzW)).differentiableAt
      (by simp)).hasFDerivAt
    have hcomp := hψd.comp z hφd
    have hid := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hleft
    have heq := hcomp.unique hid
    have hinj : Function.Injective (fderiv ℝ φ z) := by
      intro p q hpq
      have := congrArg (fderiv ℝ ψ (φ z)) hpq
      have hp := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L p) heq
      have hq := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L q) heq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hp hq
      rw [← hp, ← hq]
      exact this
    have hsurj : Function.Surjective (fderiv ℝ φ z) :=
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ))).1 hinj
    exact hsurj.denseRange

/-! ### Strip-coordinate jets and the transfer -/

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth convergence in strip coordinates, uniformly on compact subsets of the closed strip:
values, and all derivatives within the closed strip in every target chart. -/
def StripJetConverges (F : ℕ → ℂ → M) (F₀ : ℂ → M) : Prop :=
  (∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip → TendstoUniformlyOn F F₀ atTop K) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip → ∀ y : M,
      (∀ z ∈ K, F₀ z ∈ (extChartAt I y).source) → ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ F m) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I y ∘ F₀) complexStrip) atTop K

/-- Strip coordinates of a point of the punctured disc, as a complex number. -/
def stripCoordC (d : PolygonDomain 1) (z : ℂ) : ℂ :=
  ((unaryStripCoordinate d z).1 : ℂ) + ((unaryStripCoordinate d z).2 : ℂ) * Complex.I

theorem stripCoordC_re (d : PolygonDomain 1) (z : ℂ) :
    (stripCoordC d z).re = (unaryStripCoordinate d z).1 := by simp [stripCoordC]

theorem stripCoordC_im (d : PolygonDomain 1) (z : ℂ) :
    (stripCoordC d z).im = (unaryStripCoordinate d z).2 := by simp [stripCoordC]

theorem stripCoordC_mem (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    stripCoordC d z ∈ complexStrip := by
  change (stripCoordC d z).im ∈ Icc (0 : ℝ) 1
  rw [stripCoordC_im]
  exact unaryStripCoordinate_mem d hz

theorem contDiffAt_stripCoordC (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (stripCoordC d) z := by
  have h := unaryStripCoordinate_contDiffAt d hz
  have h1 : ContDiffAt ℝ ∞ (fun z ↦ ((unaryStripCoordinate d z).1 : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.comp z h)
  have h2 : ContDiffAt ℝ ∞ (fun z ↦ ((unaryStripCoordinate d z).2 : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.comp z h)
  exact h1.add (h2.mul contDiffAt_const)

omit [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The level map in strip coordinates. -/
def levelStripMap (sol : ℂ → M) (d : PolygonDomain 1) (c : ℝ) (z : ℂ) : M :=
  sol (unaryFullStripChart d (z.re + c, z.im))

omit [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem levelStripMap_stripCoordC (sol : ℂ → M) (d d' : PolygonDomain 1) (c : ℝ) {z : ℂ}
    (hz : z ∈ d'.surface) :
    levelStripMap sol d c (stripCoordC d' z) = sol (affineRead (levelGauge d d' c) z) := by
  rw [levelStripMap, stripCoordC_re, stripCoordC_im, affineRead_levelGauge d d' c hz]

omit [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem levelStripMap_zero_stripCoordC (sol : ℂ → M) (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) : levelStripMap sol d 0 (stripCoordC d z) = sol z := by
  rw [levelStripMap, stripCoordC_re, stripCoordC_im, add_zero]
  exact congrArg sol (unaryStripChart_coordinate d hz)

omit [IsManifold I ∞ M] in
theorem contMDiffOn_levelStripMap {sol : ℂ → M} {d : PolygonDomain 1} (c : ℝ)
    (hsol : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ sol d.surface) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (levelStripMap sol d c) complexStrip := by
  have hlin : ContDiff ℝ ∞ (fun z : ℂ ↦ (z.re + c, z.im)) := by
    exact ((Complex.reCLM.contDiff.add contDiff_const).prodMk Complex.imCLM.contDiff)
  have hmaps : MapsTo (fun z : ℂ ↦ (z.re + c, z.im)) complexStrip closedStrip :=
    fun z hz ↦ hz
  have hchart : ContDiffOn ℝ ∞ (fun z : ℂ ↦ unaryFullStripChart d (z.re + c, z.im))
      complexStrip := (unaryFullStripChart_contDiffOn d).comp hlin.contDiffOn hmaps
  exact hsol.comp hchart.contMDiffOn
    (fun z hz ↦ (unaryFullStripChart_bijOn d).mapsTo (hmaps hz))

/-- **Strip coordinates to every sphere chart.** Smooth convergence of a level in translated
strip coordinates gives the literal all-chart clause of `ParametrizedConverges` for the explicit
level gauges. -/
theorem allChartMapConverges_of_stripJet (sol : ℕ → ℂ → M) (dseq : ℕ → PolygonDomain 1)
    (cs : ℕ → ℝ) (sol₀ : ℂ → M) (d' : PolygonDomain 1)
    (hsmooth : ∀ m, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (sol m) (dseq m).surface)
    (hsmooth₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ sol₀ d'.surface)
    (hjet : StripJetConverges (I := I) (fun m ↦ levelStripMap (sol m) (dseq m) (cs m))
      (levelStripMap sol₀ d' 0)) :
    NativeInterface.V2.AllChartMapConverges (I := I) (fun m w ↦ w.elim (sol m 0) (sol m))
      (fun w ↦ w.elim (sol₀ 0) sol₀) (fun m ↦ levelGauge (dseq m) d' (cs m))
      ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface) := by
  intro σ K hK hKS y hy k
  dsimp only
  set S : Set ℂ := {w | σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface}
  set F : ℕ → ℂ → M := fun m ↦ levelStripMap (sol m) (dseq m) (cs m) with hFdef
  set F₀ : ℂ → M := levelStripMap sol₀ d' 0 with hF₀def
  set ψ := affineRead σ
  set Ψ : ℂ → ℂ := fun w ↦ stripCoordC d' (ψ w)
  set W : Set ℂ := {w | σ (w : OnePoint ℂ) ≠ OnePoint.infty}
  have hWo : IsOpen W := isOpen_finite_sphere σ
  have hSW : ∀ w ∈ W, (w ∈ S ↔ ψ w ∈ d'.surface) := by
    intro w hw
    change σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface ↔ _
    rw [coe_affineRead σ hw]
    constructor
    · rintro ⟨z, hz, he⟩
      have hzψ : z = ψ w := OnePoint.coe_injective he
      rwa [← hzψ]
    · exact fun h ↦ ⟨_, h, rfl⟩
  have hKW : ∀ w ∈ K, w ∈ W := by
    intro w hw he
    obtain ⟨z, -, hz⟩ := hKS w hw
    exact OnePoint.coe_ne_infty z (hz.trans he)
  have hKψ : ∀ w ∈ K, ψ w ∈ d'.surface := fun w hw ↦ (hSW w (hKW w hw)).1 (hKS w hw)
  -- Smoothness of the strip maps.
  have hFs : ∀ m, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (F m) complexStrip := fun m ↦
    contMDiffOn_levelStripMap (cs m) (hsmooth m)
  have hF₀s : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F₀ complexStrip := contMDiffOn_levelStripMap 0 hsmooth₀
  -- Local uniform convergence at every point of `K`.
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
  intro U hU x0 hx0
  have hx0W := hKW x0 hx0
  set z0 := ψ x0
  have hz0 : z0 ∈ d'.surface := hKψ x0 hx0
  have hσz0 : σ.symm (z0 : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [← coe_affineRead σ hx0W, Diffeomorph.symm_apply_apply]
    exact OnePoint.coe_ne_infty x0
  set p0 := stripCoordC d' z0
  have hp0 : p0 ∈ complexStrip := stripCoordC_mem d' hz0
  have hF₀p0 : F₀ p0 ∈ (extChartAt I y).source := by
    have h := hy x0 hx0
    rw [coe_affineRead σ hx0W] at h
    change F₀ (stripCoordC d' z0) ∈ _
    rw [hF₀def, levelStripMap_zero_stripCoordC sol₀ d' hz0]
    exact h
  -- A closed strip ball on which the limit stays in the chart.
  obtain ⟨ε, hε, hεsrc⟩ : ∃ ε > 0, ∀ p ∈ complexStrip ∩ ball p0 ε,
      F₀ p ∈ (extChartAt I y).source := by
    have hcont : ContinuousWithinAt F₀ complexStrip p0 :=
      (hF₀s.continuousOn p0 hp0)
    have hev := hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source y).mem_nhds hF₀p0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    exact ⟨ε, hε, fun p hp ↦ hball ⟨hp.2, hp.1⟩⟩
  set ρ' := ε / 2
  have hρ' : 0 < ρ' := half_pos hε
  set L := complexStrip ∩ closedBall p0 ρ'
  have hLc : IsCompact L := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hLsrc : ∀ p ∈ L, F₀ p ∈ (extChartAt I y).source := fun p hp ↦
    hεsrc p ⟨hp.1, closedBall_subset_ball (half_lt_self hε) hp.2⟩
  obtain ⟨δ, hδ, hthick⟩ := (hLc.image_of_continuousOn
      (hF₀s.continuousOn.mono inter_subset_left)).exists_thickening_subset_open
    (isOpen_extChartAt_source y) (by rintro _ ⟨p, hp, rfl⟩; exact hLsrc p hp)
  have hevsrc : ∀ᶠ m in atTop, ∀ p ∈ L, F m p ∈ (extChartAt I y).source := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hjet.1 L hLc inter_subset_left) δ hδ]
      with m hm p hp
    exact hthick (Metric.mem_thickening_iff.2 ⟨F₀ p, mem_image_of_mem _ hp, by
      rw [dist_comm]; exact hm p hp⟩)
  set t := complexStrip ∩ ball p0 ρ'
  have htL : t ⊆ L := fun p hp ↦ ⟨hp.1, ball_subset_closedBall hp.2⟩
  -- The source side.
  obtain ⟨ε₂, hε₂, hε₂b⟩ : ∃ ε₂ > 0, ball z0 ε₂ ⊆ stripCoordC d' ⁻¹' ball p0 ρ' := by
    have hc := (contDiffAt_stripCoordC d' hz0).continuousAt
    exact Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (ball_mem_nhds p0 hρ'))
  set B := {z : ℂ | σ.symm (z : OnePoint ℂ) ≠ OnePoint.infty} ∩ ball z0 ε₂
  have hBo : IsOpen B := (isOpen_finite_sphere σ.symm).inter isOpen_ball
  set s := {w | w ∈ W ∧ ψ w ∈ d'.surface ∩ B}
  have hsU : UniqueDiffOn ℝ s :=
    uniqueDiffOn_preimage_affineRead σ d'.uniqueDiffOn_surface hWo (fun w hw ↦ hw) hBo
      (fun z hz ↦ hz.1)
  have hψc : ContinuousOn ψ W := fun w hw ↦
    (contDiffAt_affineRead σ hw).continuousAt.continuousWithinAt
  set O := W ∩ ψ ⁻¹' B
  have hOo : IsOpen O := hψc.isOpen_inter_preimage hWo hBo
  have hx0O : x0 ∈ O := ⟨hx0W, hσz0, mem_ball_self hε₂⟩
  have hsSO : s = S ∩ O := by
    ext w
    constructor
    · rintro ⟨hw, hws, hwB⟩
      exact ⟨(hSW w hw).2 hws, hw, hwB⟩
    · rintro ⟨hwS, hw, hwB⟩
      exact ⟨hw, (hSW w hw).1 hwS, hwB⟩
  have hst : MapsTo Ψ s t := fun w hw ↦
    ⟨stripCoordC_mem d' hw.2.1, hε₂b hw.2.2.2⟩
  have hΨs : ContDiffOn ℝ ∞ Ψ s := fun w hw ↦
    ((contDiffAt_stripCoordC d' hw.2.1).comp w (contDiffAt_affineRead σ hw.1)).contDiffWithinAt
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hOo x0 hx0O
  set K0 := K ∩ closedBall x0 (ρ / 2)
  have hK0 : IsCompact K0 := hK.inter_right isClosed_closedBall
  have hK0s : K0 ⊆ s := by
    intro w hw
    have hwO : w ∈ O := hρO (closedBall_subset_ball (half_lt_self hρ) hw.2)
    exact ⟨hwO.1, hKψ w hw.1, hwO.2⟩
  -- Transport of the jets.
  have hconv : ∀ i, TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ i (extChartAt I y ∘ F m) t)
      (iteratedFDerivWithin ℝ i (extChartAt I y ∘ F₀) t) atTop (Ψ '' K0) := by
    intro i
    have hΨK0 : IsCompact (Ψ '' K0) := hK0.image_of_continuousOn
      (hΨs.continuousOn.mono hK0s)
    have hΨt : Ψ '' K0 ⊆ t := image_subset_iff.2 fun w hw ↦ hst (hK0s hw)
    have h := hjet.2 (Ψ '' K0) hΨK0 (fun p hp ↦ (hΨt hp).1) y
      (fun p hp ↦ hLsrc p (htL (hΨt hp))) i
    have heq : ∀ (G : ℂ → E) (p : ℂ), p ∈ Ψ '' K0 →
        iteratedFDerivWithin ℝ i G t p = iteratedFDerivWithin ℝ i G complexStrip p :=
      fun G p hp ↦ iteratedFDerivWithin_inter_open isOpen_ball (hΨt hp).2
    exact (h.congr (Eventually.of_forall fun m p hp ↦ (heq _ p hp).symm)).congr_right
      fun p hp ↦ (heq _ p hp).symm
  have hsmoothm : ∀ m, (∀ p ∈ L, F m p ∈ (extChartAt I y).source) →
      ContDiffOn ℝ ∞ (extChartAt I y ∘ F m) t := by
    intro m hm
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ F m) t :=
      (contMDiffOn_extChartAt (x := y)).comp ((hFs m).mono inter_subset_left)
        (fun p hp ↦ by rw [← extChartAt_source (I := I)]; exact hm p (htL hp))
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hsmooth0 : ContDiffOn ℝ ∞ (extChartAt I y ∘ F₀) t := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (extChartAt I y ∘ F₀) t :=
      (contMDiffOn_extChartAt (x := y)).comp (hF₀s.mono inter_subset_left)
        (fun p hp ↦ by rw [← extChartAt_source (I := I)]; exact hLsrc p (htL hp))
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hmain := tendstoUniformlyOn_iteratedFDerivWithin_comp hK0 hK0s hsU
    (uniqueDiffOn_complexStrip.inter isOpen_ball) hst hΨs
    (hevsrc.mono fun m hm ↦ hsmoothm m hm) hsmooth0 hconv k
  refine ⟨K0, inter_mem_nhdsWithin K (closedBall_mem_nhds x0 (half_pos hρ)), ?_⟩
  filter_upwards [hmain U hU] with m hm w hw
  have hws := hK0s hw
  have hwO : w ∈ O := ⟨hws.1, hws.2.2⟩
  have hσw : σ (w : OnePoint ℂ) = ((ψ w : ℂ) : OnePoint ℂ) := coe_affineRead σ hws.1
  have hSs : ∀ G : ℂ → E, iteratedFDerivWithin ℝ k G S w = iteratedFDerivWithin ℝ k G s w :=
    fun G ↦ by rw [hsSO, iteratedFDerivWithin_inter_open hOo hwO]
  convert hm w hw using 2
  · rw [hSs]
    refine iteratedFDerivWithin_congr (fun w' hw' ↦ ?_) hws k
    have h1 : σ (w' : OnePoint ℂ) = ((ψ w' : ℂ) : OnePoint ℂ) := coe_affineRead σ hw'.1
    simp only [Function.comp_apply]
    rw [h1]
    change extChartAt I y (sol₀ (ψ w')) = extChartAt I y (F₀ (stripCoordC d' (ψ w')))
    rw [hF₀def, levelStripMap_zero_stripCoordC sol₀ d' hw'.2.1]
  · rw [hSs]
    refine iteratedFDerivWithin_congr (fun w' hw' ↦ ?_) hws k
    have h1 : σ (w' : OnePoint ℂ) = ((ψ w' : ℂ) : OnePoint ℂ) := coe_affineRead σ hw'.1
    simp only [Function.comp_apply]
    rw [h1, ← coe_affineRead_levelGauge (dseq m) d' (cs m) hw'.2.1]
    change extChartAt I y (sol m (affineRead (levelGauge (dseq m) d' (cs m)) (ψ w'))) =
      extChartAt I y (F m (stripCoordC d' (ψ w')))
    rw [hFdef]
    exact congrArg (extChartAt I y)
      (levelStripMap_stripCoordC (sol m) (dseq m) d' (cs m) hw'.2.1).symm

end JainFirst.Unconditional.Extraction
