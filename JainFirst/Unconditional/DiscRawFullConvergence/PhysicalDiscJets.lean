module

public import JainFirst.Unconditional.DiscVertexMapClauses.Main

/-!
# Read the original physical disc rescalings as native disc-vertex jets

This file is the witness-free entry point needed by
`collar-coverage--disc-raw-full-convergence`. The sequence is the supplied
sequence of configurations; there is no extraction or reindexing. Its scale
is the supplied physical scale. The native boundary window has width
`Real.pi * ε`, as required by `solution_boundaryWindow_eq`.

The hypotheses concern the literal physical rescaled maps in the closed
upper half-plane: values, chart derivatives, and the smoothness already
present for the actual recovered maps and the original holomorphic disc.
The native all-chart map clause and smooth clause are conclusions.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData JainFirst.Unconditional.DiscVertexMapClauses
  JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Literal physical jets on the closed upper half-plane. No native
convergence clause, source automorphism, subsequence, or building occurs
in this record. -/
structure PhysicalDiscJets (F : ℕ → ℂ → M) (f : ℂ → M) : Prop where
  limit_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f boundaryHalfPlane
  eventual_smooth : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
    ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (F n) K
  values : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
    TendstoUniformlyOn F f atTop K
  chart_jets : ∀ (y : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ F n) boundaryHalfPlane)
    (iteratedFDerivWithin ℝ k (extChartAt I y ∘ f) boundaryHalfPlane) atTop
    (boundaryHalfPlane ∩ f ⁻¹' (extChartAt I y).source)

/-- Uniform convergence on a compact set keeps the values in every open
neighbourhood of the compact limit image. This derives the chart-landing
condition used by the moving-coordinate theorem from the physical values. -/
theorem eventually_mapsTo_of_uniform_values {F : ℕ → ℂ → M} {f : ℂ → M}
    {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hconv : TendstoUniformlyOn F f atTop K) {U : Set M} (hU : IsOpen U)
    (hKU : MapsTo f K U) : ∀ᶠ n in atTop, MapsTo (F n) K U := by
  have hcK : IsCompact (f '' K) := hK.image_of_continuousOn hf
  obtain ⟨δ, hδ, hthick⟩ := hcK.exists_thickening_subset_open hU (by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU hx)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with n hn x hx
  exact hthick (Metric.mem_thickening_iff.2
    ⟨f x, mem_image_of_mem _ hx, by rw [dist_comm]; exact hn x hx⟩)

/-- Physical jets imply the native all-chart map clause for exactly the
same sequence. The center and physical scale occur unchanged on the right
of the actual readback identity; the factor π occurs only in the native
window coordinate. The original disc map is fixed by `hlimit`. -/
theorem allChartMapConverges_of_physicalDiscJets
    (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (c ε : ℕ → ℝ) (center : ℕ → ℂ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hcenter : ∀ n, (center n).im = t₀)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (f : ℂ → M)
    (hphysical : PhysicalDiscJets (I := I)
      (fun n ζ ↦
        ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift
          (c n)).complexMap
            (center n - ((2 * t₀ - 1 : ℝ) : ℂ) * (ε n : ℂ) * ζ)) f)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hlimit : ∀ z ∈ closedDisc \ {1}, δ.val.toFun z = f (discToUpper z))
    (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u n).val.2.solution.toFun 0) (u n).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u n).val.1 (c n + (center n).re)
        ((2 * t₀ - 1 : ℝ) : ℂ) (Real.pi * ε n))
      (buildingLocus D J bb v) := by
  have hκ : (((2 * t₀ - 1 : ℝ)) : ℂ).im = 0 := Complex.ofReal_im _
  set Λ := smoothBuildingLocus D J bb v with hΛdef
  have hΛ : Λ ⊆ closedDisc \ {1} := smoothBuildingLocus_disc_subset hv hflag
  have hΛu : UniqueDiffOn ℝ Λ := uniqueDiffOn_smoothBuildingLocus_disc hv
  have hbl : buildingLocus D J bb v = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ := by
    have hpre : Λ = (fun z : ℂ ↦ (z : OnePoint ℂ)) ⁻¹' buildingLocus D J bb v :=
      Set.ext fun _ ↦ Iff.rfl
    rw [hpre, image_preimage_eq_of_subset]
    intro p hp
    have h := hp.1
    rw [hv] at h
    obtain ⟨z, -, rfl⟩ := h
    exact ⟨z, rfl⟩
  have hmapv : ∀ z ∈ Λ, (bb.val.component v).map D J (z : OnePoint ℂ) =
      f (discToUpper z) := by
    intro z hz
    rw [hv]
    exact hlimit z (hΛ hz)
  set Fn : ℕ → ℂ → M := fun n ζ ↦
    ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift
      (c n)).complexMap (center n - ((2 * t₀ - 1 : ℝ) : ℂ) * (ε n : ℂ) * ζ) with hFndef
  have hC0 : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane → ∀ U : Set M, IsOpen U →
      MapsTo f K U → ∀ᶠ n in atTop, MapsTo (Fn n) K U := by
    intro K hK hKH U hU hKU
    exact eventually_mapsTo_of_uniform_values hK
      (hphysical.limit_smooth.continuousOn.mono hKH) (hphysical.values K hK hKH) hU hKU
  intro ρ K hK hKΛ y hy k
  dsimp only
  rw [hbl] at hKΛ ⊢
  have hρΛ : ∀ x : ℂ, ρ (x : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Λ →
      ∃ z ∈ Λ, ρ (x : OnePoint ℂ) = (z : OnePoint ℂ) ∧ affineRead ρ x = z := by
    rintro x ⟨z, hz, hzx⟩
    have hW : ρ (x : OnePoint ℂ) ≠ OnePoint.infty := by
      rw [← hzx]
      exact OnePoint.coe_ne_infty z
    exact ⟨z, hz, hzx.symm, OnePoint.coe_injective ((coe_affineRead ρ hW).symm.trans hzx.symm)⟩
  refine tendstoUniformlyOn_discRead_core Fn f ε hε0 hκ hphysical.limit_smooth
    hphysical.eventual_smooth hC0 hphysical.chart_jets hΛ hΛu ρ hK hKΛ y
    (fun x hx ↦ ?_) _ _ (fun R ↦ ?_) (fun x hx ↦ ?_) k
  · obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x (hKΛ x hx)
    have h := hy x hx
    rw [hρz, hmapv z hz] at h
    rw [hψz]
    exact h
  · have hsmall : ∀ᶠ n in atTop, Real.pi * ε n * R < 1 := by
      have ht : Tendsto (fun n ↦ Real.pi * ε n * R) atTop (𝓝 0) := by
        simpa using (hε0.const_mul Real.pi).mul_const R
      exact ht.eventually (gt_mem_nhds one_pos)
    filter_upwards [hsmall] with n hn x hx hR
    obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x hx
    rw [hψz] at hR ⊢
    have hsm : Real.pi * ε n * ‖discToUpper z‖ < 1 :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hR.le (mul_nonneg Real.pi_pos.le (hε n).le)) hn
    rw [hρz, solution_boundaryWindow_eq D a b hData input output (u n) (c n)
      (center n) ht₀ (hcenter n) (hε n) (hΛ hz).1 (hΛ hz).2 hsm]
  · obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x hx
    rw [hρz, hψz, hmapv z hz]

end JainFirst.Unconditional.DiscRawFullConvergence
