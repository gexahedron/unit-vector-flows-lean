module

public import JainFirst.Unconditional.PuncturedLevels.Jets
public import JainFirst.Unconditional.Extraction.StripChainConvergence
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.StripCompactnessRescaling
import all JainFirst.NativeInterface.V2.Boundary

/-!
# B and C. The map and smooth clauses on a punctured locus

* `allChart_off_core`: the punctured version of `Extraction.allChartMapConverges_of_stripJet`
  (`Extraction/LevelChartConvergence.lean:250`). The proof is the same local argument (near each
  point the sphere chart is a Möbius map, the preimage of the punctured disc has unique derivatives,
  `tendstoUniformlyOn_iteratedFDerivWithin_comp` transports the jets); the only change is that the
  closed strip ball around the strip coordinate `p0` of a point of `K` is taken so small that it also
  misses `Z` (possible because `p0 ∉ Z` and `Z` is closed). This is where the original proof used
  that compact sets of the whole closed strip are admissible (`hjet.1 L`, `hjet.2 (Ψ '' K0)`); a point
  of `Z` on a boundary line changes nothing, since all balls are taken in the closed strip.
* `puncturedMapClause`: `PuncturedMapClause` (B, general locus `Λ`), from the core by the locality
  of derivatives within `{w | σ w ∈ Λ}` (relatively open `Λ`).
* `isOpen_nodeFree`, `buildingLocus_relOpen`: the locus `buildingLocus` of a main vertex is its source
  minus finitely many node flags, hence relatively open in the source.
* `stripCoord_avoid_iff`, `notMem_buildingLocus_iff`, `stripCoord_avoid_buildingLocus_iff`: the
  hypothesis relating `Z` to the vertex ("every point of `buildingLocus` has strip coordinate outside
  `Z`") holds iff every point of `Z` in the closed strip is the strip position of a node flag of the
  vertex.
* `puncturedVertexMapClause`: `PuncturedVertexMapClause` (B at a building vertex).
* `smoothClauseAt_of_allChart`: the punctured version of `affine_of_allChartMapConverges`
  (`Extraction/StripChainConvergence.lean:68`): at a main vertex the map clause on `buildingLocus`
  gives the smooth clause within `smoothBuildingLocus = coe ⁻¹' buildingLocus`.
* `puncturedVertexSmoothClause`: `PuncturedVertexSmoothClause` (C).
* `smoothClauseAt_of_parametrizedConverges`, `mapClause_of_parametrizedConverges`: the two clause
  shapes are literally the clauses of `ParametrizedConverges`.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.PuncturedLevels

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Core (punctured transfer to a sphere chart).** Punctured strip jets give the all-chart clause on
the full source `coe '' d'.surface` at every compact set `K` whose points have strip coordinate
outside `Z`. -/
theorem allChart_off_core (sol : ℕ → ℂ → M) (dseq : ℕ → PolygonDomain 1)
    (cs : ℕ → ℝ) (sol₀ : ℂ → M) (d' : PolygonDomain 1) (Z : Finset ℂ)
    (hsmooth : ∀ m, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (sol m) (dseq m).surface)
    (hsmooth₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ sol₀ d'.surface)
    (hjet : StripJetConvergesOff (I := I) Z (fun m ↦ levelStripMap (sol m) (dseq m) (cs m))
      (levelStripMap sol₀ d' 0))
    (σ : SphereAutomorphism) (K : Set ℂ) (hK : IsCompact K)
    (hKS : ∀ w ∈ K, σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface)
    (hKZ : ∀ w ∈ K, stripCoordC d' (affineRead σ w) ∉ (Z : Set ℂ))
    (y : M) (hy : ∀ w ∈ K, (σ (w : OnePoint ℂ)).elim (sol₀ 0) sol₀ ∈ (extChartAt I y).source)
    (k : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y
          ((levelGauge (dseq m) d' (cs m) (σ (w : OnePoint ℂ))).elim (sol m 0) (sol m)))
        {w : ℂ | σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface})
      (iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y ((σ (w : OnePoint ℂ)).elim (sol₀ 0) sol₀))
        {w : ℂ | σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface}) atTop K := by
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
  -- Smoothness of the strip maps (on the whole closed strip: the maps are actual solutions).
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
  have hp0Z : p0 ∉ (Z : Set ℂ) := hKZ x0 hx0
  have hF₀p0 : F₀ p0 ∈ (extChartAt I y).source := by
    have h := hy x0 hx0
    rw [coe_affineRead σ hx0W] at h
    change F₀ (stripCoordC d' z0) ∈ _
    rw [hF₀def, levelStripMap_zero_stripCoordC sol₀ d' hz0]
    exact h
  -- A closed strip ball on which the limit stays in the chart and which misses `Z`.
  obtain ⟨ε, hε, hεsrc⟩ : ∃ ε > 0, ∀ p ∈ complexStrip ∩ ball p0 ε,
      F₀ p ∈ (extChartAt I y).source ∧ p ∉ (Z : Set ℂ) := by
    have hcont : ContinuousWithinAt F₀ complexStrip p0 :=
      (hF₀s.continuousOn p0 hp0)
    have hev := hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source y).mem_nhds hF₀p0)
    have hevZ : (Z : Set ℂ)ᶜ ∈ 𝓝[complexStrip] p0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_compl_finset Z).mem_nhds hp0Z)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hev hevZ)
    exact ⟨ε, hε, fun p hp ↦ hball ⟨hp.2, hp.1⟩⟩
  set ρ' := ε / 2
  have hρ' : 0 < ρ' := half_pos hε
  set L := complexStrip ∩ closedBall p0 ρ'
  have hLc : IsCompact L := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hLε : ∀ p ∈ L, p ∈ complexStrip ∩ ball p0 ε := fun p hp ↦
    ⟨hp.1, closedBall_subset_ball (half_lt_self hε) hp.2⟩
  have hLsrc : ∀ p ∈ L, F₀ p ∈ (extChartAt I y).source := fun p hp ↦ (hεsrc p (hLε p hp)).1
  have hLZ : L ⊆ complexStrip \ (Z : Set ℂ) := fun p hp ↦ ⟨hp.1, (hεsrc p (hLε p hp)).2⟩
  obtain ⟨δ, hδ, hthick⟩ := (hLc.image_of_continuousOn
      (hF₀s.continuousOn.mono inter_subset_left)).exists_thickening_subset_open
    (isOpen_extChartAt_source y) (by rintro _ ⟨p, hp, rfl⟩; exact hLsrc p hp)
  have hevsrc : ∀ᶠ m in atTop, ∀ p ∈ L, F m p ∈ (extChartAt I y).source := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hjet.1 L hLc hLZ) δ hδ]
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
    have h := hjet.2 (Ψ '' K0) hΨK0 (fun p hp ↦ hLZ (htL (hΨt hp))) y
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

/-- **B (general locus).** Punctured strip jets give the map clause on every relatively open locus of
the limit level whose points have strip coordinate outside `Z`. -/
theorem puncturedMapClause : PuncturedMapClause (M := M) I := by
  intro sol dseq cs sol₀ d' Z Λ hsmooth hsmooth₀ hΛ hΛU hΛZ hjet σ K hK hKΛ y hy k
  dsimp only
  have hKS : ∀ w ∈ K, σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface :=
    fun w hw ↦ hΛ (hKΛ w hw)
  have hKZ : ∀ w ∈ K, stripCoordC d' (affineRead σ w) ∉ (Z : Set ℂ) := by
    intro w hw
    obtain ⟨q, hq, hqe⟩ := hKS w hw
    have hW : σ (w : OnePoint ℂ) ≠ OnePoint.infty := by
      rw [← hqe]
      exact OnePoint.coe_ne_infty q
    have hqa : q = affineRead σ w := OnePoint.coe_injective (hqe.trans (coe_affineRead σ hW))
    rw [← hqa]
    refine hΛZ q hq ?_
    rw [show (q : OnePoint ℂ) = σ (w : OnePoint ℂ) from hqe]
    exact hKΛ w hw
  have hcore := allChart_off_core sol dseq cs sol₀ d' Z hsmooth hsmooth₀ hjet σ K hK hKS hKZ y hy k
  have hSS : ∀ w ∈ K, {w : ℂ | σ (w : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface}
      =ᶠ[𝓝 w] {w : ℂ | σ (w : OnePoint ℂ) ∈ Λ} := by
    intro w hw
    obtain ⟨U, hU, hUΛ⟩ := hΛU _ (hKΛ w hw)
    have hc : Continuous fun w : ℂ ↦ σ (w : OnePoint ℂ) :=
      σ.continuous.comp OnePoint.continuous_coe
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds hU] with w' hw'
    exact ⟨fun h ↦ hUΛ ⟨h, hw'⟩, fun h ↦ hΛ h⟩
  refine (hcore.congr (Eventually.of_forall fun m w hw ↦ ?_)).congr_right fun w hw ↦ ?_
  · exact iteratedFDerivWithin_congr_set (hSS w hw) k
  · exact iteratedFDerivWithin_congr_set (hSS w hw) k

end General

/-- The correspondence hypothesis read in the limit domain: the points of a locus `Λ` have strip
coordinate outside `Z` iff, for every `p ∈ Z` in the closed strip, the point of `d'` at the strip
position `p` lies outside `Λ`. -/
theorem stripCoord_avoid_iff (d' : PolygonDomain 1) (Z : Finset ℂ) (Λ : Set (OnePoint ℂ)) :
    (∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ Λ → stripCoordC d' q ∉ (Z : Set ℂ)) ↔
      ∀ p ∈ (Z : Set ℂ), p ∈ complexStrip →
        ((unaryFullStripChart d' (p.re, p.im) : ℂ) : OnePoint ℂ) ∉ Λ := by
  constructor
  · intro h p hpZ hpS hΛ
    have hmem : (p.re, p.im) ∈ JainFirst.Floer.closedStrip := hpS
    have hq : unaryFullStripChart d' (p.re, p.im) ∈ d'.surface :=
      (unaryFullStripChart_bijOn d').mapsTo hmem
    refine h _ hq hΛ ?_
    have hp : stripCoordC d' (unaryFullStripChart d' (p.re, p.im)) = p := by
      apply Complex.ext
      · rw [stripCoordC_re, unaryStripCoordinate_chart d' hmem]
      · rw [stripCoordC_im, unaryStripCoordinate_chart d' hmem]
    rw [hp]
    exact hpZ
  · intro h q hq hΛ hZ
    refine h _ hZ (stripCoordC_mem d' hq) ?_
    have hq' : unaryFullStripChart d' ((stripCoordC d' q).re, (stripCoordC d' q).im) = q := by
      rw [stripCoordC_re, stripCoordC_im]
      exact unaryStripChart_coordinate d' hq
    rw [hq']
    exact hΛ

section Vertex

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- The points of a component that are not node flags of the vertex form an open set: each edge
removes at most its two flags. -/
theorem isOpen_nodeFree (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1)) :
    IsOpen {q : OnePoint ℂ | ∀ e p p', bb.val.link e = .node p p' →
      (bb.val.parent e = vtx → q ≠ p) ∧ (e.succ = vtx → q ≠ p')} := by
  have hset : {q : OnePoint ℂ | ∀ e p p', bb.val.link e = .node p p' →
      (bb.val.parent e = vtx → q ≠ p) ∧ (e.succ = vtx → q ≠ p')} =
      ⋂ e, {q : OnePoint ℂ | ∀ p p', bb.val.link e = .node p p' →
        (bb.val.parent e = vtx → q ≠ p) ∧ (e.succ = vtx → q ≠ p')} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  refine isOpen_iInter_of_finite fun e ↦ ?_
  rw [← isClosed_compl_iff]
  apply Set.Finite.isClosed
  cases hl : bb.val.link e with
  | node p₀ p₀' =>
    refine (Set.toFinite ({p₀, p₀'} : Set (OnePoint ℂ))).subset fun q hq ↦ ?_
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hq fun p p' he ↦ by
      cases he
      exact ⟨fun _ ↦ hnot.1, fun _ ↦ hnot.2⟩
  | breaking i j =>
    exact Set.finite_empty.subset fun q hq ↦ (hq fun p p' he ↦ by cases he).elim

/-- The smooth locus is the affine preimage of the building locus. -/
theorem smoothBuildingLocus_eq_preimage (bb : ParametrizedBuilding D J)
    (vtx : Fin (bb.val.edges + 1)) :
    smoothBuildingLocus D J bb vtx =
      (fun z : ℂ ↦ (z : OnePoint ℂ)) ⁻¹' buildingLocus D J bb vtx :=
  Set.ext fun _ ↦ Iff.rfl

variable {D J}

/-- The building locus of a main vertex lies in the image of its punctured disc. -/
theorem buildingLocus_subset_main {bb : ParametrizedBuilding D J} {vtx : Fin (bb.val.edges + 1)}
    {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) :
    buildingLocus D J bb vtx ⊆ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface := by
  intro q hq
  have h := hq.1
  rw [hv] at h
  exact h

/-- The smooth locus of a main vertex lies in its punctured disc. -/
theorem smoothBuildingLocus_subset_main {bb : ParametrizedBuilding D J}
    {vtx : Fin (bb.val.edges + 1)} {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) :
    smoothBuildingLocus D J bb vtx ⊆ d'.surface := by
  intro q hq
  obtain ⟨q', hq', he⟩ := buildingLocus_subset_main hv hq
  rwa [← OnePoint.coe_injective he]

/-- The building locus of a main vertex is relatively open in its source. -/
theorem buildingLocus_relOpen {bb : ParametrizedBuilding D J} {vtx : Fin (bb.val.edges + 1)}
    {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) :
    ∀ p ∈ buildingLocus D J bb vtx, ∃ U ∈ 𝓝 p,
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface ∩ U ⊆ buildingLocus D J bb vtx := by
  intro p hp
  refine ⟨_, (isOpen_nodeFree D J bb vtx).mem_nhds hp.2, fun q hq ↦ ⟨?_, hq.2⟩⟩
  have h : q ∈ (BuildingComponent.main n X' x' z' d' w : BuildingComponent D J).source D J :=
    hq.1
  rw [← hv] at h
  exact h

/-- The map of a main vertex is its actual solution on the affine chart. -/
theorem component_map_main {bb : ParametrizedBuilding D J} {vtx : Fin (bb.val.edges + 1)}
    {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) :
    (bb.val.component vtx).map D J = fun q ↦ q.elim (w.solution.toFun 0) w.solution.toFun := by
  rw [hv]
  rfl

/-- A point of the punctured disc of a main vertex is missing from `buildingLocus` exactly when it is a
node flag of that vertex. -/
theorem notMem_buildingLocus_iff {bb : ParametrizedBuilding D J} {vtx : Fin (bb.val.edges + 1)}
    {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) {q : ℂ} (hq : q ∈ d'.surface) :
    (q : OnePoint ℂ) ∉ buildingLocus D J bb vtx ↔
      ∃ e p p', bb.val.link e = .node p p' ∧
        ((bb.val.parent e = vtx ∧ (q : OnePoint ℂ) = p) ∨ (e.succ = vtx ∧ (q : OnePoint ℂ) = p')) := by
  have hsrc : (q : OnePoint ℂ) ∈ (bb.val.component vtx).source D J := by
    have h : (q : OnePoint ℂ) ∈
        (BuildingComponent.main n X' x' z' d' w : BuildingComponent D J).source D J :=
      ⟨q, hq, rfl⟩
    rw [← hv] at h
    exact h
  constructor
  · intro h
    refine Classical.byContradiction fun hne ↦ h ⟨hsrc, fun e p p' hl ↦
      ⟨fun he hqp ↦ hne ⟨e, p, p', hl, Or.inl ⟨he, hqp⟩⟩,
        fun he hqp ↦ hne ⟨e, p, p', hl, Or.inr ⟨he, hqp⟩⟩⟩⟩
  · rintro ⟨e, p, p', hl, h | h⟩ hmem
    · exact (hmem.2 e p p' hl).1 h.1 h.2
    · exact (hmem.2 e p p' hl).2 h.1 h.2

/-- **The correspondence between `Z` and the node flags.** At a principal vertex
`.main 1 X' x' z' d' w`, the hypothesis of B, C and D ("every point of `buildingLocus` has strip
coordinate outside `Z`") holds iff every point `p` of `Z` in the closed strip is the strip position of a
node flag of the vertex. -/
theorem stripCoord_avoid_buildingLocus_iff {bb : ParametrizedBuilding D J}
    {vtx : Fin (bb.val.edges + 1)} {X' : Fin 2 → O}
    {x' : ∀ i : Fin 1, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last 1))} {d' : PolygonDomain 1}
    {w : FilledPolygon (D.expand 1 X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main 1 X' x' z' d' w) (Z : Finset ℂ) :
    (∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ buildingLocus D J bb vtx →
        stripCoordC d' q ∉ (Z : Set ℂ)) ↔
      ∀ p ∈ (Z : Set ℂ), p ∈ complexStrip →
        ∃ e p₁ p₂, bb.val.link e = .node p₁ p₂ ∧
          ((bb.val.parent e = vtx ∧
              ((unaryFullStripChart d' (p.re, p.im) : ℂ) : OnePoint ℂ) = p₁) ∨
            (e.succ = vtx ∧ ((unaryFullStripChart d' (p.re, p.im) : ℂ) : OnePoint ℂ) = p₂)) := by
  rw [stripCoord_avoid_iff]
  refine forall₂_congr fun p _ ↦ forall_congr' fun hpS ↦ ?_
  have hmem : (p.re, p.im) ∈ JainFirst.Floer.closedStrip := hpS
  exact notMem_buildingLocus_iff hv ((unaryFullStripChart_bijOn d').mapsTo hmem)

/-- **B (vertex).** -/
theorem puncturedVertexMapClause : PuncturedVertexMapClause (M := M) I := by
  intro O form L D J X x z u bb vtx X' x' z' d' w hv c Z hZ hjet
  rw [component_map_main hv]
  exact puncturedMapClause (fun m ↦ (u m).val.2.solution.toFun) (fun m ↦ (u m).val.1) c
    w.solution.toFun d' Z (buildingLocus D J bb vtx) (fun m ↦ (u m).val.2.solution.smooth)
    w.solution.smooth (buildingLocus_subset_main hv) (buildingLocus_relOpen hv) hZ hjet

/-- **Punctured affine clause.** At a main vertex, the map clause on `buildingLocus` gives the smooth
clause within `smoothBuildingLocus`, for any gauges that send the smooth locus to finite points. -/
theorem smoothClauseAt_of_allChart {bb : ParametrizedBuilding D J}
    {vtx : Fin (bb.val.edges + 1)} {n : ℕ} {X' : Fin (n + 1) → O}
    {x' : ∀ i : Fin n, D.Generators (X' i.castSucc) (X' i.succ)}
    {z' : D.Generators (X' 0) (X' (Fin.last n))} {d' : PolygonDomain n}
    {w : FilledPolygon (D.expand n X' d') (L ∘ FloerGeometry.sideLabels X') (D.endPaths X' x' z')}
    (hv : bb.val.component vtx = .main n X' x' z' d' w) (f : ℕ → ℂ → M)
    (r : ℕ → SphereAutomorphism)
    (hr : ∀ m, ∀ z ∈ smoothBuildingLocus D J bb vtx,
      r m (z : OnePoint ℂ) = ((affineRead (r m) z : ℂ) : OnePoint ℂ))
    (h : AllChartMapConverges (I := I) (fun m q ↦ q.elim (f m 0) (f m))
      ((bb.val.component vtx).map D J) r (buildingLocus D J bb vtx)) :
    SmoothClauseAt D J bb vtx f r := by
  intro K hK hKS _ y hy k
  have himg : buildingLocus D J bb vtx =
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' smoothBuildingLocus D J bb vtx := by
    rw [smoothBuildingLocus_eq_preimage, image_preimage_eq_of_subset]
    exact (buildingLocus_subset_main hv).trans (image_subset_range _ _)
  rw [component_map_main hv] at h hy ⊢
  rw [himg] at h
  exact affine_of_allChartMapConverges (f := f) (g := w.solution.toFun) hr h K hK hKS y hy k

/-- **C (vertex).** -/
theorem puncturedVertexSmoothClause : PuncturedVertexSmoothClause (M := M) I := by
  intro O form L D J X x z u bb vtx X' x' z' d' w hv c Z hZ hjet
  exact smoothClauseAt_of_allChart hv _ _
    (fun m q hq ↦ levelGauge_coe_eq_affineRead _ _ _ (smoothBuildingLocus_subset_main hv hq))
    (puncturedVertexMapClause D J X x z u bb vtx X' x' z' d' w hv c Z hZ hjet)

/-- The clause `SmoothClauseAt` is literally the smooth clause of `ParametrizedConverges`. -/
theorem smoothClauseAt_of_parametrizedConverges {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {u : ℕ → D.Configurations X x z}
    {bb : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u bb) :
    ∃ r : Fin (bb.val.edges + 1) → ℕ → SphereAutomorphism,
      (∀ v, AllChartMapConverges (I := I)
        (fun m q ↦ q.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
        ((bb.val.component v).map D J) (r v) (buildingLocus D J bb v)) ∧
      ∀ v, SmoothClauseAt D J bb v (fun m ↦ (u m).val.2.solution.toFun) (r v) := by
  obtain ⟨r, h1, -, h3, -⟩ := h
  exact ⟨r, h1, h3⟩

end Vertex

end JainFirst.Unconditional.PuncturedLevels
