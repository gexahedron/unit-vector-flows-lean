module

public import JainFirst.Unconditional.DiscVertexMapClauses.Core
public import JainFirst.Unconditional.DiscWindowData.ConsumerFit
public import JainFirst.Unconditional.PuncturedLevels.Interfaces
public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit

/-!
# Disc-vertex map clauses (C): the map and smooth clauses at a disc vertex

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses` ("Read rescaled
first discs as native disc-vertex clauses").

Setting: a native geometry `D`, labels `a b` whose unary marked data are the explicit strip data
(`hData`, the hypothesis of `unaryConfigurationStrip`), unary configurations `u m`, real shifts `c m`, and
a retained `PhysicalFirstBubbleWitness w` of the shifted converted strips
`m ↦ (unaryConfigurationStrip … (u m)).longitudinalShift (c m)` whose component is a holomorphic disc
`d` (`hd : w.component = .inr d`), on either side `upper` (`t₀ = if upper then 1 else 0`). The witness
fields `w.sub`, `w.center`, `w.scale`, `d` are used unchanged; no further subsequence is selected.

* `elim_eq_elim_zero_id`, `smoothClauseAt_of_allChartMapConverges`: at ANY vertex of any building and
  for any gauges, the all-chart map clause gives the smooth clause `PuncturedLevels.SmoothClauseAt`
  (identity sphere chart; `p.elim (f 0) f = f (p.elim 0 id)` also at `∞`, so no finiteness of the
  gauges is needed: the boundary window sends one boundary point of the disc to `∞` for every `n`).
* `allChartMapConverges_discVertex` (**map clause M**): at every vertex `v` whose component is a disc
  `δ` with the map of `d` and with node flag `1`, the gauges
  `boundaryWindowGauge (u (w.sub n)).domain (c (w.sub n) + Re (w.center n)) (2t₀ - 1) (π · w.scale n)`
  give clause (1) of `ParametrizedConverges` for `n ↦ u (w.sub n)` on `buildingLocus`. By
  `solution_boundaryWindow_eq` the read of the solution is the witness map
  `W_n.complexMap ∘ chart_n` at `Θ(w.scale n, discToUpper z)`, and `tendstoUniformlyOn_discRead_core`
  concludes from the witness's chart jets, its embedded jets at order `0` (values in `M`, through the
  inducing `e`), `w.relation` and the Cayley readout.
* `smoothClauseAt_discVertex` (**smooth clause S**), `discVertexClauses` (both, one statement for both
  sides), `discVertexClauses_of_isEmbedding`, `discVertexClauses_of_isometry`.
* `discBuilding_discVertexClauses`: the disc-vertex halves of the hypotheses `hmap`, `hsmooth` of
  `DiscGaugeClauses.parametrizedConverges_discBuilding`, in the spelling
  `discBuildingGauges (u ∘ w.sub) d′ (c ∘ w.sub) σ t₀ ε 1`.

**The one hypothesis beyond the record.** `he : Topology.IsInducing e` for the embedding parameter `e`
of the witness. The witness records chart jets of the rescaled maps only, never their convergence in
`M`, so without it nothing guarantees that `W_n.complexMap ∘ chart_n` stays in a chart, which the
transport through the coordinate change `Θ` (Faa di Bruno) needs. The published constructor
`exists_physicalFirstBubble_of_finite_boundary_distance` assumes `IsEmbedding e`, and the retained
witnesses use `sphereProductInclusion` and `trineSpatialInclusion` (`Concrete.lean`).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscVertexMapClauses

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Reading a sphere point by `p.elim (f 0) f` is reading `f` at its affine read `p.elim 0 id`; at
`∞` both are `f 0`. -/
theorem elim_eq_elim_zero_id {α : Type*} (f : ℂ → α) (p : OnePoint ℂ) :
    p.elim (f 0) f = f (p.elim 0 id) := by
  induction p using OnePoint.rec <;> rfl

/-- **The smooth clause from the map clause.** At any vertex of any building, for any source maps
`f m` and any gauges `r m`, the all-chart map clause on `buildingLocus` gives the smooth clause
`SmoothClauseAt` (`Boundary.lean:344–359`) within `smoothBuildingLocus`: take the identity sphere
chart and use `p.elim (f 0) f = f (p.elim 0 id)`. No finiteness of the gauges is needed. -/
theorem smoothClauseAt_of_allChartMapConverges (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) (bb : ParametrizedBuilding D J)
    (v : Fin (bb.val.edges + 1)) (f : ℕ → ℂ → M) (r : ℕ → SphereAutomorphism)
    (h : AllChartMapConverges (I := I) (fun m p ↦ p.elim (f m 0) (f m))
      ((bb.val.component v).map D J) r (buildingLocus D J bb v)) :
    PuncturedLevels.SmoothClauseAt D J bb v f r := by
  intro K hK hKS _ y hy k
  have hσ := h (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) K hK (fun x hx ↦ hKS hx) y hy k
  dsimp only at hσ
  have hfun : ∀ m, (fun x : ℂ ↦ extChartAt I y
      ((r m ((Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (x : OnePoint ℂ))).elim (f m 0) (f m))) =
      fun x : ℂ ↦ extChartAt I y (f m ((r m (x : OnePoint ℂ)).elim 0 id)) :=
    fun m ↦ funext fun x ↦ by rw [elim_eq_elim_zero_id]; rfl
  refine (hσ.congr (Eventually.of_forall fun m x _ ↦ ?_)).congr_right fun x _ ↦ rfl
  rw [hfun m]
  rfl

/-- **Map clause (M) at a disc vertex.** For a retained first-bubble witness `w` of the shifted converted
strips with inducing embedding parameter `e` and disc component `d` (either side), at every vertex `v`
of every building whose component is a disc `δ` with the same map as `d` and with node flag `1`: the
boundary-window gauges
`boundaryWindowGauge (u (w.sub n)).domain (c (w.sub n) + Re (w.center n)) (2t₀ - 1) (π · w.scale n)`
satisfy the map clause (1) of `ParametrizedConverges` (`Boundary.lean:338–340`) at `v` for the sequence
`n ↦ u (w.sub n)`, on `buildingLocus`. -/
theorem allChartMapConverges_discVertex (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : IsInducing e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) := by
  have ht₀ : (if upper then 1 else 0 : ℝ) = 0 ∨ (if upper then 1 else 0 : ℝ) = 1 := by
    cases upper <;> simp
  have hκ : (((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ)) : ℂ).im = 0 := Complex.ofReal_im _
  have hloc : w.component.locus = boundaryHalfPlane := by rw [hd]; rfl
  have hchart : ∀ n ζ, w.component.chart upper (w.center n) (w.scale n) ζ =
      w.center n - (((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ)) : ℂ) * (w.scale n : ℂ) * ζ := by
    intro n ζ
    rw [hd, chart_inr]
  have hcen : ∀ n, (w.center n).im = (if upper then 1 else 0 : ℝ) := w.boundary_center d hd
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
      w.limit (discToUpper z) := by
    intro z hz
    rw [hv]
    change δ.val.toFun z = _
    rw [hδ]
    have hzH : discToUpper z ∈ w.component.locus := by
      rw [hloc]
      exact discToUpper_im_nonneg (hΛ hz).1
    have hrel := w.relation hzH
    rw [hd] at hrel
    change d.val.toFun ((discToUpper z - Complex.I) / (discToUpper z + Complex.I)) = _ at hrel
    rw [discToUpper_cayley (hΛ hz).2] at hrel
    exact hrel
  -- The rescaled maps and their limit.
  set Fn : ℕ → ℂ → M := fun n ↦
    ((unaryConfigurationStrip D a b input output hData (u (w.sub n))).val.longitudinalShift
      (c (w.sub n))).complexMap ∘ w.component.chart upper (w.center n) (w.scale n) with hFndef
  have hF₀ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w.limit boundaryHalfPlane := hloc ▸ w.smooth
  have hFs : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
      ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Fn n) K := by
    intro K hK hKH
    filter_upwards [w.source_inclusion K hK (hloc ▸ hKH)] with n hn
    have hlin : ContDiff ℝ ∞ (w.component.chart upper (w.center n) (w.scale n)) := by
      have h : w.component.chart upper (w.center n) (w.scale n) =
          fun ζ ↦ w.center n - (((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ)) : ℂ) *
            (w.scale n : ℂ) * ζ := funext (hchart n)
      rw [h]
      exact contDiff_const.sub (contDiff_const.mul contDiff_id)
    exact (Strip.complexMap_smooth _).comp hlin.contMDiff.contMDiffOn hn
  have hC0 : ∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane → ∀ U : Set M, IsOpen U →
      MapsTo w.limit K U → ∀ᶠ n in atTop, MapsTo (Fn n) K U := by
    intro K hK hKH U hU hKU
    have hj := w.embedded_jets 0
    rw [hloc] at hj
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hj.mono hKH)
    exact eventually_mapsTo_of_isInducing he hK (hF₀.continuousOn.mono hKH)
      (tendstoUniformlyOn_of_iteratedFDerivWithin_zero hu) hU hKU
  have hjets : ∀ (y : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ Fn n) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt I y ∘ w.limit) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ w.limit ⁻¹' (extChartAt I y).source) := by
    intro y k
    have hj := w.chart_jets y k
    rw [hloc] at hj
    exact hj
  -- The clause.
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
  refine tendstoUniformlyOn_discRead_core Fn w.limit w.scale w.scale_tendsto_zero hκ hF₀ hFs hC0
    hjets hΛ hΛu ρ hK hKΛ y (fun x hx ↦ ?_) _ _ (fun R ↦ ?_) (fun x hx ↦ ?_) k
  · obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x (hKΛ x hx)
    have h := hy x hx
    rw [hρz, hmapv z hz] at h
    rw [hψz]
    exact h
  · have hsmall : ∀ᶠ n in atTop, Real.pi * w.scale n * R < 1 := by
      have ht : Tendsto (fun n ↦ Real.pi * w.scale n * R) atTop (𝓝 0) := by
        simpa using (w.scale_tendsto_zero.const_mul Real.pi).mul_const R
      exact ht.eventually (gt_mem_nhds one_pos)
    filter_upwards [hsmall] with n hn x hx hR
    obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x hx
    rw [hψz] at hR ⊢
    have hs := w.scale_pos n
    have hsm : Real.pi * w.scale n * ‖discToUpper z‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR.le (by positivity)) hn
    rw [hρz, solution_boundaryWindow_eq D a b hData input output (u (w.sub n)) (c (w.sub n))
      (w.center n) ht₀ (hcen n) hs (hΛ hz).1 (hΛ hz).2 hsm]
    simp only [hFndef, Function.comp_apply, hchart]
  · obtain ⟨z, hz, hρz, hψz⟩ := hρΛ x hx
    rw [hρz, hψz, hmapv z hz]

/-- **Smooth clause (S) at a disc vertex.** Under the hypotheses of `allChartMapConverges_discVertex`,
the smooth clause of `ParametrizedConverges` (`Boundary.lean:344–359`, literal copy
`PuncturedLevels.SmoothClauseAt`) holds at the disc vertex `v` for the sequence `u ∘ w.sub` and the
boundary-window gauges. -/
theorem smoothClauseAt_discVertex (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : IsInducing e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  smoothClauseAt_of_allChartMapConverges D J bb v _ _
    (allChartMapConverges_discVertex D J hData u c he w hd bb v hv hδ hflag)

/-- **The map and smooth clauses at a disc vertex (C), both sides in one statement.** For every native
geometry `D`, labels `a b` with the explicit unary strip data (`hData`), chords, unary configurations
`u m`, shifts `c m`, and every retained first-bubble witness `w` of the shifted converted strips
`m ↦ (unaryConfigurationStrip … (u m)).longitudinalShift (c m)` with inducing embedding parameter `e`
and disc component `d` (either side `upper`): at every vertex `v` of every building whose component is
a disc `δ` with the same map as `d` and node flag `1`, the gauges
`boundaryWindowGauge (u (w.sub n)).domain (c (w.sub n) + Re (w.center n)) (2t₀ - 1) (π · w.scale n)`
(`t₀ = if upper then 1 else 0`) satisfy the map clause (1) and the smooth clause (3) of
`ParametrizedConverges` for the sequence `n ↦ u (w.sub n)`. -/
theorem discVertexClauses (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : IsInducing e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) ∧
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  ⟨allChartMapConverges_discVertex D J hData u c he w hd bb v hv hδ hflag,
    smoothClauseAt_discVertex D J hData u c he w hd bb v hv hδ hflag⟩

/-- `discVertexClauses` for an embedding parameter `e` that is an embedding (the hypothesis of the
published constructor `exists_physicalFirstBubble_of_finite_boundary_distance`). -/
theorem discVertexClauses_of_isEmbedding (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : IsEmbedding e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) ∧
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  discVertexClauses D J hData u c he.isInducing w hd bb v hv hδ hflag

/-- `discVertexClauses` for an isometric embedding parameter `e`. -/
theorem discVertexClauses_of_isometry (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : Isometry e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc I (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) ∧
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  discVertexClauses D J hData u c he.isEmbedding.isInducing w hd bb v hv hδ hflag

/-- **The disc-vertex halves of `hmap` and `hsmooth` of
`DiscGaugeClauses.parametrizedConverges_discBuilding`.** For the two-component building
`⟨⟨1, comp, parent, link⟩, hvalid⟩` with disc vertex `1` (`comp 1 = .disc l δ`, `δ` with the map of the
witness disc `d`, `link 0 = .node p 1`) and any root domain `d′`, the map clause at vertex `1` and the
smooth clause at vertex `1`, in the spelling `discBuildingGauges u′ d′ c′ σ t₀ ε 1` with
`u′ = u ∘ w.sub`, `c′ = c ∘ w.sub`, `σ n = c (w.sub n) + Re (w.center n)`,
`t₀ = if upper then 1 else 0`, `ε n = π · w.scale n`. -/
theorem discBuilding_discVertexClauses (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} (he : IsInducing e)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      e upper z₀ A)
    {d : HolomorphicDisc I (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d) {l : O} {δ : HolomorphicDisc I (L l) (J l)}
    (hδ : δ.val.toFun = d.val.toFun) {comp : Fin 2 → BuildingComponent D J}
    {parent : Fin 1 → Fin 2} {link : Fin 1 → BuildingLink} (hcomp1 : comp 1 = .disc l δ)
    {p : OnePoint ℂ} (hlink : link 0 = .node p ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData D J).Valid D J) (d' : PolygonDomain 1) :
    AllChartMapConverges (I := I)
      (fun n q ↦ q.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      (((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding D J).val.component 1).map D J)
      (DiscGaugeClauses.discBuildingGauges (fun n ↦ u (w.sub n)) d' (fun n ↦ c (w.sub n))
        (fun n ↦ c (w.sub n) + (w.center n).re) (if upper then 1 else 0)
        (fun n ↦ Real.pi * w.scale n) 1)
      (buildingLocus D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1) ∧
    PuncturedLevels.SmoothClauseAt D J ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1
      (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (DiscGaugeClauses.discBuildingGauges (fun n ↦ u (w.sub n)) d' (fun n ↦ c (w.sub n))
        (fun n ↦ c (w.sub n) + (w.center n).re) (if upper then 1 else 0)
        (fun n ↦ Real.pi * w.scale n) 1) :=
  discVertexClauses D J hData u c he w hd ⟨⟨1, comp, parent, link⟩, hvalid⟩ 1 hcomp1 hδ
    (DiscGaugeClauses.one_mem_nodeFlags_discBuilding hvalid hlink)

end JainFirst.Unconditional.DiscVertexMapClauses
