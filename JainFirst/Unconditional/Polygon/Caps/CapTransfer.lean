module

public import JainFirst.Unconditional.Polygon.Caps.CapSpaces
public import JainFirst.NativeInterface.PolygonMeasureDensity
public import JainFirst.NativeInterface.PolygonCompactJetPullback
public import JainFirst.DiscBoundaryExpansionPartition

/-!
# Completions on a domain with an added puncture (support for Seidel (8.15)–(8.18) on caps)

The body parametrices of the project (`BoundaryPatch`, `NativeInterface/PolygonBoundaryBodyPatch.lean`)
are stated for domains with at least two punctures. A once-punctured cap `d` is compared with a
domain `d'` obtained by adding a boundary puncture `ζ'` far inside the cap end (`DomainRefinement`):

* `polygonCore_subset_of_refinement`, `polygonW1p_le_of_refinement`, `refinementInclusion`: the
  completion on `d'` is a closed subspace of the completion on `d` (same raw-jet `Lᵖ` space);
* `cutoffJetSymbol`, `cutoffTransfer`: multiplication of a field by a smooth scalar `η` vanishing near
  the added puncture maps the completion on `d` into the one on `d'`, acting on raw jets by the exact
  product rule `(a, b, c) ↦ (η a, η b + (∂_f η) a, η c + (∂_{if} η) a)` (`cutoffTransfer_ae`).

Where `η = 1` (on an open set) the transfer does not change the jet, so local parametrices built on
`d'` inside that set act on the cap completion unchanged.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : SobolevData}
  {n m : ℕ} {d : Domain n} {d' : Domain m}
  {F : Fin (n + 1) → ℂ → Submodule ℝ V} {F' : Fin (m + 1) → ℂ → Submodule ℝ V}

/-- **A refinement of a domain by added punctures**, with the same boundary planes. -/
structure DomainRefinement (d : Domain n) (d' : Domain m) (F : Fin (n + 1) → ℂ → Submodule ℝ V)
    (F' : Fin (m + 1) → ℂ → Submodule ℝ V) : Prop where
  surface : d'.surface ⊆ d.surface
  planes : ∀ i j z, z ∈ d.side i → z ∈ d'.side j → F' j z = F i z

theorem surface_mem_nhds_of_mem_openDisc (e : Domain n) {z : ℂ} (hz : z ∈ openDisc) :
    e.surface ∈ 𝓝 z :=
  mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface e)

theorem side_subset_discBoundary (e : Domain n) (i : Fin (n + 1)) : e.side i ⊆ discBoundary := by
  intro z hz
  have h : z ∈ ⋃ j, e.side j := mem_iUnion.2 ⟨i, hz⟩
  rw [DiscBoundaryExpansion.originalSides_partition] at h
  exact h.2

theorem exists_side_of_mem (e : Domain n) {z : ℂ} (hz : z ∈ e.surface) (hb : z ∈ discBoundary) :
    ∃ i, z ∈ e.side i := by
  have h : z ∈ ⋃ j, e.side j := by
    rw [DiscBoundaryExpansion.originalSides_partition]
    exact ⟨hz, hb⟩
  exact mem_iUnion.1 h

theorem weightedJet_eq_of_mem_openDisc (e e' : Domain n) (ξ : ℂ → V) {z : ℂ} (hz : z ∈ openDisc) :
    weightedJet S e ξ z = weightedJet S e' ξ z := by
  simp only [weightedJet, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc e hz),
    fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc e' hz)]

theorem weightedJet_eq_of_mem_openDisc' (e : Domain n) (e' : Domain m) (ξ : ℂ → V) {z : ℂ}
    (hz : z ∈ openDisc) : weightedJet S e ξ z = weightedJet S e' ξ z := by
  simp only [weightedJet, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc e hz),
    fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc e' hz)]

/-- **Smooth fields of the refined domain are smooth fields of the original domain.** -/
theorem polygonCore_subset_of_refinement (h : DomainRefinement d d' F F') (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    polygonCore S d' F' p ⊆ polygonCore S d F p := by
  rintro x ⟨ξ, hξ, ⟨C, hC, hCs, hsupp⟩, hF, hx⟩
  have hzero : ∀ z, z ∉ d'.surface → ξ =ᶠ[𝓝 z] fun _ ↦ 0 := by
    intro z hz
    have hzC : z ∉ tsupport ξ := fun h' ↦ hz (hCs (hsupp h'))
    filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hzC] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  refine ⟨ξ, ?_, ⟨C, hC, hCs.trans h.surface, hsupp⟩, ?_, ?_⟩
  · intro z hz
    by_cases hz' : z ∈ d'.surface
    · have h1 := surface_eventuallyEq_closedDisc d' hz'.2
      have h2 := surface_eventuallyEq_closedDisc d hz.2
      exact (hξ z hz').congr_set (h1.trans h2.symm)
    · exact (contDiffAt_const.congr_of_eventuallyEq (hzero z hz')).contDiffWithinAt
  · intro i z hz
    by_cases hz' : z ∈ d'.surface
    · obtain ⟨j, hj⟩ := exists_side_of_mem d' hz' (side_subset_discBoundary d i hz)
      rw [← h.planes i j z hz hj]
      exact hF j z hj
    · rw [(hzero z hz').self_of_nhds]
      exact (F i z).zero_mem
  · filter_upwards [hx, ae_mem_polygonOpenDisc S] with z hxz hz
    rw [hxz, weightedJet_eq_of_mem_openDisc' d' d ξ hz]

theorem polygonW1p_le_of_refinement (h : DomainRefinement d d' F F') (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PolygonW1p S d' F' p ≤ PolygonW1p S d F p :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (polygonCore_subset_of_refinement h p))

/-- **The inclusion of the refined completion** (identity on raw jets). -/
@[expose] def refinementInclusion (h : DomainRefinement d d' F F') :
    PolygonW1p S d' F' 4 →L[ℝ] PolygonW1p S d F 4 :=
  ((PolygonW1p S d' F' 4).subtypeL).codRestrict (PolygonW1p S d F 4)
    (fun x ↦ polygonW1p_le_of_refinement h 4 x.property)

@[simp] theorem refinementInclusion_val (h : DomainRefinement d d' F F')
    (x : PolygonW1p S d' F' 4) : ((refinementInclusion h x : PolygonW1p S d F 4) :
      Lp (V × V × V) 4 S.measure) = x := rfl

/-- The jet slot maps `(a, b, c) ↦ (0, a, 0)` and `(a, b, c) ↦ (0, 0, a)`. -/
@[expose] def jetValueToFirst : (V × V × V) →L[ℝ] (V × V × V) :=
  (ContinuousLinearMap.inr ℝ V (V × V)).comp
    ((ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V)))

@[expose] def jetValueToSecond : (V × V × V) →L[ℝ] (V × V × V) :=
  (ContinuousLinearMap.inr ℝ V (V × V)).comp
    ((ContinuousLinearMap.inr ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V)))

variable (S) in
/-- The raw-jet symbol of multiplication by a scalar `η`. -/
@[expose] def cutoffJetSymbol (η : ℂ → ℝ) (z : ℂ) : (V × V × V) →L[ℝ] (V × V × V) :=
  η z • ContinuousLinearMap.id ℝ (V × V × V) + fderiv ℝ η z (S.first z) • jetValueToFirst +
    fderiv ℝ η z (S.second z) • jetValueToSecond

theorem cutoffJetSymbol_apply (η : ℂ → ℝ) (z : ℂ) (q : V × V × V) :
    cutoffJetSymbol S η z q = (η z • q.1, η z • q.2.1 + fderiv ℝ η z (S.first z) • q.1,
      η z • q.2.2 + fderiv ℝ η z (S.second z) • q.1) := by
  rcases q with ⟨a, b, c⟩
  simp [cutoffJetSymbol, jetValueToFirst, jetValueToSecond]

theorem cutoffJetSymbol_eq_id_of_eventuallyEq {η : ℂ → ℝ} {z : ℂ} (h : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (q : V × V × V) : cutoffJetSymbol S η z q = q := by
  rw [cutoffJetSymbol_apply, h.self_of_nhds, h.fderiv_eq]
  simp

theorem norm_jetValueToFirst_le : ‖(jetValueToFirst : (V × V × V) →L[ℝ] (V × V × V))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]
    simp only [jetValueToFirst, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst']
    simp [Prod.norm_def]

theorem norm_jetValueToSecond_le : ‖(jetValueToSecond : (V × V × V) →L[ℝ] (V × V × V))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]
    simp only [jetValueToSecond, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst']
    simp [Prod.norm_def]

theorem norm_cutoffJetSymbol_le (η : ℂ → ℝ) (z : ℂ) :
    ‖cutoffJetSymbol S (V := V) η z‖ ≤
      |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) := by
  unfold cutoffJetSymbol
  refine (norm_add₃_le).trans ?_
  have h1 : ‖η z • ContinuousLinearMap.id ℝ (V × V × V)‖ ≤ |η z| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : ‖fderiv ℝ η z (S.first z) • (jetValueToFirst : (V × V × V) →L[ℝ] (V × V × V))‖ ≤
      ‖fderiv ℝ η z‖ * ‖S.first z‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_jetValueToFirst_le).trans
      ((fderiv ℝ η z).le_opNorm _)
  have h3 : ‖fderiv ℝ η z (S.second z) • (jetValueToSecond : (V × V × V) →L[ℝ] (V × V × V))‖ ≤
      ‖fderiv ℝ η z‖ * ‖S.second z‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_jetValueToSecond_le).trans
      ((fderiv ℝ η z).le_opNorm _)
  nlinarith

/-- The cutoff symbol is essentially bounded for a smooth `η` whose differential is controlled
against the frame on the open disc. -/
theorem memLp_top_cutoffJetSymbol (hS : S.Valid d) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ C) :
    MemLp (cutoffJetSymbol S (V := V) η) ∞ S.measure := by
  have hη' : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hf : ContinuousOn S.first openDisc :=
    hS.1.continuousOn.mono (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hs : ContinuousOn S.second openDisc :=
    hS.2.1.continuousOn.mono (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hcont : ContinuousOn (cutoffJetSymbol S (V := V) η) openDisc := by
    unfold cutoffJetSymbol
    refine ((hη.continuous.continuousOn.smul continuousOn_const).add ?_).add ?_
    · exact ((hη'.continuousOn.clm_apply hf).smul continuousOn_const)
    · exact ((hη'.continuousOn.clm_apply hs).smul continuousOn_const)
  have hm : AEStronglyMeasurable (cutoffJetSymbol S (V := V) η) S.measure :=
    (hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_ac
      (polygonMeasure_absolutelyContinuous_disc S)
  refine memLp_top_of_bound hm C ?_
  filter_upwards [ae_mem_polygonOpenDisc S] with z hz
  exact (norm_cutoffJetSymbol_le η z).trans (hC z hz)

theorem side_subset_surface' (e : Domain n) (i : Fin (n + 1)) : e.side i ⊆ e.surface := by
  intro z hz
  have h : z ∈ ⋃ j, e.side j := mem_iUnion.2 ⟨i, hz⟩
  rw [DiscBoundaryExpansion.originalSides_partition] at h
  exact h.1

/-- The weighted jet of `η ξ` on the refined domain is the cutoff symbol applied to the weighted jet
of `ξ` on the original domain, at every point of the open disc. -/
theorem weightedJet_smul_eq {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {z : ℂ} (hz : z ∈ openDisc) :
    weightedJet S d' (fun w ↦ η w • ξ w) z = cutoffJetSymbol S η z (weightedJet S d ξ z) := by
  have hξz : DifferentiableAt ℝ ξ z :=
    ((hξ z (DiscBoundaryExpansion.openDisc_subset_surface d hz)).contDiffAt
      (surface_mem_nhds_of_mem_openDisc d hz)).differentiableAt (by simp)
  have hηz : DifferentiableAt ℝ η z := hη.differentiable (by simp) z
  have hD : fderiv ℝ (fun w ↦ η w • ξ w) z = η z • fderiv ℝ ξ z + (fderiv ℝ η z).smulRight (ξ z) :=
    fderiv_smul hηz hξz
  simp only [weightedJet, fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d' hz),
    fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d hz), hD, cutoffJetSymbol_apply]
  simp only [Prod.smul_mk, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add]
  refine Prod.ext (smul_comm _ _ _) (Prod.ext ?_ ?_)
  · simp only
    rw [smul_comm (S.weight z) (η z), smul_comm (S.weight z) (fderiv ℝ η z (S.first z))]
  · simp only
    rw [smul_comm (S.weight z) (η z), smul_comm (S.weight z) (fderiv ℝ η z (S.second z))]

/-- **Multiplication by `η` maps smooth fields of the domain to smooth fields of the refinement**,
when `η` vanishes near the added punctures. -/
theorem cutoffMultiplication_mapsTo_core (h : DomainRefinement d d' F F')
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η)
    (hm : MemLp (cutoffJetSymbol S (V := V) η) ∞ S.measure) :
    MapsTo (Lp.operatorMultiplication 4 (hm.toLp _)) (polygonCore S d F 4) (polygonCore S d' F' 4) := by
  rintro x ⟨ξ, hξ, ⟨C, hC, hCs, hsupp⟩, hF, hx⟩
  refine ⟨fun w ↦ η w • ξ w, (hη.contDiffOn.smul hξ).mono h.surface,
    ⟨C ∩ tsupport η, hC.inter_right (isClosed_tsupport η), ?_, ?_⟩, ?_, ?_⟩
  · rintro z ⟨hzC, hzη⟩
    by_contra hz'
    exact hη0 z (hCs hzC) hz' hzη
  · exact subset_inter ((tsupport_smul_subset_right _ _).trans hsupp) (tsupport_smul_subset_left _ _)
  · intro j z hz
    have hzs : z ∈ d'.surface := side_subset_surface' d' j hz
    obtain ⟨i, hi⟩ := exists_side_of_mem d (h.surface hzs) (side_subset_discBoundary d' j hz)
    rw [h.planes i j z hi hz]
    exact (F i z).smul_mem _ (hF i z hi)
  · filter_upwards [Lp.operatorMultiplication_ae (hm.toLp _) x, hm.coeFn_toLp, hx,
      ae_mem_polygonOpenDisc S] with z h1 h2 h3 hz
    rw [h1, h2, h3, weightedJet_smul_eq hη hξ hz]

/-- **The cutoff transfer** `W(d) → W(d')`, multiplication of the field by `η`. -/
@[expose] def cutoffTransfer (h : DomainRefinement d d' F F') (hS : S.Valid d) {η : ℂ → ℝ}
    (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ C)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η) :
    PolygonW1p S d F 4 →L[ℝ] PolygonW1p S d' F' 4 :=
  let hm := memLp_top_cutoffJetSymbol (V := V) hS hη hC
  ((Lp.operatorMultiplication 4 (hm.toLp _)).comp (PolygonW1p S d F 4).subtypeL).codRestrict
    (PolygonW1p S d' F' 4) (fun x ↦ PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _
      (cutoffMultiplication_mapsTo_core h hη hη0 hm) x.property)

theorem cutoffTransfer_ae (h : DomainRefinement d d' F F') (hS : S.Valid d) {η : ℂ → ℝ}
    (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ C)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η) (x : PolygonW1p S d F 4) :
    ((cutoffTransfer h hS hη hC hη0 x : PolygonW1p S d' F' 4) : ℂ → V × V × V) =ᵐ[S.measure]
      fun z ↦ cutoffJetSymbol S η z (x.val z) := by
  let hm := memLp_top_cutoffJetSymbol (V := V) hS hη hC
  filter_upwards [Lp.operatorMultiplication_ae (hm.toLp _) x.val, hm.coeFn_toLp] with z h1 h2
  change (Lp.operatorMultiplication 4 (hm.toLp _) x.val : ℂ → V × V × V) z = _
  rw [h1, h2]

end JainFirst.Unconditional.Polygon.Caps
