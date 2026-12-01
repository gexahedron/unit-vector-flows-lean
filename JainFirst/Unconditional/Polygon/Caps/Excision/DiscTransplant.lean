module

public import JainFirst.NativeInterface.PolygonWeakJet
public import JainFirst.NativeInterface.PolygonEuclideanJet
public import JainFirst.NativeInterface.PolygonEuclideanJetInverse
public import JainFirst.NativeInterface.PolygonCompactJetPullback
public import JainFirst.NativeInterface.PolygonBodyLpPullback
public import JainFirst.NativeInterface.PolygonWeakGlobalJet
public import JainFirst.Unconditional.Polygon.Caps.Excision.BoundaryDensity
import all JainFirst.DiscSobolev

/-!
# Transplant maps between a polygon completion and the closed-disc problem (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9): in the excision proof the
pieces are moved to the glued surface by a cutoff and a trivialization; here the glued surface is the
closed unit disc of McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Theorem C.1.10, in its own
unweighted `W^{1,4}` norm (`DiscSobolev.DiscW1p`, trace in a loop of totally real planes), and the
pieces are literal polygon completions `PolygonW1p S d F 4` (the truncated polygon, the caps), in
their own weighted cylindrical norms.

All maps are supported in a compact subset `K` of the punctured closed surface, where the weight, the
density and the frame of the Sobolev datum are bounded above and below, so they are bounded in the
ORIGINAL norms on both sides. Generic in the datum `S`, the domain `d` and the plane field `F`.

* `exists_discForward`: for a field `Φ : ℂ → V →L[ℝ] E` smooth on the surface and vanishing off
  `K`, mapping the polygon planes into a family of planes `Λ` on the circle, the bounded map
  `PolygonW1p S d F 4 → boundarySubmodule hp id Λ` with value `Φ ξ` (exact a.e. formulas of value
  and derivative in terms of the Euclidean jet `polygonEuclideanJetCoefficient`).
* `exists_discBackward`: for `Ψ : ℂ → E →L[ℝ] V` smooth on the surface, vanishing off `K`, mapping
  `Λ` into the polygon planes, and `Λ` with a smooth projection field, the bounded map
  `boundarySubmodule hp id Λ → PolygonW1p S d F 4` with jet the weighted jet of `Ψ ζ`; its range lies
  in the completion by the density of smooth boundary fields (`mem_closure_smoothBoundary`, agent
  `le-density`).
* `exists_discTarget`, `exists_polygonTarget`: the bounded multiplications of the targets
  `PolygonLp S 4 ⇄ DiscLp E 4`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.NativeInterface JainFirst.NativeInterface.PolygonBodyLocalization

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ V}

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Jet" => (V × V × V)
local notation "EulerJet" => (V × (ℂ →L[ℝ] V))
local notation "W" => PolygonW1p S d F 4

omit [FiniteDimensional ℝ V] in
/-- The punctured closed surface is the closed disc minus the punctures. -/
theorem mem_surface_iff {z : ℂ} : z ∈ d.surface ↔ z ∈ closedBall (0 : ℂ) 1 ∧ ∀ i, z ≠ d.puncture i := by
  change z ∈ Floer.closedDisc \ range d.puncture ↔ _
  simp only [Set.mem_sdiff, mem_range, not_exists]
  exact and_congr Iff.rfl ⟨fun h i e ↦ h i e.symm, fun h i e ↦ h i e.symm⟩

/-! ### Measure comparisons on compact parts of the surface -/

/-- On a compact part of the surface the polygon measure is dominated by the disc measure. -/
theorem exists_polygonMeasure_le_disc (hS : S.Valid d) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ S.measure.restrict K ≤ c • discMeasure := by
  have hcont : ContinuousOn (fun z ↦ (S.density z).toReal) K := hS.2.2.2.1.continuousOn.mono hKd
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, Measure.le_iff.2 fun A hA ↦ ?_⟩
  have hB : MeasurableSet (A ∩ K ∩ Floer.openDisc) :=
    (hA.inter hKm).inter isOpen_ball.measurableSet
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hA, SobolevData.measure,
    Measure.restrict_apply (hA.inter hKm), withDensity_apply _ hB]
  have hdisc : discMeasure A = volume (A ∩ ball (0 : ℂ) 1) := Measure.restrict_apply hA
  rw [hdisc]
  calc ∫⁻ z in A ∩ K ∩ Floer.openDisc, S.density z
      ≤ ∫⁻ _ in A ∩ K ∩ Floer.openDisc, ENNReal.ofReal M := by
        apply setLIntegral_mono measurable_const
        intro z hz
        have hzS := hKd hz.1.2
        have hlt := (hS.2.2.2.2.2 z hzS).2.2.1
        rw [← ENNReal.ofReal_toReal hlt.ne]
        apply ENNReal.ofReal_le_ofReal
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz.1.2)
    _ = ENNReal.ofReal M * volume (A ∩ K ∩ Floer.openDisc) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * volume (A ∩ ball (0 : ℂ) 1) :=
        mul_le_mul_of_nonneg_left (measure_mono fun z hz ↦ ⟨hz.1.1, hz.2⟩) (by simp)

/-- On a compact part of the surface the disc measure is dominated by the polygon measure. -/
theorem exists_disc_le_polygonMeasure (hS : S.Valid d) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ discMeasure.restrict K ≤ c • S.measure := by
  obtain ⟨c, hc, hle⟩ := exists_polygonCompact_volume_le_smul hS hK hKd
  refine ⟨c, hc, le_trans ?_ hle⟩
  change ((volume : Measure ℂ).restrict (ball (0 : ℂ) 1)).restrict K ≤ _
  rw [Measure.restrict_restrict hK.isClosed.measurableSet]
  exact Measure.restrict_mono inter_subset_left le_rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- A continuous family of bounded operators on a compact set gives an essentially bounded
indicator coefficient. -/
theorem memLp_top_indicator_clm {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {K : Set ℂ} (hK : IsCompact K) (μ : Measure ℂ)
    {b : ℂ → A →L[ℝ] B} (hb : ContinuousOn b K) : MemLp (K.indicator b) ∞ μ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hb
  have hKm := hK.isClosed.measurableSet
  refine memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hKm).2
    (hb.aestronglyMeasurable hKm)) (max M 0) (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact (hM z hz).trans (le_max_left _ _)
  · rw [indicator_of_notMem hz, norm_zero]
    exact le_max_right _ _

/-! ### The forward map -/

/-- The coefficient of the value of the forward transplant. -/
@[expose] def discForwardValue (S : SobolevData) (Φ : ℂ → V →L[ℝ] E) (z : ℂ) : Jet →L[ℝ] E :=
  (Φ z).comp ((ContinuousLinearMap.fst ℝ V (ℂ →L[ℝ] V)).comp (polygonEuclideanJetCoefficient S z))

/-- The coefficient of the derivative of the forward transplant: `v ↦ DΦ(v) a + Φ (A v)` for the
Euclidean jet `(a, A)`. -/
@[expose] def discForwardDeriv (S : SobolevData) (d : Domain n) (Φ : ℂ → V →L[ℝ] E) (z : ℂ) :
    Jet →L[ℝ] (ℂ →L[ℝ] E) :=
  (fderivWithin ℝ Φ d.surface z).flip.comp
    ((ContinuousLinearMap.fst ℝ V (ℂ →L[ℝ] V)).comp (polygonEuclideanJetCoefficient S z)) +
  ((ContinuousLinearMap.compL ℝ ℂ V E) (Φ z)).comp
    ((ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V)).comp (polygonEuclideanJetCoefficient S z))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
theorem discForwardValue_apply (Φ : ℂ → V →L[ℝ] E) (z : ℂ) (a : Jet) :
    discForwardValue S Φ z a = Φ z ((polygonEuclideanJetCoefficient S z a).1) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
theorem discForwardDeriv_apply (Φ : ℂ → V →L[ℝ] E) (z : ℂ) (a : Jet) (v : ℂ) :
    discForwardDeriv S d Φ z a v = fderivWithin ℝ Φ d.surface z v
        ((polygonEuclideanJetCoefficient S z a).1) +
      Φ z ((polygonEuclideanJetCoefficient S z a).2 v) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- On the open disc the Euclidean jet of a weighted smooth jet is the classical jet. -/
theorem polygonEuclideanJetCoefficient_weightedJet_openDisc (hS : S.Valid d) (ξ : ℂ → V) {z : ℂ}
    (hz : z ∈ Floer.openDisc) :
    polygonEuclideanJetCoefficient S z (weightedJet S d ξ z) = (ξ z, fderiv ℝ ξ z) := by
  have hds := DiscBoundaryExpansion.openDisc_subset_surface d
  have hn : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hds
  rw [polygonEuclideanJetCoefficient_weightedJet hS ξ (hds hz), fderivWithin_of_mem_nhds hn]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- A field vanishing off a closed set has vanishing derivative off it. -/
theorem fderiv_eq_zero_of_notMem {f : ℂ → E} {K : Set ℂ} (hK : IsClosed K)
    (hf : ∀ z ∉ K, f z = 0) {z : ℂ} (hz : z ∉ K) : fderiv ℝ f z = 0 := by
  have h : f =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw using hf w hw
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

/-- **The forward transplant into the closed-disc problem.** For `Φ` smooth on the punctured
surface, vanishing off a compact part `K` of it and mapping the polygon planes into `Λ` on the
circle, there is a bounded map from the polygon completion (original weighted norm) to the disc
Sobolev space with trace in `Λ` (original disc norm) whose value is `Φ ξ` and whose derivative is
`D(Φ ξ)`, written through the Euclidean jet of the completed polygon field. -/
theorem exists_discForward (hS : S.Valid d) {Φ : ℂ → V →L[ℝ] E}
    (hΦ : ContDiffOn ℝ ∞ Φ d.surface) {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface)
    (hΦK : ∀ z ∉ K, Φ z = 0) {Λ : Circle → Submodule ℝ E} (hp : (2 : ℝ≥0) < 4)
    (hΛ : ∀ i (z : Circle), (z : ℂ) ∈ d.side i → ∀ v ∈ F i z, Φ z v ∈ Λ z) :
    ∃ T : W →L[ℝ] boundarySubmodule hp id Λ,
      (∀ x : W, valueL ((T x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
          =ᵐ[discMeasure] fun z ↦ discForwardValue S Φ z (x.val z)) ∧
      (∀ x : W, derivativeL ((T x : boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞))
          =ᵐ[discMeasure] fun z ↦ discForwardDeriv S d Φ z (x.val z)) := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hds := DiscBoundaryExpansion.openDisc_subset_surface d
  have hEu : ContinuousOn (polygonEuclideanJetCoefficient (V := V) S) d.surface :=
    (contDiffOn_polygonEuclideanJetCoefficient hS).continuousOn
  have hDΦ : ContinuousOn (fderivWithin ℝ Φ d.surface) d.surface :=
    hΦ.continuousOn_fderivWithin d.uniqueDiffOn_surface (by simp)
  have hval : ContinuousOn (discForwardValue S Φ) K := by
    have h : ContinuousOn (discForwardValue S Φ) d.surface := by
      unfold discForwardValue
      exact hΦ.continuousOn.clm_comp (continuousOn_const.clm_comp hEu)
    exact h.mono hKd
  have hder : ContinuousOn (discForwardDeriv S d Φ) K := by
    have h : ContinuousOn (discForwardDeriv S d Φ) d.surface := by
      unfold discForwardDeriv
      refine ContinuousOn.add ?_ ?_
      · exact ((ContinuousLinearMap.flipₗᵢ ℝ ℂ V E).continuous.comp_continuousOn hDΦ).clm_comp
          (continuousOn_const.clm_comp hEu)
      · exact ((ContinuousLinearMap.compL ℝ ℂ V E).continuous.comp_continuousOn
          hΦ.continuousOn).clm_comp (continuousOn_const.clm_comp hEu)
    exact h.mono hKd
  have hvalM : MemLp (K.indicator (discForwardValue S Φ)) ∞ discMeasure :=
    memLp_top_indicator_clm hK discMeasure hval
  have hderM : MemLp (K.indicator (discForwardDeriv S d Φ)) ∞ discMeasure :=
    memLp_top_indicator_clm hK discMeasure hder
  obtain ⟨c, hc, hle⟩ := exists_disc_le_polygonMeasure hS hK hKd
  have hmap : (discMeasure.restrict K).map id ≤ c • S.measure := by
    rw [Measure.map_id]
    exact hle
  obtain ⟨Rv, hRv⟩ := exists_localLpCoefficientPullback (p := ((4 : ℝ≥0) : ℝ≥0∞)) discMeasure
    S.measure K hKm id measurable_id hc hmap (discForwardValue S Φ) hvalM
  obtain ⟨Rd, hRd⟩ := exists_localLpCoefficientPullback (p := ((4 : ℝ≥0) : ℝ≥0∞)) discMeasure
    S.measure K hKm id measurable_id hc hmap (discForwardDeriv S d Φ) hderM
  let castL : Lp Jet 4 S.measure →L[ℝ] Lp Jet ((4 : ℝ≥0) : ℝ≥0∞) S.measure :=
    ContinuousLinearMap.id ℝ (Lp Jet 4 S.measure)
  let graph : Lp Jet 4 S.measure →L[ℝ]
      WeakDerivStepJetLp volume disc ((4 : ℝ≥0) : ℝ≥0∞) (DiscLp E ((4 : ℝ≥0) : ℝ≥0∞)) E :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (Rv.prod Rd)).comp
      castL
  have hgraph_fst (x : Lp Jet 4 S.measure) : WithLp.fst (graph x) = Rv x := rfl
  have hgraph_snd (x : Lp Jet 4 S.measure) : WithLp.snd (graph x) = Rd x := rfl
  let Dsub := DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)
  have hDsub : IsClosed (Dsub : Set (WeakDerivStepJetLp volume disc ((4 : ℝ≥0) : ℝ≥0∞)
      (DiscLp E ((4 : ℝ≥0) : ℝ≥0∞)) E)) :=
    (weakDerivStepSubmodule volume disc ((4 : ℝ≥0) : ℝ≥0∞)
      (ContinuousLinearMap.id ℝ (DiscLp E ((4 : ℝ≥0) : ℝ≥0∞)))).isClosed
  let Bamb := (boundarySubmodule hp id Λ).map Dsub.subtype
  have hBamb : IsClosed (SetLike.coe Bamb) := by
    have h := hDsub.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_boundarySubmodule hp id Λ)
    simpa [Bamb, Submodule.map_coe] using h
  let Z := Bamb.comap graph.toLinearMap
  have hZ : IsClosed (SetLike.coe Z) :=
    hBamb.preimage graph.continuous
  have hcore : polygonCore S d F 4 ⊆ Z := by
    rintro x ⟨ξ, hξ, ⟨C, hC, hCd, hsupp⟩, hF, hx⟩
    let ψ : ℂ → E := fun z ↦ Φ z (ξ z)
    have hψ : ContDiffOn ℝ ∞ ψ d.surface := hΦ.clm_apply hξ
    have hψK : ∀ z ∉ K, ψ z = 0 := fun z hz ↦ by simp [ψ, hΦK z hz]
    have hac : discMeasure ≪ S.measure := polygonVolume_absolutelyContinuous hS
    have hxd : (x : ℂ → Jet) =ᵐ[discMeasure] weightedJet S d ξ := hac.ae_eq hx
    have hDψ : ∀ z ∈ Floer.openDisc, fderiv ℝ ψ z = (fderiv ℝ Φ z).flip (ξ z) +
        (Φ z).comp (fderiv ℝ ξ z) := by
      intro z hz
      show fderiv ℝ (fun z ↦ Φ z (ξ z)) z = _
      have hn : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hds
      have hΦd := (hΦ.contDiffAt hn).differentiableAt (by simp)
      have hξd := (hξ.contDiffAt hn).differentiableAt (by simp)
      rw [fderiv_clm_apply hΦd hξd]
      exact add_comm _ _
    have hvalx : (Rv x : ℂ → E) =ᵐ[discMeasure] ψ := by
      filter_upwards [hRv x, hxd, ae_restrict_mem isOpen_ball.measurableSet] with z h1 h2 hz
      rw [h1]
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, id, h2, discForwardValue_apply,
          polygonEuclideanJetCoefficient_weightedJet_openDisc hS ξ hz]
      · rw [indicator_of_notMem hzK, hψK z hzK]
    have hderx : (Rd x : ℂ → ℂ →L[ℝ] E) =ᵐ[discMeasure] fderiv ℝ ψ := by
      filter_upwards [hRd x, hxd, ae_restrict_mem isOpen_ball.measurableSet] with z h1 h2 hz
      rw [h1]
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, id, h2, hDψ z hz]
        ext v
        have hn : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hds
        rw [discForwardDeriv_apply, polygonEuclideanJetCoefficient_weightedJet_openDisc hS ξ hz,
          fderivWithin_of_mem_nhds hn]
        simp
      · rw [indicator_of_notMem hzK, fderiv_eq_zero_of_notMem hK.isClosed hψK hzK]
    have hweak : HasWeakFDerivOn volume disc ψ (fderiv ℝ ψ) :=
      ((hψ.mono hds).of_le (by simp)).hasWeakFDerivOn_fderiv
    have hmem : graph x ∈ Dsub := by
      rw [show Dsub = (weakDerivStepSubmodule volume disc ((4 : ℝ≥0) : ℝ≥0∞)
          (ContinuousLinearMap.id ℝ (DiscLp E ((4 : ℝ≥0) : ℝ≥0∞)))).toSubmodule from rfl]
      change graph x ∈ weakDerivStepSubmodule volume disc ((4 : ℝ≥0) : ℝ≥0∞)
        (ContinuousLinearMap.id ℝ (DiscLp E ((4 : ℝ≥0) : ℝ≥0∞)))
      rw [mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, ContinuousLinearMap.id_apply,
        hgraph_fst, hgraph_snd]
      exact (hweak.congr_ae hvalx.symm).congr_ae_deriv hderx.symm
    let u : Dsub := ⟨graph x, hmem⟩
    have hvalu : valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) =ᵐ[discMeasure] ψ := by
      rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
      exact hvalx
    have hcont : ContinuousOn ψ (closedBall 0 1) := by
      intro z hz
      by_cases hzs : z ∈ d.surface
      · have hEq : (closedBall (0 : ℂ) 1 : Set ℂ) =ᶠ[𝓝 z] d.surface := by
          filter_upwards [(Set.finite_range d.puncture).isClosed.isOpen_compl.mem_nhds hzs.2]
            with w hw
          exact ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩
        exact (continuousWithinAt_congr_set hEq).2 (hψ.continuousOn z hzs)
      · have hzK : z ∉ K := fun h ↦ hzs (hKd h)
        have h0 : ψ =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw using hψK w hw
        exact ((continuousAt_const.congr h0.symm).continuousWithinAt)
    have hB : u ∈ boundarySubmodule hp id Λ := by
      refine mem_boundarySubmodule_of_continuousOn hp hcont hvalu fun z ↦ ?_
      by_cases hzs : (z : ℂ) ∈ d.surface
      · have hzb : (z : ℂ) ∈ d.surface ∩ Floer.discBoundary := ⟨hzs, z.2⟩
        rw [← DiscBoundaryExpansion.originalSides_partition d] at hzb
        obtain ⟨i, hi⟩ := mem_iUnion.1 hzb
        exact hΛ i z hi _ (hF i z hi)
      · have hzK : (z : ℂ) ∉ K := fun h ↦ hzs (hKd h)
        rw [hψK z hzK]
        exact zero_mem _
    exact Submodule.mem_map.2 ⟨u, hB, rfl⟩
  have hW : ∀ x : W, graph x.val ∈ Bamb := fun x ↦
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hcore) hZ) x.property
  have hD : ∀ x : W, graph x.val ∈ Dsub := fun x ↦ by
    obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 (hW x)
    rw [← hy]
    exact y.property
  let T₁ : W →L[ℝ] Dsub := (graph.comp ((PolygonW1p S d F 4).subtypeL)).codRestrict Dsub hD
  have hT₁ : ∀ x : W, T₁ x ∈ boundarySubmodule hp id Λ := fun x ↦ by
    obtain ⟨y, hyB, hy⟩ := Submodule.mem_map.1 (hW x)
    have : y = T₁ x := Subtype.ext hy
    rw [← this]
    exact hyB
  refine ⟨T₁.codRestrict (boundarySubmodule hp id Λ) hT₁, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hv : valueL ((T₁.codRestrict (boundarySubmodule hp id Λ) hT₁ x :
        boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) = Rv x.val := by
      rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
      rfl
    rw [hv]
    filter_upwards [hRv x.val] with z hz
    refine hz.trans ?_
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      rfl
    · rw [indicator_of_notMem hzK, discForwardValue_apply, hΦK z hzK]
      rfl
  · have hv : derivativeL ((T₁.codRestrict (boundarySubmodule hp id Λ) hT₁ x :
        boundarySubmodule hp id Λ) : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) = Rd x.val := by
      rw [derivativeL, WeakDerivStep.weakFDerivL_apply, WeakDerivStep.weakFDeriv_coe]
      rfl
    rw [hv]
    filter_upwards [hRd x.val] with z hz
    refine hz.trans ?_
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      rfl
    · rw [indicator_of_notMem hzK]
      ext v
      rw [discForwardDeriv_apply]
      have h0 : fderivWithin ℝ Φ d.surface z = 0 := by
        have hloc : Φ =ᶠ[𝓝[d.surface] z] fun _ ↦ 0 := by
          filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)] with w hw
          using hΦK w hw
        rw [hloc.fderivWithin_eq (hΦK z hzK)]
        exact fderivWithin_const_apply _
      simp [h0, hΦK z hzK]

/-! ### The backward map -/

/-- The derivative of `Ψ ζ` in the direction `f`, in terms of `(ζ, Dζ)`. -/
@[expose] def discBackwardDir (d : Domain n) (Ψ : ℂ → E →L[ℝ] V) (z f : ℂ) :
    (E × (ℂ →L[ℝ] E)) →L[ℝ] V :=
  (fderivWithin ℝ Ψ d.surface z f).comp (ContinuousLinearMap.fst ℝ E (ℂ →L[ℝ] E)) +
    (Ψ z).comp ((ContinuousLinearMap.apply ℝ E f).comp (ContinuousLinearMap.snd ℝ E (ℂ →L[ℝ] E)))

/-- The coefficient of the backward transplant: the weighted jet of `Ψ ζ` in terms of `(ζ, Dζ)`. -/
@[expose] def discBackwardJet (S : SobolevData) (d : Domain n) (Ψ : ℂ → E →L[ℝ] V) (z : ℂ) :
    (E × (ℂ →L[ℝ] E)) →L[ℝ] Jet :=
  S.weight z • (((Ψ z).comp (ContinuousLinearMap.fst ℝ E (ℂ →L[ℝ] E))).prod
    ((discBackwardDir d Ψ z (S.first z)).prod (discBackwardDir d Ψ z (S.second z))))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
theorem discBackwardJet_apply (Ψ : ℂ → E →L[ℝ] V) (z : ℂ) (a : E × (ℂ →L[ℝ] E)) :
    discBackwardJet S d Ψ z a = S.weight z • (Ψ z a.1,
      fderivWithin ℝ Ψ d.surface z (S.first z) a.1 + Ψ z (a.2 (S.first z)),
      fderivWithin ℝ Ψ d.surface z (S.second z) a.1 + Ψ z (a.2 (S.second z))) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- The backward coefficient on the classical jet of a field is the weighted jet of `Ψ ζ`. -/
theorem discBackwardJet_fderiv {Ψ : ℂ → E →L[ℝ] V} (hΨ : ContDiffOn ℝ ∞ Ψ d.surface)
    {ζ : ℂ → E} (hζ : ContDiff ℝ ∞ ζ) {z : ℂ} (hz : z ∈ Floer.openDisc) :
    discBackwardJet S d Ψ z (ζ z, fderiv ℝ ζ z) = weightedJet S d (fun w ↦ Ψ w (ζ w)) z := by
  have hds := DiscBoundaryExpansion.openDisc_subset_surface d
  have hn : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hds
  have hΨd := (hΨ.contDiffAt hn).differentiableAt (by simp)
  have hζd : DifferentiableAt ℝ ζ z := hζ.differentiable (by simp) z
  have hD : fderivWithin ℝ (fun w ↦ Ψ w (ζ w)) d.surface z =
      (Ψ z).comp (fderiv ℝ ζ z) + (fderiv ℝ Ψ z).flip (ζ z) := by
    rw [fderivWithin_of_mem_nhds hn, fderiv_clm_apply hΨd hζd]
  rw [discBackwardJet_apply, weightedJet, hD, fderivWithin_of_mem_nhds hn]
  simp [add_comm]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- The backward coefficient vanishes off the support set. -/
theorem discBackwardJet_eq_zero {Ψ : ℂ → E →L[ℝ] V} {K : Set ℂ} (hK : IsClosed K)
    (hΨK : ∀ z ∉ K, Ψ z = 0) {z : ℂ} (hz : z ∉ K) : discBackwardJet S d Ψ z = 0 := by
  have hloc : Ψ =ᶠ[𝓝[d.surface] z] fun _ ↦ 0 := by
    filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hz)] with w hw using hΨK w hw
  have h0 : fderivWithin ℝ Ψ d.surface z = 0 := by
    rw [hloc.fderivWithin_eq (hΨK z hz)]
    exact fderivWithin_const_apply _
  ext a <;> simp [discBackwardJet_apply, h0, hΨK z hz]

/-- The pair `(value, derivative)` of a disc Sobolev field as one `Lᵖ` class. -/
@[expose] def discPairL :
    DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞) →L[ℝ] Lp (E × (ℂ →L[ℝ] E)) ((4 : ℝ≥0) : ℝ≥0∞) discMeasure :=
  ((ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E)).compLpL _ discMeasure).comp valueL +
    ((ContinuousLinearMap.inr ℝ E (ℂ →L[ℝ] E)).compLpL _ discMeasure).comp derivativeL

theorem discPairL_ae (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) :
    (discPairL u : ℂ → E × (ℂ →L[ℝ] E)) =ᵐ[discMeasure] fun z ↦ (valueL u z, derivativeL u z) := by
  have h1 := (ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E)).coeFn_compLpL (p := ((4 : ℝ≥0) : ℝ≥0∞))
    (μ := discMeasure) (valueL u)
  have h2 := (ContinuousLinearMap.inr ℝ E (ℂ →L[ℝ] E)).coeFn_compLpL (p := ((4 : ℝ≥0) : ℝ≥0∞))
    (μ := discMeasure) (derivativeL u)
  filter_upwards [Lp.coeFn_add (((ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E)).compLpL _
    discMeasure) (valueL u)) (((ContinuousLinearMap.inr ℝ E (ℂ →L[ℝ] E)).compLpL _ discMeasure)
    (derivativeL u)), h1, h2] with z hz h1z h2z
  change ((((ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E)).compLpL _ discMeasure) (valueL u) +
    ((ContinuousLinearMap.inr ℝ E (ℂ →L[ℝ] E)).compLpL _ discMeasure) (derivativeL u) :
      Lp _ _ _) : ℂ → E × (ℂ →L[ℝ] E)) z = _
  rw [hz, Pi.add_apply, h1z, h2z]
  simp

/-- A smooth disc field has its classical derivative. -/
theorem derivativeL_ae_of_contDiff {u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)} {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (hu : valueL u =ᵐ[discMeasure] f) :
    derivativeL u =ᵐ[discMeasure] fderiv ℝ f := by
  obtain ⟨u', hv', hd'⟩ := exists_of_contDiff (E := E) (p := ((4 : ℝ≥0) : ℝ≥0∞)) (hf.of_le (by simp))
  have : u = u' := valueL_injective (Lp.ext (hu.trans hv'.symm))
  rw [this]
  exact hd'

/-- Continuity of a family of product maps. -/
theorem continuousOn_clm_prod {X M N₁ N₂ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] {A : X → M →L[ℝ] N₁} {B : X → M →L[ℝ] N₂}
    {s : Set X} (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x ↦ (A x).prod (B x)) s :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hA.prodMk hB)

omit [FiniteDimensional ℝ V] in
/-- **The backward transplant from the closed-disc problem.** For `Ψ` smooth on the punctured
surface, vanishing off a compact part `K`, mapping `Λ` on the circle into the polygon planes, and a
loop `Λ` with smooth projection field, there is a bounded map from the disc Sobolev space with trace
in `Λ` (original disc norm) to the polygon completion (original weighted norm) whose jet is the
weighted jet of `Ψ ζ`. Its range lies in the completion by the density of smooth boundary fields. -/
theorem exists_discBackward (hS : S.Valid d) {Ψ : ℂ → E →L[ℝ] V}
    (hΨ : ContDiffOn ℝ ∞ Ψ d.surface) {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface)
    (hΨK : ∀ z ∉ K, Ψ z = 0) {Λ : Circle → Submodule ℝ E} (hp : (2 : ℝ≥0) < 4)
    (hΛs : IsSmoothTotallyRealBoundary Λ)
    (hΛ : ∀ i (z : Circle), (z : ℂ) ∈ d.side i → ∀ v ∈ Λ z, Ψ z v ∈ F i z) :
    ∃ T : boundarySubmodule hp id Λ →L[ℝ] W,
      ∀ u : boundarySubmodule hp id Λ, ((T u).val : ℂ → Jet) =ᵐ[S.measure] fun z ↦
        discBackwardJet S d Ψ z (valueL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z,
          derivativeL (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) z) := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hDΨ : ContinuousOn (fderivWithin ℝ Ψ d.surface) d.surface :=
    hΨ.continuousOn_fderivWithin d.uniqueDiffOn_surface (by simp)
  have hjet : ContinuousOn (discBackwardJet S d Ψ) K := by
    have hdir (f : ℂ → ℂ) (hf : ContinuousOn f d.surface) :
        ContinuousOn (fun z ↦ discBackwardDir d Ψ z (f z)) d.surface := by
      unfold discBackwardDir
      refine ContinuousOn.add ?_ ?_
      · exact (hDΨ.clm_apply hf).clm_comp continuousOn_const
      · exact hΨ.continuousOn.clm_comp
          (((ContinuousLinearMap.apply ℝ E).continuous.comp_continuousOn hf).clm_comp
            continuousOn_const)
    have h : ContinuousOn (discBackwardJet S d Ψ) d.surface := by
      unfold discBackwardJet
      exact hS.2.2.1.continuousOn.smul (continuousOn_clm_prod
        (hΨ.continuousOn.clm_comp continuousOn_const)
        (continuousOn_clm_prod (hdir _ hS.1.continuousOn) (hdir _ hS.2.1.continuousOn)))
    exact h.mono hKd
  have hjetM : MemLp (K.indicator (discBackwardJet S d Ψ)) ∞ S.measure :=
    memLp_top_indicator_clm hK S.measure hjet
  obtain ⟨c, hc, hle⟩ := exists_polygonMeasure_le_disc hS hK hKd
  have hmap : (S.measure.restrict K).map id ≤ c • discMeasure := by
    rw [Measure.map_id]
    exact hle
  obtain ⟨R, hR⟩ := exists_localLpCoefficientPullback (p := ((4 : ℝ≥0) : ℝ≥0∞)) S.measure
    discMeasure K hKm id measurable_id hc hmap (discBackwardJet S d Ψ) hjetM
  let N₀ : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞) →L[ℝ] Lp Jet ((4 : ℝ≥0) : ℝ≥0∞) S.measure :=
    R.comp discPairL
  have hN₀ (u : DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) : (N₀ u : ℂ → Jet) =ᵐ[S.measure] fun z ↦
      discBackwardJet S d Ψ z (valueL u z, derivativeL u z) := by
    have hac : S.measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc S
    filter_upwards [hR (discPairL u), hac.ae_eq (discPairL_ae u)] with z h1 h2
    change (R (discPairL u) : ℂ → Jet) z = _
    rw [h1]
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK, id, h2]
    · rw [indicator_of_notMem hzK, discBackwardJet_eq_zero hK.isClosed hΨK hzK]
      rfl
  let Sm : Set (DiscW1p E ((4 : ℝ≥0) : ℝ≥0∞)) := {v | v ∈ boundarySubmodule hp id Λ ∧
    ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧ valueL v =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z}
  have hSm : MapsTo N₀ Sm (W : Set (Lp Jet 4 S.measure)) := by
    rintro v ⟨-, f, hf, hvf, hfΛ⟩
    let ξ : ℂ → V := fun z ↦ Ψ z (f z)
    have hξ : ContDiffOn ℝ ∞ ξ d.surface := hΨ.clm_apply hf.contDiffOn
    have hξK : ∀ z ∉ K, ξ z = 0 := fun z hz ↦ by simp [ξ, hΨK z hz]
    have hsupp : tsupport ξ ⊆ K := by
      refine closure_minimal (fun z hz ↦ ?_) hK.isClosed
      by_contra h
      exact hz (hξK z h)
    have hF : ∀ i z, z ∈ d.side i → ξ z ∈ F i z := by
      intro i z hz
      have hzc : z ∈ sphere (0 : ℂ) 1 := by
        have h := DiscBoundaryExpansion.originalSides_partition d
        have hz' : z ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨i, hz⟩
        rw [h] at hz'
        exact hz'.2
      exact hΛ i ⟨z, hzc⟩ hz _ (hfΛ ⟨z, hzc⟩)
    have hder := derivativeL_ae_of_contDiff hf hvf
    have hac : S.measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc S
    have hjetξ : (N₀ v : ℂ → Jet) =ᵐ[S.measure] weightedJet S d ξ := by
      filter_upwards [hN₀ v, hac.ae_eq hvf, hac.ae_eq hder, ae_mem_polygonOpenDisc S]
        with z h1 h2 h3 hz
      rw [h1, h2, h3]
      exact discBackwardJet_fderiv hΨ hf hz
    have hcore : N₀ v ∈ polygonCore S d F 4 :=
      ⟨ξ, hξ, ⟨K, hK, hKd, hsupp⟩, hF, hjetξ⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hcore)
  have hmem : ∀ u : boundarySubmodule hp id Λ, N₀ u ∈ W := by
    intro u
    have hu := mem_closure_smoothBoundary hp hΛs u.property
    have h := map_mem_closure N₀.continuous hu hSm
    have hWc : IsClosed (W : Set (Lp Jet 4 S.measure)) := Submodule.isClosed_topologicalClosure _
    rwa [hWc.closure_eq] at h
  refine ⟨(N₀.comp (boundarySubmodule hp id Λ).subtypeL).codRestrict W hmem, fun u ↦ ?_⟩
  exact hN₀ u

/-! ### The target maps -/

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- **The polygon target → disc target transplant**: multiplication by a coefficient continuous on
the surface and vanishing off a compact part of it, in the original norms. -/
theorem exists_discTarget (hS : S.Valid d) {τ : ℂ → V →L[ℝ] E} (hτ : ContinuousOn τ d.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) (hτK : ∀ z ∉ K, τ z = 0) :
    ∃ Q : PolygonLp (V := V) S 4 →L[ℝ] DiscLp E ((4 : ℝ≥0) : ℝ≥0∞),
      ∀ y, (Q y : ℂ → E) =ᵐ[discMeasure] fun z ↦ τ z (y z) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hM : MemLp (K.indicator τ) ∞ discMeasure :=
    memLp_top_indicator_clm hK discMeasure (hτ.mono hKd)
  obtain ⟨c, hc, hle⟩ := exists_disc_le_polygonMeasure hS hK hKd
  have hmap : (discMeasure.restrict K).map id ≤ c • S.measure := by
    rw [Measure.map_id]
    exact hle
  obtain ⟨R, hR⟩ := exists_localLpCoefficientPullback (p := ((4 : ℝ≥0) : ℝ≥0∞)) discMeasure
    S.measure K hKm id measurable_id hc hmap τ hM
  refine ⟨R, fun y ↦ ?_⟩
  filter_upwards [hR y] with z hz
  refine hz.trans ?_
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
    rfl
  · rw [indicator_of_notMem hzK, hτK z hzK]
    rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
/-- **The disc target → polygon target transplant.** -/
theorem exists_polygonTarget (hS : S.Valid d) {τ : ℂ → E →L[ℝ] V} (hτ : ContinuousOn τ d.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) (hτK : ∀ z ∉ K, τ z = 0) :
    ∃ Q : DiscLp E ((4 : ℝ≥0) : ℝ≥0∞) →L[ℝ] PolygonLp (V := V) S 4,
      ∀ y, (Q y : ℂ → V) =ᵐ[S.measure] fun z ↦ τ z (y z) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hM : MemLp (K.indicator τ) ∞ S.measure :=
    memLp_top_indicator_clm hK S.measure (hτ.mono hKd)
  obtain ⟨c, hc, hle⟩ := exists_polygonMeasure_le_disc hS hK hKd
  have hmap : (S.measure.restrict K).map id ≤ c • discMeasure := by
    rw [Measure.map_id]
    exact hle
  obtain ⟨R, hR⟩ := exists_localLpCoefficientPullback (p := ((4 : ℝ≥0) : ℝ≥0∞)) S.measure
    discMeasure K hKm id measurable_id hc hmap τ hM
  refine ⟨R, fun y ↦ ?_⟩
  filter_upwards [hR y] with z hz
  refine hz.trans ?_
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
    rfl
  · rw [indicator_of_notMem hzK, hτK z hzK]
    rfl

end JainFirst.Unconditional.Polygon.Caps.Excision
