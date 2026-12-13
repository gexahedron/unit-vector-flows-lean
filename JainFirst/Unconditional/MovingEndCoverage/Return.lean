module

public import JainFirst.Unconditional.MovingEndCoverage.Phase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Translation has unit derivative for the phase with the very same covector field. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingEndCoverage
open ContinuationPhaseNormalization

open Floer Floer.V4 NativeInterface.V2 Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
  (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞

/-- The literal original strip belongs to the domain of its fixed physical
phase, and that same phase vanishes there. -/
theorem variable_phase_centre
    (S : SpatialStripTube I (M := M) δ planes) (β : Point → ℝ)
    (hInterior : tsupport β ⊆ openStrip) (ℓ : Point → E →L[ℝ] ℝ) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z) :
    physicalReadback u.map ∈ referenceDomain β C a₀ ∧
      variablePhase β ℓ C a₀ (physicalReadback u.map) = 0 := by
  have hInv (z : Point) (hz : z ∈ tsupport β) :
      (z - (a₀, 0), stripMap u.map z) ∈ C.target ∧
        C.symm (z - (a₀, 0), stripMap u.map z) = (z - (a₀, 0), 0) := by
    have hs : (z - (a₀, 0), (0 : E)) ∈ C.source := by
      rw [hSource]
      exact ⟨by simpa only [openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero]
          using hInterior hz,
        mem_ball_self S.radius_pos⟩
    have he : C (z - (a₀, 0), (0 : E)) =
        (z - (a₀, 0), stripMap u.map z) := by
      rw [hGraph]
      exact Prod.ext rfl (hCentre z hz)
    exact ⟨he ▸ C.map_source hs, he ▸ C.left_inv hs⟩
  constructor
  · intro z hz
    simpa only [physicalReadback, ContinuousMap.coe_mk] using (hInv z hz).1
  · change (∫ z in tsupport β, β z * ℓ z
      ((C.symm (z - (a₀, 0), physicalReadback u.map z)).2)
      ∂(volume.restrict openStrip)) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (isClosed_tsupport β).measurableSet] with z hz
    simp only [physicalReadback, ContinuousMap.coe_mk, (hInv z hz).2,
      map_zero, mul_zero, Pi.zero_apply]

/-- The physical reference phase has derivative one under positive physical
translation of its original strip. All tubular data and the offset are kept. -/
theorem variable_phase_hasDerivAt
    (S : SpatialStripTube I (M := M) δ planes) (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : Point → E →L[ℝ] ℝ) (hℓ : ContDiffOn ℝ ∞ ℓ (tsupport β)) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ z
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1) :
    HasDerivAt (fun t : ℝ ↦ variablePhase β ℓ C a₀
        (physicalTranslate (-t) (physicalReadback u.map))) 1 0 := by
  let m₀ := physicalReadback u.map
  let dom := referenceDomain β C a₀
  let U : Set ℝ := {t | physicalTranslate (-t) m₀ ∈ dom}
  have hRead : Continuous (fun t : ℝ ↦ physicalTranslate (-t) m₀) :=
    continuous_physicalTranslate.comp (continuous_neg.prodMk continuous_const)
  have hU : IsOpen U := (referenceDomain_isOpen β hCompact C a₀).preimage hRead
  have hU₀ : (0 : ℝ) ∈ U := by
    simpa only [U, mem_ofPred_eq, neg_zero, physicalTranslate_zero] using
      (variable_phase_centre S β hInterior ℓ C hSource hGraph u a₀ hCentre).1
  have hReading (t : ℝ) (z : Point) :
      physicalTranslate (-t) m₀ z = stripMap u.map (z + (t, 0)) := by
    simp only [physicalTranslate_apply, m₀, physicalReadback, ContinuousMap.coe_mk]
    congr 1
    ext <;> simp [sub_eq_add_neg]
  let F (t : ℝ) (z : Point) : ℝ := β z *
    ℓ z (C.symm (z - (a₀, 0), stripMap u.map (z + (t, 0)))).2
  have hTarget : MapsTo
      (fun p : ℝ × Point ↦ (p.2 - (a₀, 0), stripMap u.map (p.2 + (p.1, 0))))
      (U ×ˢ tsupport β) C.target := by
    intro p hp
    have hh := hp.1 p.2 hp.2
    simpa only [hReading] using hh
  have hShift : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2 + (p.1, (0 : ℝ))) :=
    contDiff_snd.add (contDiff_fst.prodMk contDiff_const)
  have hShiftMaps : MapsTo (fun p : ℝ × Point ↦ p.2 + (p.1, (0 : ℝ)))
      (U ×ˢ tsupport β) closedStrip := by
    intro p hp
    simpa only [closedStrip, Set.mem_ofPred_eq, Prod.snd_add, add_zero] using
      Ioo_subset_Icc_self (hInterior hp.2)
  have hNative := u.smooth.comp hShift.contMDiff.contMDiffOn hShiftMaps
  have hAug : ContMDiffOn 𝓘(ℝ, ℝ × Point) (ModelWithCorners.prod IP I) ∞
      (fun p : ℝ × Point ↦ (p.2 - (a₀, 0), stripMap u.map (p.2 + (p.1, 0))))
      (U ×ˢ tsupport β) :=
    (contDiff_snd.sub contDiff_const).contMDiff.contMDiffOn.prodMk hNative
  have hInverse := C.symm.contMDiffOn.comp hAug hTarget
  have hCoord : ContDiffOn ℝ ∞
      (fun p : ℝ × Point ↦ (C.symm
        (p.2 - (a₀, 0), stripMap u.map (p.2 + (p.1, 0)))).2)
      (U ×ˢ tsupport β) :=
    (contMDiff_snd.comp_contMDiffOn hInverse).contDiffOn
  have hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ tsupport β) :=
    ((hβ.comp contDiff_snd).contDiffOn.mul
      ((hℓ.comp contDiff_snd.contDiffOn
        (show MapsTo (@Prod.snd ℝ Point) (U ×ˢ tsupport β) (tsupport β)
          from fun _ hp ↦ hp.2)).clm_apply hCoord)).of_le (by simp)
  have hSlice : ContinuousOn
      (fun z ↦ fderiv ℝ (fun t ↦ F t z) 0) (tsupport β) :=
    ((hF.fderiv_left hU (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz ↦ ⟨hU₀, hz⟩)
  have hInt : IntegrableOn
      (fun z : Point ↦ fderiv ℝ (fun t ↦ F t z) 0) (tsupport β) :=
    hSlice.integrableOn_compact hCompact.isCompact
  have hFD := hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure Point))
    (f := F) (u := U) (k := tsupport β) (s := tsupport β)
    (hU.mem_nhds hU₀) hCompact.isCompact hCompact.isCompact.measure_lt_top.ne
    (Subset.rfl) hF
  have hD := hFD.hasDerivAt
  change HasDerivAt (fun t ↦ ∫ z in tsupport β, F t z)
    ((∫ z in tsupport β, fderiv ℝ (fun t ↦ F t z) 0) 1) 0 at hD
  rw [ContinuousLinearMap.integral_apply hInt] at hD
  have hPoint (z : Point) (hz : z ∈ tsupport β) :
      fderiv ℝ (fun t ↦ F t z) 0 1 = β z * ℓ z
        (S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0))) := by
    let d : ℝ := β z * ℓ z
      (S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))
    have hs : HasDerivAt (fun t : ℝ ↦ F t z) d 0 :=
      reference_phase_integrand_hasDerivAt S C hSource hGraph u a₀ z
        (hInterior hz) (hCentre z hz) (β z) (ℓ z)
    calc
      fderiv ℝ (fun t ↦ F t z) 0 1 = ((1 : ℝ →L[ℝ] ℝ).smulRight d) 1 :=
        congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hs.hasFDerivAt.fderiv
      _ = d := by
        change (1 : ℝ) • d = d
        exact one_smul ℝ d
  rw [setIntegral_congr_fun (isClosed_tsupport β).measurableSet hPoint] at hD
  have hNormSupport : (∫ z in tsupport β, β z * ℓ z
      (S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])]
    exact hNorm
  rw [hNormSupport] at hD
  convert hD using 1
  ext t
  simp only [variablePhase]
  rw [Measure.restrict_restrict_of_subset (μ := volume) hInterior]
  apply setIntegral_congr_fun (isClosed_tsupport β).measurableSet
  intro z _
  change β z * ℓ z (C.symm (z - (a₀, 0), physicalTranslate (-t) m₀ z)).2 =
    β z * ℓ z (C.symm (z - (a₀, 0), stripMap u.map (z + (t, 0)))).2
  rw [hReading t z]


theorem exists_variable_returns
    (S : SpatialStripTube I (M := M) δ planes)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hCompact : HasCompactSupport β) (hInterior : tsupport β ⊆ openStrip)
    (ℓ : Point → E →L[ℝ] ℝ) (hℓ : ContDiffOn ℝ ∞ ℓ (tsupport β)) (C : PhaseChart)
    (hSource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (C : Point × E → Point × M) = fun p ↦ (p.1, S.tube p))
    (u : Strip P input output) (a₀ : ℝ)
    (hCentre : ∀ z ∈ tsupport β,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, β z * ℓ z
      (S.frame 0 (z - (a₀, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (m : ℕ → C(Point, M)) (hm : Tendsto m atTop (𝓝 (physicalReadback u.map))) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        physicalTranslate (q n) (m n) ∈ referenceDomain (I := I) β C a₀ ∧
        variablePhase (I := I) β ℓ C a₀ (physicalTranslate (q n) (m n)) = 0 := by
  obtain ⟨hu, hzero⟩ :=
    variable_phase_centre S β hInterior ℓ C hSource hGraph u a₀ hCentre
  exact exists_small_returns_of_normalized_phase
    (referenceDomain (I := I) β C a₀) (referenceDomain_isOpen (I := I) β hCompact C a₀)
    (variablePhase (I := I) β ℓ C a₀)
    (variablePhase_continuousOn (I := I) β hβ.continuous hCompact ℓ hℓ.continuousOn C a₀)
    (physicalReadback u.map) hu hzero
    (variable_phase_hasDerivAt S β hβ hCompact hInterior ℓ hℓ C hSource hGraph
      u a₀ hCentre hNorm) m hm


end JainFirst.Unconditional.MovingEndCoverage
