module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadback
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Analysis.ContinuousShiftRoot
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected components receive independent short physical returns. -/
theorem reversePhase_shift_geometry (c ℓ a b : ℝ) :
    let c' := c+(a+b)/2
    let ℓ' := ℓ+(b-a)/2
    c'-ℓ' = c-ℓ+a ∧ c'+ℓ' = c+ℓ+b ∧
      |c'-c| ≤ (|a|+|b|)/2 ∧ |ℓ'-ℓ| ≤ (|a|+|b|)/2 := by
  intro c' ℓ'
  have hc : c'-c = (a+b)/2 := by dsimp [c']; ring
  have hℓ : ℓ'-ℓ = (b-a)/2 := by dsimp [ℓ']; ring
  refine ⟨by dsimp [c',ℓ']; ring, by dsimp [c',ℓ']; ring, ?_, ?_⟩
  · rw [hc,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [abs_add_le a b]
  · rw [hℓ,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [abs_sub b a]

/-- No continuity of a selected varying completed inverse is used. -/
theorem exists_reversePhase_two_returns
    {Y : Type} [TopologicalSpace Y]
    (pL pR : ℝ → Y → ℝ)
    (hCL : Continuous (uncurry pL)) (hCR : Continuous (uncurry pR))
    (hDL : Continuous (fun p : ℝ × Y ↦ deriv (fun s ↦ pL s p.2) p.1))
    (hDR : Continuous (fun p : ℝ × Y ↦ deriv (fun s ↦ pR s p.2) p.1))
    {u v : Y} (hu : pL 0 u = 0) (hv : pR 0 v = 0)
    (hu' : HasDerivAt (fun s ↦ pL s u) 1 0) (hv' : HasDerivAt (fun s ↦ pR s v) 1 0)
    (mL mR : ℕ → Y) (hmL : Tendsto mL atTop (𝓝 u)) (hmR : Tendsto mR atTop (𝓝 v)) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, pL (a n) (mL n) = 0 ∧ pR (b n) (mR n) = 0 := by
  obtain ⟨_,_,UL,hUL,huL,a,ha,ha0,haRoot⟩ :=
    exists_continuous_unique_small_shift pL hCL hDL hu (by rw [hu'.deriv]; norm_num)
  obtain ⟨_,_,UR,hUR,hvR,b,hb,hb0,hbRoot⟩ :=
    exists_continuous_unique_small_shift pR hCR hDR hv (by rw [hv'.deriv]; norm_num)
  have heL := hmL.eventually (hUL.mem_nhds huL)
  have heR := hmR.eventually (hUR.mem_nhds hvR)
  have htL : Tendsto mL atTop (𝓝[UL] u) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within mL hmL heL
  have htR : Tendsto mR atTop (𝓝[UR] v) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within mR hmR heR
  refine ⟨a ∘ mL,b ∘ mR,?_,?_,?_⟩
  · simpa only [ha0] using (ha u huL).tendsto.comp htL
  · simpa only [hb0] using (hb v hvR).tendsto.comp htR
  · filter_upwards [heL,heR] with n hnL hnR
    exact ⟨(haRoot _ hnL).2.1,(hbRoot _ hnR).2.1⟩

section ComponentProbe

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(ChordInterval × ChordInterval,M)}
  {F : CobordismFixedBoundaryAmbientFrame i u}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}

@[expose] def reverseProbePhase (k : Point × W → ℝ) (r : ℝ) (m : C(Point,M)) : ℝ :=
  stripShiftIntegral k ds (i ∘ m) r

omit [IsManifold I ∞ M] in
/-- The selected forward test defines a physical scalar with exactly its retained slope. -/
theorem exists_reverseComponentProbe
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip)
    (P : InteriorPhaseTest E)
    (hNorm : (∫ z, P.cutoff z * P.covector (cobordismFixedBoundary_longitudinalField u F.frame z)) = 1) :
    ∃ (k : Point × W → ℝ) (σ : ℝ), 0 < σ ∧
      (∀ z y, z ∉ tsupport P.cutoff → k (z,y) = 0) ∧
      (∀ z v, v ∈ ball (0:E) σ →
        k (z,i (T.tube ((stripParameter z.1,chordParameter z.2),v))) = P.cutoff z * P.covector v) ∧
      Continuous (uncurry (reverseProbePhase (i := i) k)) ∧
      Continuous (fun p : ℝ × C(Point,M) ↦ deriv (fun s ↦ reverseProbePhase (i := i) k s p.2) p.1) ∧
      let u₀ : C(Point,M) := ⟨stripMap u,SpatialStripTube.continuous_stripMap u⟩
      reverseProbePhase (i := i) k 0 u₀ = 0 ∧
        HasDerivAt (fun s ↦ reverseProbePhase (i := i) k s u₀) 1 0 := by
  let β := P.cutoff
  let ℓ := P.covector
  have hβS := P.interior
  obtain ⟨ρ,σ,U,Q,hρ,hσ,_,hU,hFeat,hQ,hQ₀,hRecover,hQd⟩ :=
    exists_mixedStageCobordismRelativePhaseCoordinates F T
  obtain ⟨K,hK,hKS,hKQ⟩ := exists_mixedStageCobordismRelativePhaseKernel F hu
    β P.smooth hβS ℓ hρ U hU hFeat Q hQ
  let feature := cobordismFixedBoundaryFeature i u F.matrix
  let p (z : Point) := (stripParameter z.1,chordParameter z.2)
  let c : Point → W := i ∘ stripMap u
  let v (m : C(Point,M)) : Point → W := i ∘ m
  let u₀ : C(Point,M) := ⟨stripMap u,SpatialStripTube.continuous_stripMap u⟩
  have hc : ContDiffOn ℝ ∞ c closedStrip := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hClosedNhd {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hy ↦ Ioo_subset_Icc_self hy)
  have hv : Continuous (uncurry v) := i.contMDiff.continuous.comp continuous_eval
  have hDiag (z : Point) : K (z,c z) = 0 := by
    have hz : ‖c z - i (stripMap u z)‖ < ρ / 2 := by simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feature (p z),c z - c z)) = 0
    rw [sub_self,hQ₀,map_zero,mul_zero]
  let ξ := cobordismFixedBoundary_longitudinalField u F.frame
  have hPhys (z : Point) (hz : z ∈ openStrip) : fderiv ℝ c z ds = F.matrix (p z) (ξ z) := by
    have hu := (hu z (Ioo_subset_Icc_self hz)).contMDiffAt (hClosedNhd hz)
    have he := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp)) ds
    rw [mfderiv_eq_fderiv] at he
    change fderiv ℝ c z ds = _ at he
    have hx : ξ z = (F.frame (p z)).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u) z ds) :=
      cobordismFixedBoundary_longitudinalField_eq_open u F.frame hz
    rw [hx,F.matrix_eq,ContinuousLinearEquiv.apply_symm_apply]
    exact he
  have hTS : tsupport K ⊆ (tsupport β) ×ˢ (univ : Set W) :=
    (isClosed_closure.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun q hq ↦ hKS q.1 q.2 (fun hs ↦ hq ⟨hs,mem_univ _⟩))
  have hId (z : Point) : fderiv ℝ K (z,c z) (-ds,0) = β z * ℓ (ξ z) := by
    by_cases hzS : z ∈ tsupport β
    · have hz := hβS hzS
      let J := fderiv ℝ K (z,c z)
      let w (a : ℝ) := z + a • ds
      have hw₀ : w 0 = z := by simp [w]
      have hw : HasDerivAt w ds 0 := by
        let L := ContinuousLinearMap.toSpanSingleton ℝ ds
        simpa [L,w] using (L.hasFDerivAt.const_add z : HasFDerivAt _ L (0 : ℝ)).hasDerivAt
      have hc₀ := hc.contDiffAt (hClosedNhd hz)
      have hcw := (hc₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm
      have hK₀ : HasFDerivAt K J (z,c z) := (hK.differentiable (by simp) _).hasFDerivAt
      have hVert := hK₀.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) z).prodMk hcw)
        (Prod.ext rfl (congrArg c hw₀.symm))
      have hd := hK₀.comp_hasDerivAt_of_eq 0 (hw.prodMk hcw) (Prod.ext hw₀.symm (congrArg c hw₀.symm))
      have hconst : (fun a : ℝ ↦ K (w a,c (w a))) = fun _ ↦ 0 := funext fun a ↦ hDiag (w a)
      have hDzero : HasDerivAt (fun a : ℝ ↦ K (w a,c (w a))) 0 0 := by
        rw [hconst]
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hJV : J (ds,fderiv ℝ c z ds) = 0 := hd.unique hDzero
      have hJa : J (-ds,0) = J (0,fderiv ℝ c z ds) := by
        have hAdd : (ds,fderiv ℝ c z ds) + (-ds,(0 : W)) = (0,fderiv ℝ c z ds) := by simp
        rw [← hAdd,map_add,hJV,zero_add]
      have hdQ : DifferentiableAt ℝ (fun y : W ↦ Q (feature (p z),y)) 0 := by
        have hp₀ : (feature (p z),(0 : W)) ∈ U ×ˢ ball (0 : W) ρ :=
          ⟨hFeat (mem_range_self (p z)),mem_ball_self hρ⟩
        exact (((hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp₀)).comp (0 : W)
          (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
      have hQc := hdQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hcw.sub_const (c z)) (by simp [hw₀])
      have hComp := ℓ.hasFDerivAt.comp_hasDerivAt 0 hQc
      have hNorm' : HasDerivAt (fun a : ℝ ↦ ℓ (Q (feature (p z),c (w a) - c z)))
          (ℓ (ξ z)) 0 := by
        change HasDerivAt (fun a : ℝ ↦ ℓ (Q (feature (p z),c (w a) - c z)))
          (ℓ (fderiv ℝ (fun y : W ↦ Q (feature (p z),y)) 0 (fderiv ℝ c z ds))) 0 at hComp
        rw [hPhys z hz,hQd] at hComp
        exact hComp
      have hvnear : ∀ᶠ a in 𝓝 (0 : ℝ), ‖c (w a) - c z‖ < ρ / 2 := by
        have hCw : ContinuousAt (fun a : ℝ ↦ ‖c (w a) - c z‖) 0 :=
          (hcw.continuousAt.sub continuousAt_const).norm
        have h₀ : ‖c (w 0) - c z‖ < ρ / 2 := by simpa [hw₀] using half_pos hρ
        exact hCw (isOpen_Iio.mem_nhds h₀)
      have heq : (fun a ↦ K (z,c (w a))) =ᶠ[𝓝 (0 : ℝ)]
          (fun a ↦ β z * ℓ (Q (feature (p z),c (w a) - c z))) := by
        filter_upwards [hvnear] with a ha
        exact hKQ z (c (w a)) ha
      exact hJa.trans (hVert.unique ((hNorm'.const_mul (β z)).congr_of_eventuallyEq heq))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hzS (hTS h).1),zero_apply,
        image_eq_zero_of_notMem_tsupport hzS,zero_mul]
  obtain ⟨hCont,hContD,hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) P.compact.isCompact hKS ds v hv
  refine ⟨K,σ,hσ,hKS,?_,hCont,?_,?_⟩
  · intro z y hy
    obtain ⟨hb,hr⟩ := hRecover (p z) y hy
    exact (hKQ z _ hb).trans (congrArg (fun w : E ↦ β z * ℓ w) hr)
  · exact hContD.congr fun p ↦ (hDeriv p.1 p.2).deriv.symm
  · refine ⟨?_,?_⟩
    · simp only [reverseProbePhase,stripShiftIntegral,zero_smul,add_zero]
      change (∫ z, K (z,c z)) = 0
      simp only [hDiag,integral_zero]
    · have h := hDeriv 0 u₀
      have hOne : (∫ z, fderiv ℝ K (z - (0:ℝ) • ds,v u₀ z) (-ds,0)) = 1 := by
        simp only [zero_smul,sub_zero]
        change (∫ z, fderiv ℝ K (z,c z) (-ds,0)) = 1
        simp_rw [hId]
        exact hNorm
      rw [hOne] at h
      exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
/-- The actual weighted source covector is exactly its physical observation on the component plateau. -/
theorem reverseProbePhase_eq_sourceFunctional_on_plateau
    (P : InteriorPhaseTest E) (k : Point × W → ℝ) {σ : ℝ}
    (hkOff : ∀ z y, z ∉ tsupport P.cutoff → k (z,y) = 0)
    (hkRead : ∀ z v, v ∈ ball (0:E) σ →
      k (z,i (T.tube ((stripParameter z.1,chordParameter z.2),v))) = P.cutoff z * P.covector v)
    {δ : ℝ} (hδ : 0 ≤ δ) {planes : Bool → ℝ → Submodule ℝ E}
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4) (hx : x ∈ U.region)
    (a : ℝ) (e : E ≃L[ℝ] E)
    (hPlateau : ∀ z ∈ tsupport P.cutoff,
      ∀ v ∈ ball (0:E) U.radius,
        U.tube (z-(a,0),v) =
          T.tube ((stripParameter z.1,chordParameter z.2),e v))
    (hSmall : ∀ z ∈ tsupport P.cutoff,
      e (U.fullBoundedValue x (z-(a,0))) ∈ ball (0:E) σ) :
    reverseProbePhase (i := i) k (-a)
        ⟨stripMap (U.map x),SpatialStripTube.continuous_stripMap (U.map x)⟩ =
      P.sourceFunctional hδ a e x := by
  let f (z : Point) := P.cutoff z * P.covector (e (U.fullBoundedValue x (z-(a,0))))
  have hShift :
      (∫ z, P.cutoff (z+(a,0)) * P.covector (e (U.fullBoundedValue x z)) ∂ν) =
        ∫ z, f z ∂ν := by
    have hMeas : MeasurableEmbedding (fun z : Point ↦ z+(a,0)) :=
      (Homeomorph.addRight ((a,0):Point)).measurableEmbedding
    simpa only [f,add_sub_cancel_right] using
      (measurePreserving_nativeStripShift a).integral_comp hMeas f
  change _ = P.ambientFunctional δ hδ a e x.val
  have hTubeApply : P.ambientFunctional δ hδ a e x.val =
      ∫ z, P.cutoff (z + (a, 0)) * P.covector (e (U.fullBoundedValue x z)) ∂ν := by
    rw [P.ambientFunctional_apply]
    apply integral_congr_ae
    filter_upwards [U.fullBoundedValue_ae x] with z hz
    rw [hz, map_smul, map_smul, smul_eq_mul]
  rw [hTubeApply,hShift]
  have hEq (z : Point) :
      k (z,i (stripMap (U.map x) (z+(-a) • ds))) = f z := by
    by_cases hz : z ∈ tsupport P.cutoff
    · have hShiftEq : z+(-a) • ds = z-(a,0) := by ext <;> simp [sub_eq_add_neg]
      have hclosed : z-(a,0) ∈ closedStrip := by
        have hwidth : z.2 ∈ Ioo (0:ℝ) 1 := P.interior hz
        change z.2 - 0 ∈ Icc (0:ℝ) 1
        rw [sub_zero]
        exact Ioo_subset_Icc_self hwidth
      have hb : U.fullBoundedValue x (z-(a,0)) ∈ ball (0:E) U.radius := by
        rw [U.fullBoundedValue_apply]
        exact U.value_ball hx _
      rw [hShiftEq,U.stripMap_eq_tube_fullBoundedValue hx hclosed,
        hPlateau z hz _ hb,hkRead z _ (hSmall z hz)]
    · rw [hkOff z _ hz]
      simp only [f,image_eq_zero_of_notMem_tsupport hz,zero_mul]
  change (∫ z, k (z,i (stripMap (U.map x) (z+(-a) • ds)))) = _
  simp_rw [hEq]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    have hz' : z ∉ tsupport P.cutoff := fun h ↦ hz (P.interior h)
    simp only [f,image_eq_zero_of_notMem_tsupport hz',zero_mul])).symm

end ComponentProbe

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reversePhase_shift_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reversePhase_shift_geometry

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reversePhase_two_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reversePhase_two_returns

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseComponentProbe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseComponentProbe

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbePhase_eq_sourceFunctional_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbePhase_eq_sourceFunctional_on_plateau
