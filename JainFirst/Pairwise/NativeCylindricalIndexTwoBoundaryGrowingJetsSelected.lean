module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
public import JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail
import all JainFirst.Native.BlockF2TraceBound

/-!
# Physical ambient/frame first jets of the actual selected neck inputs

The selected strip's original all-readout profile and original embedded
frame matrix profile control the full finite feature, including its exact
transverse clock. This is the quantitative closed-width C¹ attachment,
not a new choice of section, chart, frame or positive weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 GrowingJets
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "S" => Floer.closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

section Original
variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W) (u : C(Square,M))
  (F : CobordismFixedBoundaryAmbientFrame i u)

/-- The actual stationary feature uses the exact transverse clock and
the literal original ambient-frame value at the selected end. -/
def originalLimitFeature (positive : Bool) (t : ℝ) : CobordismFixedBoundaryFeatures E W :=
  (t,i (u (side positive,mid)),F.matrix (side positive,mid))

theorem contDiff_originalLimitFeature (positive : Bool) :
    ContDiff ℝ ∞ (originalLimitFeature i u F positive) :=
  contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)

theorem fderiv_originalLimitFeature (positive : Bool) (t : ℝ) :
    (fderiv ℝ (originalLimitFeature i u F positive) t).comp dt = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 := by
  have hd : HasFDerivAt (originalLimitFeature i u F positive)
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ t)
  rw [hd.fderiv]
  ext x <;> rfl

/-- Exact first-jet decay of the original physical feature, projected
straight from the selected readout and frame; no section background is
supplied independently. -/
theorem originalFeatureJet_exp_limit
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) S)
    (positive : Bool) {r : ℝ}
    (hRead : CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side positive,mid)) (!positive) r)
    (hFrame : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖(χ (s,t),fderivWithin ℝ χ S (s,t)) -
        (originalLimitFeature i u F positive t,
          (fderiv ℝ (originalLimitFeature i u F positive) t).comp dt)‖ ≤ B * Real.exp (-r * |s|) := by
  intro χ₀
  simp only [fderiv_originalLimitFeature]
  let f := i ∘ stripMap u
  let m := stripMap F.matrix
  let fa := i (u (side positive, mid))
  let ma := F.matrix (side positive, mid)
  let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
  have hf : ContDiffOn ℝ ∞ f S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hm : ContDiffOn ℝ ∞ m S := F.matrix_smooth
  have hEq : EqOn χ (fun z ↦ (z.2, f z, m z)) S := by
    intro z hz
    change ((chordParameter z.2).val, f z, m z) = (z.2, f z, m z)
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz)) rfl
  have hRead' : ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖f (s, t) - fa‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B, hB, h⟩ := hRead.firstJet i i.contMDiff hu
    refine ⟨B, hB, ?_⟩
    cases positive <;> exact h.mono (fun _ hs t ht ↦ (hs t ht).2)
  obtain ⟨B, hB, hF⟩ := hRead'
  obtain ⟨K, hK, hM⟩ := hFrame.2
  refine ⟨B + K, add_pos hB hK, ?_⟩
  filter_upwards [hF, hM] with s hFs hMs t ht
  let z : Point := (s, t)
  let Df := fderivWithin ℝ f S z
  let Dm := fderivWithin ℝ m S z
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  let ρ := Real.exp (-r * |s|)
  let b := B * ρ
  let k := K * ρ
  have hb : 0 ≤ b := mul_nonneg hB.le (Real.exp_nonneg _)
  have hk : 0 ≤ k := mul_nonneg hK.le (Real.exp_nonneg _)
  have hDf : ‖Df‖ ≤ b := (le_add_of_nonneg_left (norm_nonneg _)).trans (hFs t ht)
  have hDm : ‖Dm‖ ≤ k := (le_add_of_nonneg_left (norm_nonneg _)).trans (hMs t ht)
  have hVf : ‖f z - fa‖ ≤ b := (le_add_of_nonneg_right (norm_nonneg _)).trans (hFs t ht)
  have hVm : ‖m z - ma‖ ≤ k := (le_add_of_nonneg_right (norm_nonneg _)).trans (hMs t ht)
  have hD : fderivWithin ℝ χ S z = L.prod (Df.prod Dm) := by
    rw [fderivWithin_congr' hEq ht]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hf.differentiableOn (by simp)) z ht).hasFDerivWithinAt.prodMk
        ((hm.differentiableOn (by simp)) z ht).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z ht)
  have hSub : L.prod (Df.prod Dm) - L.prod 0 = (0 : Point →L[ℝ] ℝ).prod (Df.prod Dm) := by
    apply ContinuousLinearMap.ext
    intro w
    change (L w, Df w, Dm w) - (L w, 0, 0) = (0, Df w, Dm w)
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  have hSum : (B + K) * Real.exp (-r * |s|) = b + k := add_mul _ _ _
  change ‖(χ z, fderivWithin ℝ χ S z) - ((t, fa, ma), L.prod 0)‖ ≤ _
  rw [hD, hEq ht]
  change ‖((t, f z, m z), L.prod (Df.prod Dm)) - ((t, fa, ma), L.prod 0)‖ ≤ _
  rw [Prod.mk_sub_mk, hSub, hSum]
  simp only [ContinuousLinearMap.opNorm_prod, Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero, max_le_iff]
  exact ⟨⟨add_nonneg hb hk, hVf.trans (le_add_of_nonneg_right hk), hVm.trans (le_add_of_nonneg_left hb)⟩,
    add_nonneg hb hk, hDf.trans (le_add_of_nonneg_right hk), hDm.trans (le_add_of_nonneg_left hb)⟩

/-- Actual selected positive-rate tails converge in the exact closed
strip first jet, at all t including both physical boundary traces. -/
theorem originalFeatureJet_tendsto_limit
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) S)
    (positive : Bool) {r : ℝ} (hr : 0 < r)
    (hRead : CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side positive,mid)) (!positive) r)
    (hFrame : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
    let l := originalLimitFeature i u F positive
    ∀ ε > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖χ (s,t) - l t‖ < ε ∧ ‖fderivWithin ℝ χ S (s,t) - (fderiv ℝ l t).comp dt‖ < ε := by
  intro χ l ε hε
  obtain ⟨B,hB,hTail⟩ := originalFeatureJet_exp_limit i u F hu positive hRead hFrame
  have hExp : Tendsto (fun s : ℝ ↦ B * Real.exp (-r * |s|)) (tail positive) (𝓝 0) := by
    simpa only [mul_zero] using (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive).const_mul B
  filter_upwards [hTail,hExp.eventually (gt_mem_nhds hε)] with s hT hs t ht
  have h := (hT t ht).trans_lt hs
  change max ‖χ (s,t)-l t‖ ‖fderivWithin ℝ χ S (s,t)-(fderiv ℝ l t).comp dt‖ < ε at h
  exact max_lt_iff.mp h

/-- The stationary finite feature agrees with the literal endpoint face
of its own original compact tube. No extension changes t on [0,1]. -/
theorem originalLimitFeature_eq_face
    (positive : Bool) (hEnd : ∀ t : ChordInterval, u (side positive,t) = u (side positive,mid))
    {r : ℝ} (hFrame : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)))
    (t : ℝ) (ht : t ∈ Width) :
    originalLimitFeature i u F positive t =
      cobordismFixedBoundaryFeature i u F.matrix (side positive,chordParameter t) := by
  change (t,i (u (side positive,mid)),F.matrix (side positive,mid)) =
    ((chordParameter t).val,i (u (side positive,chordParameter t)),F.matrix (side positive,chordParameter t))
  rw [hEnd (chordParameter t),hFrame.1 (chordParameter t)]
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ht)).symm rfl
end Original

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max =>
  (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundaryGrowingJetsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))

local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Features" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "PairFeature" => (Features × Features × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "inc" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "fam" => family D j₀ j₁ hRange₀ hRange₁ selection
local notation "featureOf" u:max =>
  cobordismFixedBoundaryFeature inc (Floer.Strip.map u)
    (CobordismFixedBoundaryAmbientFrame.matrix
      (MixedStageCobordismRelativeUniformStripFamily.frame (fam u)))
local notation "physicalOf" u:max =>
  cobordismFixedBoundary_physicalFeatures inc (Floer.Strip.map u)
    (CobordismFixedBoundaryAmbientFrame.matrix
      (MixedStageCobordismRelativeUniformStripFamily.frame (fam u)))

/-- The selected original component profiles supply one compact range for
all actual growing-neck finite feature jets, at the same fixed trimmed
geometry. No separately supplied jet or decay premise remains. -/
theorem exists_selected_compact_growingNeck_timedJets
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {eL eR : Fibre ≃L[ℝ] Fibre} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall (featureOf u) (featureOf v) F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart) :
    ∃ (K : Set TimedJet) (T : ℝ), IsCompact K ∧ 0 ≤ T ∧
      (∀ q ∈ K, q.2.1 ∈ N.features) ∧
      ∀ ℓ : ℝ, ∀ z ∈ S, |z.1| ≤ ℓ-T → actualTimedJet (physicalOf u) (physicalOf v) ℓ z ∈ K := by
  let : NormedSpace ℝ Features := inferInstance
  let : NormedSpace ℝ PairFeature := inferInstance
  let : FiniteDimensional ℝ Fibre := inferInstance
  let : FiniteDimensional ℝ Ambient := inferInstance
  let : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) :=
    ContinuousLinearMap.finiteDimensional (𝕜 := ℝ) (E := Fibre) (F := Ambient)
  let : FiniteDimensional ℝ (Ambient × (Fibre →L[ℝ] Ambient)) := Module.Finite.prod
  let : FiniteDimensional ℝ Features := Module.Finite.prod
  let : FiniteDimensional ℝ (Features × ℝ) := Module.Finite.prod
  let : FiniteDimensional ℝ PairFeature := Module.Finite.prod
  let : NormedSpace ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.toNormedSpace
  let : Module ℝ (Point →L[ℝ] PairFeature) :=
    (inferInstance : NormedSpace ℝ (Point →L[ℝ] PairFeature)).toModule
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) :=
    ContinuousLinearMap.finiteDimensional (𝕜 := ℝ) (E := Point) (F := PairFeature)
  let : ProperSpace PairFeature := FiniteDimensional.proper ℝ PairFeature
  let : ProperSpace (Point →L[ℝ] PairFeature) :=
    FiniteDimensional.proper ℝ (Point →L[ℝ] PairFeature)
  let : ProperSpace (PairFeature × (Point →L[ℝ] PairFeature)) := prod_properSpace
  let : ProperSpace TimedJet := prod_properSpace
  let L := fam u
  let R := fam v
  have hU (t : ChordInterval) : u.map (chordFinish,t) = middle.val chordStart :=
    (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hV (t : ChordInterval) : v.map (chordStart,t) = middle.val chordStart :=
    (v.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hFrameL : CobordismFixedBoundaryMatrixProfile L.frame.matrix true (fun s ↦ Real.exp (-r * |s|)) := by
    simpa only [L.profile_rate] using L.profile.matrix true
  have hFrameR : CobordismFixedBoundaryMatrixProfile R.frame.matrix false (fun s ↦ Real.exp (-r * |s|)) := by
    simpa only [R.profile_rate] using R.profile.matrix false
  have hReadL : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map)
      (u.map (side true,mid)) (!true) r := by
    rw [← L.profile_rate]
    exact L.profile.readout true
  have hReadR : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map)
      (v.map (side false,mid)) (!false) r := by
    rw [← R.profile_rate]
    exact R.profile.readout false
  apply exists_compact_actualTimedJets_after_fixedTrim (featureOf u) (featureOf v) N
    (physicalOf u) (physicalOf v)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc u.map L.frame u.smooth)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc v.map R.frame v.smooth)
    (originalLimitFeature inc u.map L.frame true) (originalLimitFeature inc v.map R.frame false)
    (contDiff_originalLimitFeature inc u.map L.frame true) (contDiff_originalLimitFeature inc v.map R.frame false)
  · intro t ht
    exact originalLimitFeature_eq_face inc u.map L.frame true (fun t ↦ (hU t).trans (hU mid).symm) hFrameL t ht
  · intro t ht
    exact originalLimitFeature_eq_face inc v.map R.frame false (fun t ↦ (hV t).trans (hV mid).symm) hFrameR t ht
  · exact originalFeatureJet_tendsto_limit inc u.map L.frame u.smooth true
      (show 0 < r from L.profile_rate ▸ L.profile.rate_pos) hReadL hFrameL
  · exact originalFeatureJet_tendsto_limit inc v.map R.frame v.smooth false
      (show 0 < r from R.profile_rate ▸ R.profile.rate_pos) hReadR hFrameR

/-- The original A has a common displaced moving-frame coefficient
bound on the whole actual growing neck. The compact set and trim are
constructed from the same original selected strip/frame profiles, and
the unchanged actual radius and common chart validity come from N. -/
theorem exists_selected_growingNeck_timed_coefficient_bound
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {eL eR : Fibre ≃L[ℝ] Fibre} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall (featureOf u) (featureOf v) F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hChart : ball (0 : Fibre) rChart ⊆ ψ.target) :
    let Φ := compactChordSplice F₀ F₁ eL eR
    let J := cobordismFixedBoundary_endComplex A ψ
    ∃ T ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ ℓ : ℝ, ∀ z ∈ S, |z.1| ≤ ℓ-T →
        let q := actualTimedJet (physicalOf u) (physicalOf v) ℓ z
        ∀ x y : Fibre, x ∈ ball 0 (N.radius/2) → y ∈ ball 0 (N.radius/2) →
          ‖TimedCoefficients.principal Φ J (q,x)-TimedCoefficients.principal Φ J (q,y)‖ ≤ C*‖x-y‖ ∧
          ‖fiberHadamardFactor (TimedCoefficients.zeroth Φ J) (q,x)-
            fiberHadamardFactor (TimedCoefficients.zeroth Φ J) (q,y)‖ ≤ C*‖x-y‖ := by
  intro Φ J
  obtain ⟨K,T,hK,hT,hFeatures,hCapture⟩ :=
    exists_selected_compact_growingNeck_timedJets D j₀ j₁ hRange₀ hRange₁ selection hZero u v N
  obtain ⟨C,hC,hBound⟩ := TimedCoefficients.exists_original_chart_timed_splice_fibre_lipschitz
    A ψ N hChart hK hFeatures
  exact ⟨T,hT,C,hC,fun ℓ z hz hTrim ↦ hBound _ (hCapture ℓ z hz hTrim)⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_compact_growingNeck_timedJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_compact_growingNeck_timedJets

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_growingNeck_timed_coefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_growingNeck_timed_coefficient_bound

