module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# N5a: translation continuity of the true jets of the fixed strips

Package N5a of the neck-continuity campaign (`research/agents/stage_gluing/neck_continuity/PLAN.md`).

For a strip `w` of a stage of a member of the class with its weight (`StageWeight`), axes `a` with
the stage Hamiltonian and a certified rotation transport `T` of the straightened core of `w`, the
true first jet `mixedStageCompatibleCoreSpatialJetAt G a (ofStrip G w) T` is uniformly continuous
under longitudinal translation on the closed strip (`fixedJetTranslationContinuous`, the frozen
`FixedJetTranslationContinuous G φ`).

* The value slot is `stripMap` of the compact feature map on the compactified square; it is uniformly
  continuous there and `stripParameter` converges at both ends (`stripMap_tails`).
* The derivative slots are `snd × (dR × dJ)`, `R` the raw straightened positions and `J` the
  transport matrices. Both derivatives tend to zero at both ends, uniformly in `t`: the raw
  derivative by the exponential end decay of the strip (base stage: the local factor strips,
  `exists_baseStrip_raw_tails`; height stages: the centred chart tails of `StageWeight`, as in
  `Frames/Neck/HeightStrips.lean`), the matrix derivative by the certified tails of `T`
  (`exists_certified_end_C1`, `exists_certified_end_C1_of_chart`).
* A function continuous on the closed strip and Cauchy along both ends uniformly in `t` is uniformly
  continuous under translation (`exists_translation_dist_le_of_tails`, Heine–Cantor on a compact core).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## Generic translation continuity on the closed strip -/

/-- A function continuous on the closed strip and Cauchy along both ends, uniformly in the width
variable, is uniformly continuous under longitudinal translation. -/
theorem exists_translation_dist_le_of_tails {X : Type} [PseudoMetricSpace X] {g : ℝ × ℝ → X}
    (hg : ContinuousOn g Floer.closedStrip)
    (hTop : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η)
    (hBot : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      dist (g (z + (r, 0))) (g z) ≤ η := by
  obtain ⟨Mp, hMp⟩ := hTop η hη
  obtain ⟨Mm, hMm⟩ := hBot η hη
  have hK : IsCompact (Icc (Mm - 2) (Mp + 2) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKS : Icc (Mm - 2) (Mp + 2) ×ˢ Icc (0 : ℝ) 1 ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hg.mono hKS)) η hη
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, ?_⟩
  rintro r hr ⟨x, t⟩ ht
  have hr1 := abs_le.1 (hr.trans (min_le_right _ _))
  have hrδ : |r| < δ := hr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  have hz : ((x, t) + (r, 0) : ℝ × ℝ) = (x + r, t) := by simp
  rw [hz]
  by_cases hp : Mp + 1 ≤ x
  · exact hMp (x + r) (by linarith [hr1.1]) x (by linarith) t ht'
  by_cases hm : x ≤ Mm - 1
  · exact hMm (x + r) (by linarith [hr1.2]) x (by linarith) t ht'
  replace hp := not_le.1 hp
  replace hm := not_le.1 hm
  refine (hδK (x + r, t) ⟨⟨by linarith [hr1.1], by linarith [hr1.2]⟩, ht'⟩ (x, t)
    ⟨⟨by linarith, by linarith⟩, ht'⟩ ?_).le
  rw [Prod.dist_eq, Real.dist_eq, dist_self, add_sub_cancel_left, max_eq_left (abs_nonneg r)]
  exact hrδ

/-- The pull-back to the strip of a map on the compactified square is Cauchy along both ends,
uniformly in the width variable. -/
theorem stripMap_tails {X : Type} [PseudoMetricSpace X]
    (f : C(ChordInterval × ChordInterval, X)) :
    (∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η) ∧
    (∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η) := by
  have hpair : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x x' t : ℝ,
      dist (stripParameter x) (stripParameter x') < δ →
        dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
    refine ⟨δ, hδ, fun x x' t h ↦ ?_⟩
    refine (hf (a := (stripParameter x, chordParameter t))
      (b := (stripParameter x', chordParameter t)) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h
  constructor
  · intro η hη
    obtain ⟨δ, hδ, hp⟩ := hpair η hη
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 stripParameter_tendsto_atTop) (δ / 2) (half_pos hδ))
    refine ⟨M, fun x hx x' hx' t _ ↦ hp x x' t ?_⟩
    calc dist (stripParameter x) (stripParameter x')
        ≤ dist (stripParameter x) chordFinish + dist (stripParameter x') chordFinish :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hM x hx) (hM x' hx')
      _ = δ := add_halves δ
  · intro η hη
    obtain ⟨δ, hδ, hp⟩ := hpair η hη
    obtain ⟨M, hM⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.1 stripParameter_tendsto_atBot) (δ / 2) (half_pos hδ))
    refine ⟨M, fun x hx x' hx' t _ ↦ hp x x' t ?_⟩
    calc dist (stripParameter x) (stripParameter x')
        ≤ dist (stripParameter x) chordStart + dist (stripParameter x') chordStart :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hM x hx) (hM x' hx')
      _ = δ := add_halves δ

/-! ## The true jet of a straightened core in a transport -/

/-- **Derivative tails** of a straightened core in a transport: the first strip derivatives of the
raw straightened positions and of the transport matrices tend to zero at both ends, uniformly in the
width variable. -/
def JetDerivativeTails {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a)) : Prop :=
  ∀ positive : Bool, ∀ η > (0 : ℝ),
    ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ +
        ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ η

/-- **Jets from derivative tails: translation continuity.** The true jet
`mixedStageCompatibleCoreSpatialJetAt` is uniformly continuous under longitudinal translation on the
closed strip. -/
theorem jet_translation_of_derivativeTails {V E : Type} [Fintype E] (G : Graph V E)
    (a : Dart E → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a)) (hTail : JetDerivativeTails G a m T) :
    ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖mixedStageCompatibleCoreSpatialJetAt G a m T (z + (r, 0)) -
        mixedStageCompatibleCoreSpatialJetAt G a m T z‖ ≤ η := by
  intro η hη
  let f := mixedStageCompatibleCoreSpatialFeatures G a m T
  let feature := mixedStageCompatibleCoreSpatialFeatureMap G a m T
  have hFD : ContDiffOn ℝ ∞ feature Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G a m T
  -- the value slot
  have hval : ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      dist (feature (z + (r, 0))) (feature z) ≤ η := by
    obtain ⟨hT, hB⟩ := stripMap_tails f
    exact exists_translation_dist_le_of_tails (g := stripMap f) hFD.continuousOn hT hB hη
  -- the derivative slots
  let g := fderivWithin ℝ feature Floer.closedStrip
  have hgc : ContinuousOn g Floer.closedStrip :=
    (hFD.of_le (by simp) : ContDiffOn ℝ 1 feature Floer.closedStrip).continuousOn_fderivWithin
      Transport.uniqueDiffOn_closedStrip' le_rfl
  let L : ℝ × ℝ →L[ℝ] RoundGraphSpatialFeature E :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  have hgL : ∀ z ∈ Floer.closedStrip, ‖g z - L‖ ≤
      ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip z‖ +
        ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip z‖ := by
    intro z hz
    change ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T)
      Floer.closedStrip z - L‖ ≤ _
    rw [Transport.fderivWithin_featureMap G a m T hz]
    have hsplit : (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip z).prod
            (fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip z)) - L =
        (0 : ℝ × ℝ →L[ℝ] ℝ).prod
          ((fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip z).prod
            (fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip z)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [L]
    rw [hsplit, ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
      Prod.norm_def, norm_zero]
    exact max_le (by positivity) (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  have hCauchy : ∀ positive : Bool, ∀ η > (0 : ℝ),
      ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g (x, t) - L‖ ≤ η := by
    intro positive η hη
    filter_upwards [hTail positive η hη] with x hx t ht
    exact (hgL (x, t) ht).trans (hx t ht)
  have hpair : ∀ ε x x' t : ℝ, ‖g (x, t) - L‖ ≤ ε / 2 →
      ‖g (x', t) - L‖ ≤ ε / 2 → dist (g (x, t)) (g (x', t)) ≤ ε := by
    intro ε x x' t h h'
    rw [dist_eq_norm]
    calc ‖g (x, t) - g (x', t)‖ = ‖(g (x, t) - L) - (g (x', t) - L)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖g (x, t) - L‖ + ‖g (x', t) - L‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h h'
      _ = ε := add_halves ε
  have hTop : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η := by
    intro η hη
    have h : ∀ᶠ x in (atTop : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ‖g (x, t) - L‖ ≤ η / 2 :=
      hCauchy true (η / 2) (half_pos hη)
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    exact ⟨M, fun x hx x' hx' t ht ↦ hpair η x x' t (hM x hx t ht) (hM x' hx' t ht)⟩
  have hBot : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η := by
    intro η hη
    have h : ∀ᶠ x in (atBot : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ‖g (x, t) - L‖ ≤ η / 2 :=
      hCauchy false (η / 2) (half_pos hη)
    obtain ⟨M, hM⟩ := eventually_atBot.1 h
    exact ⟨M, fun x hx x' hx' t ht ↦ hpair η x x' t (hM x hx t ht) (hM x' hx' t ht)⟩
  -- assembly
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hval
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_translation_dist_le_of_tails hgc hTop hBot hη
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun r hr z hz ↦ ?_⟩
  have e₁ := h₁ r (hr.trans (min_le_left _ _)) z hz
  have e₂ := h₂ r (hr.trans (min_le_right _ _)) z hz
  rw [dist_eq_norm] at e₁ e₂
  have hslot : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 → ‖g (z + (r, 0)) w - g z w‖ ≤ η := fun w hw ↦ by
    change ‖(g (z + (r, 0)) - g z) w‖ ≤ η
    exact ((g (z + (r, 0)) - g z).le_opNorm w).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans e₂)
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  change ‖(feature (z + (r, 0)), g (z + (r, 0)) (1, 0), g (z + (r, 0)) (0, 1)) -
    (feature z, g z (1, 0), g z (0, 1))‖ ≤ η
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk]
  exact norm_prod_le_iff.2 ⟨e₁, norm_prod_le_iff.2 ⟨hslot _ h10, hslot _ h01⟩⟩

/-- **Jets from derivative tails: boundedness.** The true jet is bounded on the closed strip. -/
theorem exists_jet_bound_of_derivativeTails {V E : Type} [Fintype E] (G : Graph V E)
    (a : Dart E → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a)) (hTail : JetDerivativeTails G a m T) :
    ∃ B : ℝ, ∀ z ∈ Floer.closedStrip, ‖mixedStageCompatibleCoreSpatialJetAt G a m T z‖ ≤ B := by
  have hbot : ∀ᶠ x in (atBot : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ +
        ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ 1 :=
    hTail false 1 one_pos
  have htop : ∀ᶠ x in (atTop : Filter ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ +
        ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ 1 :=
    hTail true 1 one_pos
  obtain ⟨BR, -, hBR⟩ := exists_closedStrip_fderivWithin_bound_of_tails
    ((Transport.contDiffOn_rawMap G a m).of_le (by simp))
    ⟨1, hbot.mono fun _ hx t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hx t ht)⟩
    ⟨1, htop.mono fun _ hx t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hx t ht)⟩
  obtain ⟨BJ, -, hBJ⟩ := exists_closedStrip_fderivWithin_bound_of_tails
    (T.matrixMap_smooth.of_le (by simp))
    ⟨1, hbot.mono fun _ hx t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hx t ht)⟩
    ⟨1, htop.mono fun _ hx t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hx t ht)⟩
  have hBJ' : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip z‖ ≤ BJ := hBJ
  exact ⟨3 + BR + BJ, fun z hz ↦ (Transport.norm_jetAt_le G a m T hz).trans
    (by linarith [hBR z hz, hBJ' z hz])⟩

/-- **Derivative tails from raw tails** (the shape of `exists_jetBackground_of_raw_tails`):
exponential `C¹` decay of the raw straightened coordinates at both ends and certified tails of the
transport. -/
theorem jetDerivativeTails_of_raw_tails {V E : Type} [Fintype E] (G : Graph V E)
    (a : Dart E → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (m.straightened a) d)
      (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ p : Dart E → UnitSphere,
      (∀ t, m.straightened a (if positive = true then chordFinish else chordStart, t) = p) ∧
      ∀ d : Dart E, ∃ C > (0 : ℝ),
        ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableWithinAt ℝ (fun z : ℝ × ℝ ↦
            WithLp.ofLp (stripMap (m.straightened a) z d : Vec3)) Floer.closedStrip (x, t) ∧
          ‖WithLp.ofLp (stripMap (m.straightened a) (x, t) d : Vec3) - WithLp.ofLp (p d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp (stripMap (m.straightened a) z d : Vec3))
              Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|)) :
    JetDerivativeTails G a m T := by
  intro positive η hη
  obtain ⟨p, hp, hRaw⟩ := hEnd positive
  let ρ (x : ℝ) := Real.exp (-κ * |x|)
  have habs : Tendsto (fun x : ℝ ↦ |x|) (if positive = true then (atTop : Filter ℝ) else atBot)
      atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (if positive = true then (atTop : Filter ℝ) else atBot) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hρ₀ : ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot), 0 ≤ ρ x :=
    Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  obtain ⟨A, -, hRawBound⟩ := exists_closedStrip_tail_C1_pi
    (fun z : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp (stripMap (m.straightened a) z d : Vec3))
    (fun d ↦ WithLp.ofLp (p d : Vec3)) hρ₀ hRaw
  obtain ⟨-, B, -, hMatrix⟩ := T.exists_certified_end_C1 hCert positive hp hρ hρ₀ hRaw
  have hsmall : ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
      (A + B) * ρ x < η := by
    have h := hρ.const_mul (A + B)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 η hη
  filter_upwards [hRawBound, hMatrix, hsmall] with x hx hX hs t ht
  have hDR : ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ ≤ A * ρ x :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hx t ht).2
  have hDJ : ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ B * ρ x :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hX t ht)
  have : A * ρ x + B * ρ x = (A + B) * ρ x := by ring
  linarith

/-- **Derivative tails from centred chart tails** (the shape of
`exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails`): exponential decay of a centred
chart profile at both ends and certified tails of the transport. -/
theorem jetDerivativeTails_of_chart_tails {V E W : Type} [Fintype E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (G : Graph V E)
    (a : Dart E → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (m.straightened a) d)
      (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ (p : Dart E → UnitSphere)
      (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, W) (Dart E → UnitSphere) W ∞),
      (∀ t, m.straightened a (if positive = true then chordFinish else chordStart, t) = p) ∧
      p ∈ ψ.source ∧ ψ p = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Icc (0 : ℝ) 1,
          stripMap (m.straightened a) (x, t) ∈ ψ.source ∧
          ‖ψ (stripMap (m.straightened a) (x, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap (m.straightened a)) Floer.closedStrip (x, t)‖ ≤
              C * Real.exp (-κ * |x|)) :
    JetDerivativeTails G a m T := by
  intro positive η hη
  obtain ⟨p, ψ, hp, hps, hp0, C, hC, hProfile⟩ := hEnd positive
  let ρ (x : ℝ) := Real.exp (-κ * |x|)
  have habs : Tendsto (fun x : ℝ ↦ |x|) (if positive = true then (atTop : Filter ℝ) else atBot)
      atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (if positive = true then (atTop : Filter ℝ) else atBot) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hρ₀ : ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot), 0 ≤ ρ x :=
    Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  obtain ⟨-, B, -, hBound⟩ := T.exists_certified_end_C1_of_chart
    hCert (m.straightened_smooth a) positive hp ψ hps hp0 hρ hρ₀ hC hProfile
  have hsmall : ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
      B * ρ x < η := by
    have h := hρ.const_mul B
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 η hη
  filter_upwards [hBound, hsmall] with x hx hs t ht
  have h : ‖(fun d ↦ WithLp.ofLp (stripMap (m.straightened a) (x, t) d : Vec3)) -
        (fun d ↦ WithLp.ofLp (p d : Vec3))‖ +
      ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ +
      ‖stripMap T.matrixMap (x, t) -
        T.matrixMap ((if positive = true then chordFinish else chordStart), stripTransportMidpoint)‖ +
      ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ B * ρ x := hx t ht
  have h1 := norm_nonneg ((fun d ↦ WithLp.ofLp (stripMap (m.straightened a) (x, t) d : Vec3)) -
      (fun d ↦ WithLp.ofLp (p d : Vec3)))
  have h2 := norm_nonneg (stripMap T.matrixMap (x, t) -
      T.matrixMap ((if positive = true then chordFinish else chordStart), stripTransportMidpoint))
  have hsum : ‖fderivWithin ℝ (Transport.rawMap G a m) Floer.closedStrip (x, t)‖ +
      ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (x, t)‖ ≤ B * ρ x := by
    linarith
  linarith

/-! ## The fixed strips of the class -/

/-- **Derivative tails of the fixed strips of the class.** For every member with its weight, every
stage (the base stage included), every strip `w` of that stage, axes `a` with the stage Hamiltonian
and every certified transport `T` of the straightened core of `w`, the first strip derivatives of the
raw straightened positions and of the matrices of `T` tend to zero at both ends.

Base stage: the raw tails of the local factor strips (`exists_baseStrip_raw_tails`). Height stages:
the centred chart tails of `StageWeight` (third clause of `HeightChordAdmissible`, rate
`κ = (δ + min γᵢ γₒ) / 2`, as in `Frames/Neck/HeightStrips.lean`). -/
theorem fixedStrip_jetDerivativeTails {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (i o : mixedStageChord G (P.data s) s)
    (w : Strip (P.data s) i o) (a : Dart E → Vec3)
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
      (T.coords d).matrix) :
    JetDerivativeTails G a (MixedStageCompatibleCoreMap.ofStrip G w) T := by
  classical
  have hStraight : (MixedStageCompatibleCoreMap.ofStrip G w).straightened a =
      chordFlowStraightenedMap
        (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))) w :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq a hH w
  rcases eq_or_ne s ∅ with rfl | hs
  · -- the base stage: raw tails of the local factor strips
    obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
    have hEnd : ∀ positive : Bool, ∃ p : Dart E → UnitSphere,
        (∀ t, (MixedStageCompatibleCoreMap.ofStrip G w).straightened a
          (if positive = true then chordFinish else chordStart, t) = p) ∧
        ∀ d : Dart E, ∃ C > (0 : ℝ),
          ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
          ∀ t ∈ Icc (0 : ℝ) 1,
            DifferentiableWithinAt ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
              (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) z d : Vec3))
              Floer.closedStrip (x, t) ∧
            ‖WithLp.ofLp (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a)
                (x, t) d : Vec3) - WithLp.ofLp (p d : Vec3)‖ +
              ‖fderivWithin ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
                (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) z d : Vec3))
                Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
      intro positive
      rw [hStraight]
      cases positive
      · refine ⟨o.val chordStart, fun t ↦ chordFlowStraightenedMap_atOutput _ w t, fun d ↦ ?_⟩
        exact hTails i o w true d
      · refine ⟨i.val chordStart, fun t ↦ chordFlowStraightenedMap_atInput _ w t, fun d ↦ ?_⟩
        exact hTails i o w false d
    exact jetDerivativeTails_of_raw_tails G a (MixedStageCompatibleCoreMap.ofStrip G w) T hCert hκ
      hEnd
  · -- height stages: centred chart tails of the weight
    have hsH : HeightStage G s := heightStage_of_chord G φ P hs i
    obtain ⟨⟨hi, ho⟩, _⟩ := hw.2.1 s hsH i o
    obtain ⟨γi, hγi, hI⟩ := hi.2.2
    obtain ⟨γo, hγo, hO⟩ := ho.2.2
    let κ := (δ + min γi γo) / 2
    have hδκ : δ < κ := by
      dsimp only [κ]
      linarith [lt_min hγi hγo]
    have hκ : 0 < κ := hw.1.trans hδκ
    have hκmin : κ < min γi γo := by
      dsimp only [κ]
      linarith [lt_min hγi hγo]
    have hBand : (Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)) = Floer.closedStrip := by
      ext z
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
    have hMap : (chordFlowStraightenedStrip (sphereProductForm_isSymplectic (Dart E)) w).map =
        chordFlowStraightenedMap
          (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))) w :=
      rfl
    have hEnd : ∀ positive : Bool, ∃ (p : Dart E → UnitSphere)
        (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
          𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))) (Dart E → UnitSphere)
          (BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))) ∞),
        (∀ t, (MixedStageCompatibleCoreMap.ofStrip G w).straightened a
          (if positive = true then chordFinish else chordStart, t) = p) ∧
        p ∈ ψ.source ∧ ψ p = 0 ∧
        ∃ C > (0 : ℝ), ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
          ∀ t ∈ Icc (0 : ℝ) 1,
            stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) (x, t) ∈ ψ.source ∧
            ‖ψ (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) (x, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
                Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
      intro positive
      rw [hStraight]
      cases positive
      · obtain ⟨ψ, hp, hp0, hTail⟩ := hO true
        obtain ⟨C, hC, hTail⟩ := hTail i w κ hκ (hκmin.trans_le (min_le_right _ _))
        rw [hMap, hBand] at hTail
        refine ⟨o.val chordStart, ψ, fun t ↦ ?_, hp, hp0, C, hC, ?_⟩
        · exact chordFlowStraightenedMap_atOutput _ w t
        · filter_upwards [hTail] with x hx
          exact hx
      · obtain ⟨ψ, hp, hp0, hTail⟩ := hI false
        obtain ⟨C, hC, hTail⟩ := hTail o w κ hκ (hκmin.trans_le (min_le_left _ _))
        rw [hMap, hBand] at hTail
        refine ⟨i.val chordStart, ψ, fun t ↦ ?_, hp, hp0, C, hC, ?_⟩
        · exact chordFlowStraightenedMap_atInput _ w t
        · filter_upwards [hTail] with x hx
          exact hx
    exact jetDerivativeTails_of_chart_tails G a (MixedStageCompatibleCoreMap.ofStrip G w) T hCert
      hκ hEnd

/-- The true jet of a fixed strip of the class in a certified transport is bounded on the closed
strip. -/
theorem exists_fixedJet_bound {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (i o : mixedStageChord G (P.data s) s)
    (w : Strip (P.data s) i o) (a : Dart E → Vec3)
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
      (T.coords d).matrix) :
    ∃ B : ℝ, ∀ z ∈ Floer.closedStrip,
      ‖mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G w) T z‖ ≤ B :=
  exists_jet_bound_of_derivativeTails G a _ T
    (fixedStrip_jetDerivativeTails G φ P hw s i o w a hH T hCert)

/-- **N5a (frozen `FixedJetTranslationContinuous`).** For every member of the class with its weight,
every stage (the base stage included), every strip `w` of that stage, axes `a` with the stage
Hamiltonian and every certified transport `T` of the straightened core of `w`, the true jet of the
fixed strip in `T` is uniformly continuous under longitudinal translation on the closed strip. -/
theorem fixedJetTranslationContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : FixedJetTranslationContinuous G φ := by
  intro axes ε F aL P δ hw s i o w a hH T hCert
  exact jet_translation_of_derivativeTails G a _ T
    (fixedStrip_jetDerivativeTails G φ P hw s i o w a hH T hCert)

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
