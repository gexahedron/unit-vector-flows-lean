module

public import JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail
public import Mathlib.Topology.MetricSpace.Thickening

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compactified component data and the genuine original first-jet tail
certificate make longitudinal translation continuous in the supremum
norm of the finite physical coefficient background. The extension off
the closed strip is fixed by clipping its time variable; equality with
the originally chosen section background is only used on the strip. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => (Icc (0 : ℝ) 1)
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- A function continuous on the closed strip and Cauchy along both ends, uniformly in the width
variable, is uniformly continuous under longitudinal translation. -/
private theorem cylindrical_translation_dist_le_of_tails {X : Type} [PseudoMetricSpace X] {g : ℝ × ℝ → X}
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

/-- Uniform two-end physical-strip tails suffice for continuous translation
in the BCF norm after one fixed transverse extension. -/
theorem exists_continuous_cylindrical_clippedBackgroundTranslation
    {X : Type} [PseudoMetricSpace X] (g : Point →ᵇ X)
    (hTop : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Width, dist (g (x,t)) (g (x',t)) ≤ η)
    (hBot : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Width, dist (g (x,t)) (g (x',t)) ≤ η) :
    ∃ tr : ℝ → Point →ᵇ X, Continuous tr ∧
      ∀ a z, tr a z = g (z.1+a,(chordParameter z.2 : ℝ)) := by
  let clip (a : ℝ) : C(Point,Point) :=
    ⟨fun z ↦ (z.1+a,(chordParameter z.2 : ℝ)),
      (continuous_fst.add continuous_const).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))⟩
  let tr (a : ℝ) := g.compContinuous (clip a)
  refine ⟨tr, Metric.continuous_iff.2 ?_, fun _ _ ↦ rfl⟩
  intro a ε hε
  obtain ⟨ρ,hρ,hsmall⟩ := cylindrical_translation_dist_le_of_tails g.continuous.continuousOn
    hTop hBot (half_pos hε)
  refine ⟨ρ,hρ,fun a' ha' ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).2
  intro z
  have ha : |a'-a| ≤ ρ := by
    rw [← Real.dist_eq]
    exact ha'.le
  have hz : ((z.1+a,(chordParameter z.2 : ℝ)) : Point) ∈ closedStrip :=
    (chordParameter z.2).property
  have ht := hsmall (a'-a) ha _ hz
  change dist (g (z.1+a',(chordParameter z.2 : ℝ)))
    (g (z.1+a,(chordParameter z.2 : ℝ))) ≤ ε/2
  have hadd : z.1+a+(a'-a) = z.1+a' := by ring
  simpa only [Prod.mk_add_mk,add_zero,hadd] using ht

section ActualBackground

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square,M)} {Fr : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u Fr.matrix}

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- Apply the uniform translation statement to the exact original finite
position-and-derivative readout of one of the selected component strips.
These are the same actual exterior readout, actual frame and decay
certificate the boundary construction already retained. -/
theorem exists_continuous_cylindrical_originalBackgroundTranslation
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hRead : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u)
      (u (side b,stripTransportMidpoint)) (!b) r)
    (hFrame : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile Fr.matrix b
      (fun s ↦ Real.exp (-r*|s|))) :
    ∃ tr : ℝ → Point →ᵇ Jets, Continuous tr ∧
      ∀ a z, tr a z = C.background (z.1+a,(chordParameter z.2 : ℝ)) := by
  have hTail (b : Bool) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ s in tail b, ∀ t ∈ Width,
        dist (C.background (s,t)) (cobordismFixedBoundary_limitBackground i u Fr b t) < η/2 := by
    obtain ⟨B,_,hB⟩ := exists_cobordismFixedBoundary_actualBackground_exp_limit C hu b (hRead b) (hFrame b)
    have hLim : Tendsto (fun s : ℝ ↦ B*Real.exp (-r*|s|)) (tail b) (𝓝 0) := by
      simpa only [mul_zero] using (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr b).const_mul B
    filter_upwards [hB,hLim.eventually_lt_const (half_pos hη)] with s hBs hs t ht
    let : SeminormedAddCommGroup (E →L[ℝ] W) := ContinuousLinearMap.toSeminormedAddCommGroup
    let : SeminormedAddCommGroup (Point →L[ℝ] CobordismFixedBoundaryFeatures E W) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    have hD := dist_eq_norm (C.background (s,t)) (cobordismFixedBoundary_limitBackground i u Fr b t)
    exact hD.symm ▸ ((hBs t ht).trans_lt hs)
  have hAtTop (η : ℝ) (hη : 0 < η) :
      ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
        ∀ t ∈ Width, dist (C.background (x,t)) (C.background (x',t)) ≤ η := by
    obtain ⟨L,hL⟩ := eventually_atTop.1 (hTail true η hη)
    refine ⟨L,fun x hx x' hx' t ht ↦ ?_⟩
    exact (dist_triangle_right _ _ _).trans ((add_lt_add (hL x hx t ht) (hL x' hx' t ht)).le.trans (add_halves η).le)
  have hAtBot (η : ℝ) (hη : 0 < η) :
      ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
        ∀ t ∈ Width, dist (C.background (x,t)) (C.background (x',t)) ≤ η := by
    obtain ⟨L,hL⟩ := eventually_atBot.1 (hTail false η hη)
    refine ⟨L,fun x hx x' hx' t ht ↦ ?_⟩
    exact (dist_triangle_right _ _ _).trans ((add_lt_add (hL x hx t ht) (hL x' hx' t ht)).le.trans (add_halves η).le)
  exact exists_continuous_cylindrical_clippedBackgroundTranslation C.background hAtTop hAtBot

end ActualBackground

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_continuous_cylindrical_clippedBackgroundTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_continuous_cylindrical_clippedBackgroundTranslation

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_continuous_cylindrical_originalBackgroundTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_continuous_cylindrical_originalBackgroundTranslation
