module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground

/-!
# Uniform first jets on finite physical windows

Joint smoothness of an actual feature formula implies uniform convergence of
its full strip derivative on every finite closed window. The derivative here
is the full continuous linear map, not just pointwise directional derivatives.
The slice identity preserves the original derivative within the closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Read the value and the full physical-strip partial derivative from a
joint neck/point formula. -/
def jointFeatureJet (Φ : ℝ × Point → X) (S : Set (ℝ × Point))
    (p : ℝ × Point) : X × (Point →L[ℝ] X) :=
  (Φ p, (fderivWithin ℝ Φ S p).comp (ContinuousLinearMap.inr ℝ ℝ Point))

/-- A continuously differentiable joint formula has a continuous full
partial jet on a set with unique derivatives. -/
theorem continuousOn_jointFeatureJet {Φ : ℝ × Point → X} {S : Set (ℝ × Point)}
    (hΦ : ContDiffOn ℝ 1 Φ S) (hS : UniqueDiffOn ℝ S) :
    ContinuousOn (jointFeatureJet Φ S) S :=
  hΦ.continuousOn.prodMk
    ((hΦ.continuousOn_fderivWithin hS le_rfl).clm_comp continuousOn_const)

/-- The literal feature derivative is the partial derivative of a joint
formula whenever that formula agrees on the original whole closed strip. -/
theorem featureJet_eq_jointFeatureJet
    (f : C(Square, X)) {Φ : ℝ × Point → X} {J : Set ℝ} {a : ℝ} (ha : a ∈ J)
    (hΦ : DifferentiableOn ℝ Φ (J ×ˢ Floer.closedStrip))
    (heq : ∀ z ∈ Floer.closedStrip, stripMap f z = Φ (a,z))
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    featureJet f z = jointFeatureJet Φ (J ×ˢ Floer.closedStrip) (a,z) := by
  have hd := (hΦ (a,z) ⟨ha,hz⟩).hasFDerivWithinAt
  have hι : HasFDerivAt (fun w : Point ↦ (a,w)) (ContinuousLinearMap.inr ℝ ℝ Point) z :=
    hasFDerivAt_prodMk_right a z
  have hcomp : HasFDerivWithinAt (fun w : Point ↦ Φ (a,w))
      ((fderivWithin ℝ Φ (J ×ˢ Floer.closedStrip) (a,z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Point)) Floer.closedStrip z :=
    hd.comp z hι.hasFDerivWithinAt (fun w hw ↦ ⟨ha,hw⟩)
  have hD : fderivWithin ℝ (stripMap f) Floer.closedStrip z =
      (fderivWithin ℝ Φ (J ×ˢ Floer.closedStrip) (a,z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Point) :=
    (hcomp.congr heq (heq z hz)).fderivWithin (uniqueDiffOn_closedStrip_sections z hz)
  exact Prod.ext (heq z hz) hD

/-- The full partial jet is uniformly continuous in the neck on every
fixed finite closed strip window, including its two boundary segments. -/
theorem tendstoUniformlyOn_jointFeatureJet_window {N : ℝ} (a : Ici N)
    {Φ : ℝ × Point → X} (hΦ : ContDiffOn ℝ 1 Φ (Ici N ×ˢ Floer.closedStrip))
    (left right : ℝ) :
    TendstoUniformlyOn
      (fun R : Ici N ↦ fun z ↦ jointFeatureJet Φ (Ici N ×ˢ Floer.closedStrip) (R,z))
      (fun z ↦ jointFeatureJet Φ (Ici N ×ˢ Floer.closedStrip) (a,z))
      (𝓝 a) (Icc left right ×ˢ Icc (0 : ℝ) 1) := by
  have hJ := continuousOn_jointFeatureJet hΦ
    ((uniqueDiffOn_Ici N).prod uniqueDiffOn_closedStrip_sections)
  let C : Set (ℝ × Point) :=
    (Icc ((a : ℝ) - 1) ((a : ℝ) + 1) ∩ Ici N) ×ˢ (Icc left right ×ˢ Icc (0 : ℝ) 1)
  have hC : IsCompact C :=
    (isCompact_Icc.inter_right isClosed_Ici).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : C ⊆ Ici N ×ˢ Floer.closedStrip := fun _ h ↦ ⟨h.1.2,h.2.2⟩
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous (hJ.mono hsub)) ε hε
  have hball : ∀ᶠ R in 𝓝 a, dist R a < min η 1 :=
    Metric.ball_mem_nhds a (lt_min hη one_pos)
  filter_upwards [hball] with R hR z hz
  have hdist : |(R : ℝ) - (a : ℝ)| < min η 1 := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using hR
  have hRa := abs_lt.1 (hdist.trans_le (min_le_right _ _))
  refine hUniform ((a : ℝ),z) ⟨⟨⟨by linarith,by linarith⟩,a.property⟩,hz⟩
    ((R : ℝ),z) ⟨⟨⟨by linarith [hRa.1],by linarith [hRa.2]⟩,R.property⟩,hz⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]
  exact hdist.trans_le (min_le_left _ _)

/-- Attach the compact-window estimate to the actual compactified feature
maps. Only equality to the joint geometric formula is required. -/
theorem tendstoUniformlyOn_featureJet_window {N : ℝ} (a : Ici N)
    (f : Ici N → C(Square, X)) {Φ : ℝ × Point → X}
    (hΦ : ContDiffOn ℝ 1 Φ (Ici N ×ˢ Floer.closedStrip))
    (heq : ∀ R : Ici N, ∀ z ∈ Floer.closedStrip, stripMap (f R) z = Φ (R,z))
    (left right : ℝ) :
    TendstoUniformlyOn (fun R : Ici N ↦ featureJet (f R)) (featureJet (f a))
      (𝓝 a) (Icc left right ×ˢ Icc (0 : ℝ) 1) := by
  have hJ := tendstoUniformlyOn_jointFeatureJet_window a hΦ left right
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hJ) ε hε] with R hR
  intro z hz
  rw [featureJet_eq_jointFeatureJet (f a) a.property
      (hΦ.differentiableOn (by norm_num)) (heq a) hz.2,
    featureJet_eq_jointFeatureJet (f R) R.property
      (hΦ.differentiableOn (by norm_num)) (heq R) hz.2]
  exact hR z hz

end JainFirst.Unconditional.ContinuationEquationContinuity
