module

public import JainFirst.Pairwise.TrineSpatialGluingParameterCoefficients
import all JainFirst.Analysis.BoundedOpenComposition

/-! Supremum-norm coefficient readouts for a moving actual background. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A X Y Z : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Pair the actual bounded background with a bounded fibre section. -/
def spatialGluingParameterPair (f : A →ᵇ X) (g : A →ᵇ Y) : A →ᵇ (X × Y) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a ↦ (f a, g a))
    (f.continuous.prodMk g.continuous) (max ‖f‖ ‖g‖)
    (fun a ↦ by simpa only [Prod.norm_def] using max_le_max (f.norm_coe_le_norm a) (g.norm_coe_le_norm a))

@[simp] theorem spatialGluingParameterPair_apply (f : A →ᵇ X) (g : A →ᵇ Y) (a : A) :
    spatialGluingParameterPair f g a = (f a, g a) := rfl

theorem continuous_spatialGluingParameterPair :
    Continuous (fun p : (A →ᵇ X) × (A →ᵇ Y) ↦ spatialGluingParameterPair p.1 p.2) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro a
  change max (dist (p.1 a) (q.1 a)) (dist (p.2 a) (q.2 a)) ≤ max (dist p.1 q.1) (dist p.2 q.2)
  exact max_le_max (BoundedContinuousFunction.dist_coe_le_dist a)
    (BoundedContinuousFunction.dist_coe_le_dist a)

theorem spatialGluingParameterPair_closure_range (f : A →ᵇ X) (g : A →ᵇ Y) :
    closure (range (spatialGluingParameterPair f g)) ⊆
      closure (range f) ×ˢ closedBall (0 : Y) ‖g‖ := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_closedBall)
  rintro _ ⟨a, rfl⟩
  refine ⟨subset_closure (mem_range_self a), ?_⟩
  simpa only [spatialGluingParameterPair_apply, mem_closedBall, dist_zero_right] using
    g.norm_coe_le_norm a

/-- A background with admissible closed range and a fibre field in the
supremum-norm ball give an admissible pair in the original coefficient domain. -/
theorem spatialGluingParameterPair_mem_domain {U : Set X} {r : ℝ}
    {f : A →ᵇ X} (hf : f ∈ boundedCompositionDomain U)
    {g : A →ᵇ Y} (hg : g ∈ ball 0 r) :
    spatialGluingParameterPair f g ∈ boundedCompositionDomain (U ×ˢ ball 0 r) := by
  intro p hp
  have h := spatialGluingParameterPair_closure_range f g hp
  refine ⟨hf h.1, ?_⟩
  have hgr : ‖g‖ < r := by simpa only [mem_ball, dist_zero_right] using hg
  exact (closedBall_subset_ball hgr) h.2

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
  [ProperSpace X] [ProperSpace Y]

/-- Smooth finite-dimensional coefficients yield jointly continuous
bounded-function readouts of neck length and the full fibre field. -/
theorem continuousOn_spatialGluingParameterReadout
    (C : X × Y → Z) {U : Set X} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (U ×ˢ ball 0 r))
    (b : ℝ → A →ᵇ X) (hb : Continuous b) (J : Set ℝ)
    (hJ : ∀ a ∈ J, b a ∈ boundedCompositionDomain U) :
    ContinuousOn (fun p : ℝ × (A →ᵇ Y) ↦
      boundedOpenComposition C (U ×ˢ ball 0 r) hC.continuousOn
        (spatialGluingParameterPair (b p.1) p.2)) (J ×ˢ ball 0 r) := by
  have hp : Continuous (fun p : ℝ × (A →ᵇ Y) ↦
      spatialGluingParameterPair (b p.1) p.2) := continuous_spatialGluingParameterPair.comp
    ((hb.comp continuous_fst).prodMk continuous_snd)
  exact (contDiffOn_boundedOpenComposition (hU.prod isOpen_ball) hC).continuousOn.comp
    hp.continuousOn (fun p hp ↦ spatialGluingParameterPair_mem_domain (hJ p.1 hp.1) hp.2)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
/-- On the admissible neck and fibre domain the bounded readout is the
literal finite-dimensional coefficient at every base point. -/
theorem spatialGluingParameterReadout_apply
    (C : X × Y → Z) {U : Set X} {r : ℝ}
    (hC : ContinuousOn C (U ×ˢ ball 0 r))
    {b : A →ᵇ X} (hb : b ∈ boundedCompositionDomain U)
    {x : A →ᵇ Y} (hx : x ∈ ball 0 r) (z : A) :
    boundedOpenComposition C (U ×ˢ ball 0 r) hC
      (spatialGluingParameterPair b x) z = C (b z, x z) :=
  boundedOpenComposition_apply C (U ×ˢ ball 0 r) hC
    (spatialGluingParameterPair_mem_domain hb hx) z

end JainFirst.Floer.V4
