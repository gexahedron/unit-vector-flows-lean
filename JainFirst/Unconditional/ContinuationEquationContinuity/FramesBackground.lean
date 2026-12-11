module

public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections

/-!
# The canonical full-strip background of a continuation frame

The restored equation only sees the true feature jet on the closed strip.
The existing existential background can have arbitrary values off that strip.
This file retains the explicit width clamp used by its geometric constructor,
proves a quantitative sup-norm estimate, and converts closed-strip uniform jet
convergence to norm continuity of this exact bounded continuous background.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-- The canonical extension evaluates every point at its clamped width. -/
def backgroundClamp (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))

theorem continuous_backgroundClamp : Continuous backgroundClamp :=
  continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

theorem backgroundClamp_mem (z : Point) : backgroundClamp z ∈ Floer.closedStrip :=
  (chordParameter z.2).property

theorem backgroundClamp_eq {z : Point} (hz : z ∈ Floer.closedStrip) : backgroundClamp z = z :=
  Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

section Canonical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The actual value and full first derivative of the compact feature map. -/
def featureJet (f : C(Square, X)) (z : Point) : X × (Point →L[ℝ] X) :=
  (stripMap f z, fderivWithin ℝ (stripMap f) Floer.closedStrip z)

/-- The existing geometric background construction with its all-point formula retained. -/
theorem exists_canonicalJetBackground (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B) :
    ∃ b : Point →ᵇ (X × (Point →L[ℝ] X)),
      (∀ z, b z ∈ range f ×ˢ closedBall (0 : Point →L[ℝ] X) B) ∧
      ∀ z, b z = featureJet f (backgroundClamp z) := by
  have hJ : ContDiffOn ℝ ∞ (featureJet f) Floer.closedStrip := hf.prodMk
    (hf.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))
  let c : C(Point, X × (Point →L[ℝ] X)) :=
    ⟨featureJet f ∘ backgroundClamp,
      hJ.continuousOn.comp_continuous continuous_backgroundClamp backgroundClamp_mem⟩
  let K : Set (X × (Point →L[ℝ] X)) := range f ×ˢ closedBall (0 : Point →L[ℝ] X) B
  have hK : IsCompact K := (isCompact_range f.continuous).prod (isCompact_closedBall _ _)
  have hcK (z : Point) : c z ∈ K := by
    refine ⟨mem_range_self (stripParameter (backgroundClamp z).1,
      chordParameter (backgroundClamp z).2), ?_⟩
    change dist (c z).2 0 ≤ B
    rw [dist_zero_right]
    exact hB (backgroundClamp z) (backgroundClamp_mem z)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let b : Point →ᵇ (X × (Point →L[ℝ] X)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup c c.continuous C
      (fun z ↦ hC (c z) (hcK z))
  exact ⟨b, hcK, fun _ ↦ rfl⟩

/-- The named canonical background: choices of norm-bound proofs do not change its values. -/
def canonicalJetBackground (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B) :
    Point →ᵇ (X × (Point →L[ℝ] X)) :=
  (exists_canonicalJetBackground f hf hB).choose

@[simp] theorem canonicalJetBackground_apply (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (z : Point) : canonicalJetBackground f hf hB z = featureJet f (backgroundClamp z) :=
  (exists_canonicalJetBackground f hf hB).choose_spec.2 z

theorem canonicalJetBackground_mem (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (z : Point) : canonicalJetBackground f hf hB z ∈
      range f ×ˢ closedBall (0 : Point →L[ℝ] X) B :=
  (exists_canonicalJetBackground f hf hB).choose_spec.1 z

/-- Exact agreement with the physical jet, including the two boundary lines. -/
theorem canonicalJetBackground_closedStrip (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    canonicalJetBackground f hf hB z = featureJet f z := by
  rw [canonicalJetBackground_apply, backgroundClamp_eq hz]

/-- The exact clamped background does not depend on the bound or its proof. -/
theorem canonicalJetBackground_independent (f : C(Square, X))
    (hf hg : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B C : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (hC : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ C) :
    canonicalJetBackground f hf hB = canonicalJetBackground f hg hC := by
  apply BoundedContinuousFunction.ext
  intro z
  simp only [canonicalJetBackground_apply]

/-- A full-strip quantitative estimate, with the original first derivative.
No off-strip extension is silently identified with another. -/
theorem canonicalJetBackground_norm_sub_le (f g : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (hg : ContDiffOn ℝ ∞ (stripMap g) Floer.closedStrip) {B C ε₀ ε₁ : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (hC : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap g) Floer.closedStrip z‖ ≤ C)
    (hε₀ : 0 ≤ ε₀)
    (hv : ∀ z ∈ Floer.closedStrip, ‖stripMap f z - stripMap g z‖ ≤ ε₀)
    (hd : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z -
        fderivWithin ℝ (stripMap g) Floer.closedStrip z‖ ≤ ε₁) :
    ‖canonicalJetBackground f hf hB - canonicalJetBackground g hg hC‖ ≤ max ε₀ ε₁ := by
  refine (BoundedContinuousFunction.norm_le (le_max_of_le_left hε₀)).2 fun z ↦ ?_
  simp only [sub_apply, canonicalJetBackground_apply, featureJet,
    Prod.mk_sub_mk, Prod.norm_def]
  exact max_le_max (hv _ (backgroundClamp_mem z)) (hd _ (backgroundClamp_mem z))

/-- Uniform convergence of the actual first jets on the closed strip gives
norm convergence of their named canonical backgrounds. -/
theorem tendsto_canonicalJetBackground {A : Type} {l : Filter A}
    (f : A → C(Square, X)) (g : C(Square, X))
    (hf : ∀ a, ContDiffOn ℝ ∞ (stripMap (f a)) Floer.closedStrip)
    (hg : ContDiffOn ℝ ∞ (stripMap g) Floer.closedStrip) {B : A → ℝ} {C : ℝ}
    (hB : ∀ a z, z ∈ Floer.closedStrip →
      ‖fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z‖ ≤ B a)
    (hC : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap g) Floer.closedStrip z‖ ≤ C)
    (hj : TendstoUniformlyOn (fun a ↦ featureJet (f a)) (featureJet g) l Floer.closedStrip) :
    Tendsto (fun a ↦ canonicalJetBackground (f a) (hf a) (hB a)) l
      (𝓝 (canonicalJetBackground g hg hC)) := by
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hj ε hε] with a ha z
  simpa only [canonicalJetBackground_apply] using ha _ (backgroundClamp_mem z)

end Canonical

end JainFirst.Unconditional.ContinuationEquationContinuity
