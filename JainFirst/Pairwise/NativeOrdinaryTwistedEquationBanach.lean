module

public import JainFirst.Pairwise.NativeTrineRestoredEquationModel
public import JainFirst.Analysis.UniformBanachParameter

/-!
The actual weighted restored section is Banach-smooth in its bounded
background and reader operators and its original centre offset. The
geometric neck parameter need only be norm-continuous into this Banach
parameter space. This supplies uniform continuity of the section and
its state derivative on a full fixed Sobolev ball.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open JainFirst.Analysis JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

local notation "Target" => Lp V 4 ν

/-- All actual input data to the restored section, without asking the
original neck parameter itself to be differentiable. -/
abbrev RestoredBanachParameter (X Z V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (Point →ᵇ Z) × ((X →L[ℝ] (Point →ᵇ V)) ×
    (((X →L[ℝ] Lp V 4 ν) × (X →L[ℝ] Lp V 4 ν) × (X →L[ℝ] Lp V 4 ν)) × Lp V 4 ν))

local notation "Params" => RestoredBanachParameter X Z V

def restoredParameterFeatures (q : Params × X) : Point →ᵇ (Z × V) :=
  spatialGluingParameterPair q.1.1 (q.1.2.1 q.2)

omit [ProperSpace Z] [ProperSpace V] in
theorem contDiff_restoredParameterFeatures : ContDiff ℝ ∞ (restoredParameterFeatures (X := X) (Z := Z) (V := V)) := by
  let read (q : Params × X) := (q.1.1, q.1.2.1 q.2)
  have hRead : ContDiff ℝ ∞ read :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd)
  change ContDiff ℝ ∞ ((spatialGluingSmoothParameterPair (A := Point) (X := Z) (Y := V)) ∘ read)
  exact (spatialGluingSmoothParameterPair (A := Point) (X := Z) (Y := V)).contDiff.comp hRead

def restoredParameterDomain (U : Set Z) (r : ℝ) : Set (Params × X) :=
  restoredParameterFeatures ⁻¹' boundedCompositionDomain (U ×ˢ ball (0 : V) r)

theorem isOpen_restoredParameterDomain {U : Set Z} (hU : IsOpen U) (r : ℝ) :
    IsOpen (restoredParameterDomain (X := X) (V := V) U r) :=
  (isOpen_boundedCompositionDomain (α := Point) (V := Z × V) (hU.prod isOpen_ball)).preimage
    (contDiff_restoredParameterFeatures (X := X) (Z := Z) (V := V)).continuous

/-- The actual weighted offset and each raw jet reader enter linearly;
the two bounded coefficients act by the original L⁴ multiplication. -/
def restoredBanachEquation (G H : Z × V → V →L[ℝ] V) (U : Set Z) (r : ℝ)
    (hG : ContinuousOn G (U ×ˢ ball (0 : V) r))
    (hH : ContinuousOn H (U ×ˢ ball (0 : V) r)) (q : Params × X) : Target :=
  NativeTrineRestoredEquation.equation (fun p : Params ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) G H U r hG hH q.1 q.2

theorem contDiffOn_restoredBanachEquation {G H : Z × V → V →L[ℝ] V}
    {U : Set Z} {r : ℝ} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : V) r))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : V) r)) :
    ContDiffOn ℝ ∞ (restoredBanachEquation (X := X) G H U r hG.continuousOn hH.continuousOn)
      (restoredParameterDomain U r) := by
  have hG' := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞)) («μ» := ν)
    (hU.prod isOpen_ball) hG).comp contDiff_restoredParameterFeatures.contDiffOn
      (fun q (hq : q ∈ restoredParameterDomain (X := X) (V := V) U r) ↦ hq)
  have hH' := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞)) («μ» := ν)
    (hU.prod isOpen_ball) hH).comp contDiff_restoredParameterFeatures.contDiffOn
      (fun q (hq : q ∈ restoredParameterDomain (X := X) (V := V) U r) ↦ hq)
  have hd : ContDiff ℝ ∞ (fun q : Params × X ↦ q.1.2.2.1.1 q.2) := by fun_prop
  have ht : ContDiff ℝ ∞ (fun q : Params × X ↦ q.1.2.2.1.2.1 q.2) := by fun_prop
  have h0 : ContDiff ℝ ∞ (fun q : Params × X ↦ q.1.2.2.1.2.2 q.2) := by fun_prop
  have he : ContDiff ℝ ∞ (fun q : Params × X ↦ q.1.2.2.2) := by fun_prop
  exact ((he.contDiffOn.add hd.contDiffOn).add (hG'.clm_apply ht.contDiffOn)).add
    (hH'.clm_apply h0.contDiffOn)

theorem exists_uniform_restoredBanachEquation {G H : Z × V → V →L[ℝ] V}
    {U : Set Z} {r : ℝ} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : V) r))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : V) r))
    (p₀ : Params) (hp₀ : (p₀, 0) ∈ restoredParameterDomain U r) :
    let F := restoredBanachEquation G H U r hG.continuousOn hH.continuousOn
    ∃ ρ > (0 : ℝ), ball p₀ ρ ×ˢ ball (0 : X) ρ ⊆ restoredParameterDomain U r ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ p ∈ ball p₀ ρ, ∀ q ∈ ball p₀ ρ,
        dist p q < η → ∀ x ∈ ball (0 : X) ρ,
          dist (F (p,x)) (F (q,x)) < ε ∧
            dist (fderiv ℝ (fun y : X ↦ F (p,y)) x)
              (fderiv ℝ (fun y : X ↦ F (q,y)) x) < ε := by
  exact exists_uniform_state_parameter_ball
    (F := restoredBanachEquation (X := X) G H U r hG.continuousOn hH.continuousOn)
    (U := restoredParameterDomain (X := X) (V := V) U r)
    (isOpen_restoredParameterDomain (X := X) (V := V) hU r)
    (contDiffOn_restoredBanachEquation (X := X) hU hG hH) p₀ hp₀

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_uniform_restoredBanachEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_uniform_restoredBanachEquation
