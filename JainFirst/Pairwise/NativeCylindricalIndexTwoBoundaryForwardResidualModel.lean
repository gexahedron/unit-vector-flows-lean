module

public import JainFirst.Analysis.SpatialJetSection
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSymbolContinuity
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSymbolContinuity

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Joint continuity of a restored equation on the full strip

The coefficient fields act by bounded multiplication on the original
weighted L4 target. The offset and all three weighted raw-jet readers
are retained. The fixed state set can be a ball or a closed ball.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel

open JainFirst.Analysis JainFirst.Floer.V4 JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {A X Z V : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

local notation "Target" => Lp V 4 μ
local notation "Values" => (Point →ᵇ V)

variable (background : A → Point →ᵇ Z) (value : A → X →L[ℝ] Values)
  (rawDs rawDt rawD0 : A → X →L[ℝ] Target) (offset : A → Target)
  (G H : Z × V → V →L[ℝ] V) (U : Set Z) (r : ℝ)

/-- The restored full-strip equation, with its original offset and
three weighted raw-jet slots. -/
def equation (background : A → Point →ᵇ Z) (value : A → X →L[ℝ] Values)
    (rawDs rawDt rawD0 : A → X →L[ℝ] Target) (offset : A → Target)
    (G H : Z × V → V →L[ℝ] V) (U : Set Z) (r : ℝ)
    (hG : ContinuousOn G (U ×ˢ ball (0 : V) r))
    (hH : ContinuousOn H (U ×ˢ ball (0 : V) r)) (a : A) (x : X) : Target := by
  let field : Point →ᵇ (Z × V) := forwardSymbolBoundedPair (background a) (value a x)
  let principal : Target →L[ℝ] Target :=
    openFeatureMultiplier (α := Point) (Z := Z × V) (V := V)
      (p := (4 : ℝ≥0∞)) («μ» := μ) G (U ×ˢ ball (0 : V) r) hG field
  let lowerOrder : Target →L[ℝ] Target :=
    openFeatureMultiplier (α := Point) (Z := Z × V) (V := V)
      (p := (4 : ℝ≥0∞)) («μ» := μ) H (U ×ˢ ball (0 : V) r) hH field
  exact offset a + rawDs a x + principal (rawDt a x) + lowerOrder (rawD0 a x)

/-- Continuous original readers and smooth coefficient superposition
give joint target-norm continuity on one fixed state set. -/
theorem continuousOn_equation (background : A → Point →ᵇ Z) (value : A → X →L[ℝ] Values)
    (rawDs rawDt rawD0 : A → X →L[ℝ] Target) (offset : A → Target)
    (G H : Z × V → V →L[ℝ] V) (U : Set Z) (r : ℝ)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : V) r))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : V) r))
    (J : Set A) (K : Set X)
    (hbackground : ContinuousOn background J) (hvalue : ContinuousOn value J)
    (hDs : ContinuousOn rawDs J) (hDt : ContinuousOn rawDt J)
    (hD0 : ContinuousOn rawD0 J) (hoffset : ContinuousOn offset J)
    (hDomain : ∀ a ∈ J, ∀ x ∈ K,
      forwardSymbolBoundedPair (background a) (value a x) ∈
        boundedCompositionDomain (U ×ˢ ball (0 : V) r)) :
    ContinuousOn (fun p : A × X ↦
      equation background value rawDs rawDt rawD0 offset G H U r
        hG.continuousOn hH.continuousOn p.1 p.2) (J ×ˢ K) := by
  have hb : ContinuousOn (fun p : A × X ↦ background p.1) (J ×ˢ K) :=
    hbackground.comp continuous_fst.continuousOn (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)
  have hv : ContinuousOn (fun p : A × X ↦ value p.1 p.2) (J ×ˢ K) :=
    (hvalue.comp continuous_fst.continuousOn (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)).clm_apply
      continuous_snd.continuousOn
  have hPair : ContinuousOn (fun p : A × X ↦
      forwardSymbolBoundedPair (background p.1) (value p.1 p.2)) (J ×ˢ K) :=
    (continuous_forwardSymbolBoundedPair (A := Point) (X := Z) (Y := V)).comp_continuousOn
      (hb.prodMk hv)
  have hMap : MapsTo (fun p : A × X ↦
      forwardSymbolBoundedPair (background p.1) (value p.1 p.2))
      (J ×ˢ K) (boundedCompositionDomain (U ×ˢ ball (0 : V) r)) :=
    fun p hp ↦ hDomain p.1 hp.1 p.2 hp.2
  have hGM := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞)) («μ» := μ)
    (hU.prod isOpen_ball) hG).continuousOn.comp hPair hMap
  have hHM := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞)) («μ» := μ)
    (hU.prod isOpen_ball) hH).continuousOn.comp hPair hMap
  have hDs' := (hDs.comp continuous_fst.continuousOn
    (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)).clm_apply continuous_snd.continuousOn
  have hDt' := (hDt.comp continuous_fst.continuousOn
    (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)).clm_apply continuous_snd.continuousOn
  have hD0' := (hD0.comp continuous_fst.continuousOn
    (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)).clm_apply continuous_snd.continuousOn
  have he := hoffset.comp continuous_fst.continuousOn
    (fun p (hp : p ∈ J ×ˢ K) ↦ hp.1)
  exact ((he.add hDs').add (hGM.clm_apply hDt')).add (hHM.clm_apply hD0')

omit [TopologicalSpace A] [NormedSpace ℝ Z] in
/-- Almost everywhere, this is the literal offset plus the three
original raw-jet slots with their actual pointwise coefficients. -/
theorem equation_ae (background : A → Point →ᵇ Z) (value : A → X →L[ℝ] Values)
    (rawDs rawDt rawD0 : A → X →L[ℝ] Target) (offset : A → Target)
    (G H : Z × V → V →L[ℝ] V) (U : Set Z) (r : ℝ)
    (hG : ContinuousOn G (U ×ˢ ball (0 : V) r))
    (hH : ContinuousOn H (U ×ˢ ball (0 : V) r)) (a : A) (x : X)
    (hDomain : forwardSymbolBoundedPair (background a) (value a x) ∈
      boundedCompositionDomain (U ×ˢ ball (0 : V) r)) :
    equation background value rawDs rawDt rawD0 offset G H U r hG hH a x =ᵐ[μ]
      fun z ↦ offset a z + rawDs a x z +
        G (background a z, value a x z) (rawDt a x z) +
        H (background a z, value a x z) (rawD0 a x z) := by
  let f := forwardSymbolBoundedPair (background a) (value a x)
  let g := openFeatureMultiplier G (U ×ˢ ball (0 : V) r) hG f (rawDt a x)
  let h := openFeatureMultiplier H (U ×ˢ ball (0 : V) r) hH f (rawD0 a x)
  filter_upwards [Lp.coeFn_add (offset a + rawDs a x + g) h,
    Lp.coeFn_add (offset a + rawDs a x) g,
    Lp.coeFn_add (offset a) (rawDs a x),
    openFeatureMultiplier_ae G (U ×ˢ ball (0 : V) r) hG hDomain (rawDt a x),
    openFeatureMultiplier_ae H (U ×ˢ ball (0 : V) r) hH hDomain (rawD0 a x)]
    with z hSum hFirst hOffset hGz hHz
  change (offset a + rawDs a x + g + h) z = _
  change g z = _ at hGz
  change h z = _ at hHz
  rw [hSum, Pi.add_apply, hFirst, Pi.add_apply, hOffset, Pi.add_apply, hGz, hHz]
  rfl

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel.continuousOn_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel.continuousOn_equation

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel.equation_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel.equation_ae
