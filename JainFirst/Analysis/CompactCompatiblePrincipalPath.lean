module

public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compatible principal paths with compact parameter images

A continuous compact family of compatible structures gives a path that
is continuous in the uniform norm, hence also in the coefficient L∞ norm
after any continuous pullback. The same path is smooth within any closed
domain where the original coefficient field is smooth.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace K]
  {ω₀ : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  (h₀ : ω₀.Compatible J₀) (J : C(K, AlmostComplexStructure V))
  (hJ : ∀ k, ω₀.Compatible (J k))

local notation "End" => (V →L[ℝ] V)
local notation "I" => unitInterval

/-- The maintained compatible Cayley interpolation, evaluated at the
actual compact-family member. -/
def compactCompatiblePrincipalPath (t : I) (k : K) : AlmostComplexStructure V :=
  h₀.cayleyInterp (hJ k).tames t.property

theorem compactCompatiblePrincipalPath_compatible (t : I) (k : K) :
    ω₀.Compatible (compactCompatiblePrincipalPath h₀ J hJ t k) :=
  h₀.compatible_cayleyInterp (hJ k) t.property

@[simp] theorem compactCompatiblePrincipalPath_zero (k : K) :
    compactCompatiblePrincipalPath h₀ J hJ 0 k = J₀ :=
  h₀.cayleyInterp_zero (hJ k).tames

@[simp] theorem compactCompatiblePrincipalPath_one (k : K) :
    compactCompatiblePrincipalPath h₀ J hJ 1 k = J k :=
  h₀.cayleyInterp_one (hJ k).tames

/-- Every point where the endpoint is the reference stays fixed. -/
theorem compactCompatiblePrincipalPath_eq_reference (t : I) {k : K}
    (hk : J k = J₀) : compactCompatiblePrincipalPath h₀ J hJ t k = J₀ := by
  simpa only [compactCompatiblePrincipalPath, hk] using
    h₀.cayleyInterp_self h₀.tames t.property

theorem compactCompatiblePrincipalPath_formula (t : I) (k : K) :
    (compactCompatiblePrincipalPath h₀ J hJ t k).toLinearMap.toContinuousLinearMap =
      cayleyPathFormula t J₀.toLinearMap.toContinuousLinearMap
        (J k).toLinearMap.toContinuousLinearMap :=
  h₀.toContinuousLinearMap_cayleyInterp (hJ k).tames t.property
    (LinearMap.coe_toContinuousLinearMap _) (LinearMap.coe_toContinuousLinearMap _)

/-- Joint continuity includes both ends of the parameter interval. -/
theorem continuous_compactCompatiblePrincipalPath :
    Continuous (fun q : I × K ↦
      (compactCompatiblePrincipalPath h₀ J hJ q.1 q.2).toLinearMap.toContinuousLinearMap) := by
  have hB : Continuous (fun k : K ↦ (J k).toLinearMap.toContinuousLinearMap) :=
    AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp J.continuous
  rw [continuous_iff_continuousAt]
  intro q
  have hA := LinearMap.coe_toContinuousLinearMap J₀.toLinearMap
  have hBJ := LinearMap.coe_toContinuousLinearMap (J q.2).toLinearMap
  have hdiff := contDiffAt_cayleyPathFormula (n := 0)
    (h₀.tames.isUnit_one_sub_mul_of_toLinearMap (hJ q.2).tames hA hBJ)
    (h₀.isUnit_one_sub_smul_cayleyFormula (hJ q.2).tames (b := (q.1 : ℝ))
      (by simpa only [abs_of_nonneg q.1.property.1] using q.1.property.2) hA hBJ)
  have hin : Continuous (fun p : I × K ↦
      ((p.1 : ℝ), J₀.toLinearMap.toContinuousLinearMap,
        (J p.2).toLinearMap.toContinuousLinearMap)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.prodMk (hB.comp continuous_snd))
  exact (hdiff.continuousAt.comp (f := fun p : I × K ↦
      ((p.1 : ℝ), J₀.toLinearMap.toContinuousLinearMap,
        (J p.2).toLinearMap.toContinuousLinearMap)) hin.continuousAt).congr
    (Filter.Eventually.of_forall fun p ↦ (compactCompatiblePrincipalPath_formula h₀ J hJ p.1 p.2).symm)

/-- The actual operator-valued continuous map on the compact family. -/
def compactCompatiblePrincipalCoefficient (t : I) : C(K, End) :=
  ⟨fun k ↦ (compactCompatiblePrincipalPath h₀ J hJ t k).toLinearMap.toContinuousLinearMap,
    (continuous_compactCompatiblePrincipalPath h₀ J hJ).comp
      (continuous_const.prodMk continuous_id)⟩

theorem continuous_compactCompatiblePrincipalCoefficient :
    Continuous (compactCompatiblePrincipalCoefficient h₀ J hJ) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_compactCompatiblePrincipalPath h₀ J hJ)

variable [CompactSpace K]

/-- Pullback to an arbitrary continuous parameterization is continuous
in the bounded uniform norm, even when the parameterization is noncompact. -/
theorem continuous_compactCompatiblePrincipalPullback
    {Y : Type*} [TopologicalSpace Y] (q : C(Y, K)) :
    Continuous (fun t : I ↦
      (BoundedContinuousFunction.mkOfCompact
        (compactCompatiblePrincipalCoefficient h₀ J hJ t)).compContinuous q) :=
  (BoundedContinuousFunction.continuous_compContinuous q).comp
    ((ContinuousMap.isometryEquivBoundedOfCompact K End).continuous.comp
      (continuous_compactCompatiblePrincipalCoefficient h₀ J hJ))

/-- The same pullback is continuous in L∞ for the actual measure. -/
theorem continuous_compactCompatiblePrincipalPullback_toLpTop
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (q : C(Y, K)) :
    Continuous (fun t : I ↦ BoundedContinuousFunction.toLpTop μ ℝ
      ((BoundedContinuousFunction.mkOfCompact
        (compactCompatiblePrincipalCoefficient h₀ J hJ t)).compContinuous q)) :=
  (BoundedContinuousFunction.toLpTop μ ℝ).continuous.comp
    (continuous_compactCompatiblePrincipalPullback h₀ J hJ q)

omit [CompactSpace K] in
/-- Smoothness of the original pulled-back matrix implies smoothness of
every compatible interpolation, within the same domain. -/
theorem contDiffOn_compactCompatiblePrincipalPullback
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : Y → K) {s : Set Y}
    (h : ContDiffOn ℝ ∞ (fun y ↦ (J (q y)).toLinearMap.toContinuousLinearMap) s)
    (t : I) :
    ContDiffOn ℝ ∞ (fun y ↦
      (compactCompatiblePrincipalPath h₀ J hJ t (q y)).toLinearMap.toContinuousLinearMap) s := by
  intro y hy
  have hA := LinearMap.coe_toContinuousLinearMap J₀.toLinearMap
  have hB := LinearMap.coe_toContinuousLinearMap (J (q y)).toLinearMap
  have hdiff := contDiffAt_cayleyPathFormula (n := ∞)
    (h₀.tames.isUnit_one_sub_mul_of_toLinearMap (hJ (q y)).tames hA hB)
    (h₀.isUnit_one_sub_smul_cayleyFormula (hJ (q y)).tames (b := (t : ℝ))
      (by simpa only [abs_of_nonneg t.property.1] using t.property.2) hA hB)
  have hin : ContDiffWithinAt ℝ ∞ (fun z : Y ↦
      ((t : ℝ), J₀.toLinearMap.toContinuousLinearMap,
        (J (q z)).toLinearMap.toContinuousLinearMap)) s y :=
    contDiffWithinAt_const.prodMk (contDiffWithinAt_const.prodMk (h y hy))
  have hf : ContDiffWithinAt ℝ ∞ (fun z : Y ↦ cayleyPathFormula (t : ℝ)
      J₀.toLinearMap.toContinuousLinearMap (J (q z)).toLinearMap.toContinuousLinearMap) s y :=
    hdiff.comp_contDiffWithinAt (f := fun z : Y ↦
      ((t : ℝ), J₀.toLinearMap.toContinuousLinearMap,
        (J (q z)).toLinearMap.toContinuousLinearMap))
      (g := fun p : ℝ × End × End ↦ cayleyPathFormula p.1 p.2.1 p.2.2) y hin
  exact hf.congr
    (fun z _ ↦ compactCompatiblePrincipalPath_formula h₀ J hJ t (q z))
    (compactCompatiblePrincipalPath_formula h₀ J hJ t (q y))

end JainFirst.Analysis
