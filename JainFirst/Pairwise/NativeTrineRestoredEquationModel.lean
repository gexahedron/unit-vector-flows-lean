module

public import JainFirst.Analysis.SpatialJetSection
public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout

/-!
# Joint continuity of a restored equation on the full strip

The coefficient fields act by bounded multiplication on the original
weighted L4 target. The offset and all three weighted raw-jet readers
are retained. The fixed state set can be a ball or a closed ball.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeTrineRestoredEquation

open JainFirst.Analysis JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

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
  let field : Point →ᵇ (Z × V) := spatialGluingParameterPair (background a) (value a x)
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
      spatialGluingParameterPair (background a) (value a x) ∈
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
      spatialGluingParameterPair (background p.1) (value p.1 p.2)) (J ×ˢ K) :=
    (spatialGluingSmoothParameterPair (A := Point) (X := Z) (Y := V)).continuous.comp_continuousOn
      (hb.prodMk hv)
  have hMap : MapsTo (fun p : A × X ↦
      spatialGluingParameterPair (background p.1) (value p.1 p.2))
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
    (hDomain : spatialGluingParameterPair (background a) (value a x) ∈
      boundedCompositionDomain (U ×ˢ ball (0 : V) r)) :
    equation background value rawDs rawDt rawD0 offset G H U r hG hH a x =ᵐ[μ]
      fun z ↦ offset a z + rawDs a x z +
        G (background a z, value a x z) (rawDt a x z) +
        H (background a z, value a x z) (rawD0 a x z) := by
  let f := spatialGluingParameterPair (background a) (value a x)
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

/-- Two continuous families of linear readers send one fixed closed
state ball into their prescribed open balls on a common parameter
neighborhood. No compactness of the state ball is needed. -/
theorem exists_local_common_ball {Y₁ Y₂ : Type}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (f : A → X →L[ℝ] Y₁) (g : A → X →L[ℝ] Y₂)
    (hf : Continuous f) (hg : Continuous g) (a₀ : A)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ J : Set A, IsOpen J ∧ a₀ ∈ J ∧ ∃ ρ > (0 : ℝ),
      ∀ a ∈ J, ∀ x ∈ closedBall (0 : X) ρ,
        ‖f a x‖ < r₁ ∧ ‖g a x‖ < r₂ := by
  let W : Set (A × X) := {p | ‖f p.1 p.2‖ < r₁ ∧ ‖g p.1 p.2‖ < r₂}
  have hW : IsOpen W :=
    (isOpen_lt (((hf.comp continuous_fst).clm_apply continuous_snd).norm)
      continuous_const).inter
      (isOpen_lt (((hg.comp continuous_fst).clm_apply continuous_snd).norm)
        continuous_const)
  have h₀ : (a₀, (0 : X)) ∈ W := by
    change ‖f a₀ 0‖ < r₁ ∧ ‖g a₀ 0‖ < r₂
    simpa only [map_zero, norm_zero] using And.intro hr₁ hr₂
  obtain ⟨J, K, hJ, hK, ha₀, hK₀, hJK⟩ :=
    isOpen_prod_iff.mp hW a₀ (0 : X) h₀
  obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp (hK.mem_nhds hK₀)
  refine ⟨J, hJ, ha₀, η / 2, half_pos hη, ?_⟩
  intro a ha x hx
  have hx' : x ∈ ball (0 : X) η := (closedBall_subset_ball (half_lt_self hη)) hx
  exact hJK (show (a, x) ∈ J ×ˢ K from ⟨ha, hBall hx'⟩)

end JainFirst.Pairwise.NativeTrineRestoredEquation
