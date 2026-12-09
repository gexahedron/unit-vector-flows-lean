module

public import JainFirst.NativeInterface.V2.HarmonicBlockFeatureRange
public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.NativeInterface.PolygonSpatialSection
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Analysis.BoundedOpenComposition

/-! The compact source coordinate and the real tube jets share the original Sobolev chart. -/

open Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "B" => (Fin (n-2) → ℝ)
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "KQ" => ((Fin (n+1) → Icc (0 : ℝ) 1) × (D → SO₃))

/-- The physical background records the clipped reference point, both tube jets
and zero displacement. -/
def graphPolygonSectionBackground (j : d₀.val.surface →ᵇ TJet) : d₀.val.surface →ᵇ Feature := by
  let c := harmonicBlockSourceFeature hn d₀
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ ((c z,j z),0))
    ((c.continuous.prodMk j.continuous).prodMk continuous_const) (max ‖c‖ ‖j‖)
    (fun z ↦ by
      rw [Prod.norm_def,Prod.norm_def,norm_zero]
      exact max_le (max_le_max (c.norm_coe_le_norm z) (j.norm_coe_le_norm z))
        ((norm_nonneg _).trans (le_max_left _ _)))

theorem graphPolygonSectionBackground_apply (j : d₀.val.surface →ᵇ TJet) (z : d₀.val.surface) :
    graphPolygonSectionBackground (E := E) hn d₀ j z = ((harmonicBlockSourceFeature hn d₀ z,j z),0) := by
  rw [graphPolygonSectionBackground,BoundedContinuousFunction.coe_ofNormedAddCommGroup]

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))

/-- The actual completed value reader alters only the displacement coordinate. -/
def graphPolygonSectionRead (read : PolygonW1p (Sₐ) d₀.val F p →L[ℝ] (d₀.val.surface →ᵇ Fibre)) :
    PolygonW1p (Sₐ) d₀.val F p →L[ℝ] (d₀.val.surface →ᵇ Feature) :=
  ((ContinuousLinearMap.inr ℝ (ℂ × TJet) Fibre).compLeftContinuousBounded (α := d₀.val.surface)).comp read

theorem graphPolygonSectionRead_apply
    (read : PolygonW1p (Sₐ) d₀.val F p →L[ℝ] (d₀.val.surface →ᵇ Fibre))
    (v : PolygonW1p (Sₐ) d₀.val F p) (z : d₀.val.surface) :
    graphPolygonSectionRead hn d₀ δ p F read v z = (0,read v z) := by
  unfold graphPolygonSectionRead
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.compLeftContinuousBounded_apply]
  rfl

/-- Reassociate the actual constant moduli parameter with the bounded spatial features. -/
def graphPolygonSectionReassociate (q : B × Feature) : Base × Fibre := (((q.1,q.2.1.1),q.2.1.2),q.2.2)

theorem contDiff_graphPolygonSectionReassociate :
    ContDiff ℝ ∞ (graphPolygonSectionReassociate (E := E) (n := n)) := by
  change ContDiff ℝ ∞ (fun q : B × Feature ↦ (((q.1,q.2.1.1),q.2.1.2),q.2.2))
  fun_prop

/-- All source points of the closed feature range remain in the genuine
regularity domain, and the original parameter stays in the transport chart. -/
def graphPolygonSectionBase (U : Set Z) : Set Base :=
  {q | q.1 ∈ harmonicBlockCoefficientGuard hn d₀ δ ∧ q.1.1 ∈ (Mₐ).transportParameters ∧ q.2.1 ∈ U}

omit [Fintype E] in
theorem isOpen_graphPolygonSectionBase {U : Set Z} (hU : IsOpen U) :
    IsOpen (graphPolygonSectionBase (E := E) hn d₀ δ U) :=
  ((isOpen_harmonicBlockCoefficientGuard hn d₀ δ).preimage continuous_fst).inter
    (((harmonicNormalizedSource_isOpen hn d₀).preimage (continuous_fst.comp continuous_fst)).inter
      (hU.preimage (continuous_fst.comp continuous_snd)))

/-- The zero completed displacement and actual reference parameter satisfy the
closed-range superposition guard for every bounded genuine tube-jet field. -/
theorem graphPolygonSectionCenter_mem {U : Set Z} {r : ℝ} (hr : 0 < r)
    (hU : range (graphPolygonRotationParameters : C(KQ,Z)) ⊆ U)
    (j : d₀.val.surface →ᵇ TJet)
    (hJ : ∀ z, (j z).1 ∈ range (graphPolygonRotationParameters : C(KQ,Z)))
    (read : PolygonW1p (Sₐ) d₀.val F p →L[ℝ] (d₀.val.surface →ᵇ Fibre)) :
    relativeJetFeatures (graphPolygonSectionBackground (E := E) hn d₀ j)
      (graphPolygonSectionRead hn d₀ δ p F read) (0,harmonicNormalizedSourceCenter hn d₀) ∈
      boundedCompositionDomain ((graphPolygonSectionReassociate (E := E) (n := n)) ⁻¹'
        (graphPolygonSectionBase (E := E) hn d₀ δ U ×ˢ ball 0 r)) := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let K := range (graphPolygonRotationParameters : C(KQ,Z))
  have hK : IsClosed K := (isCompact_range (graphPolygonRotationParameters : C(KQ,Z)).continuous).isClosed
  let xₚ := harmonicNormalizedSourceCenter hn d₀
  let S : Set (B × Feature) := {q | q.1 = xₚ ∧
    q.2.1.1 ∈ closure (range (harmonicBlockSourceFeature hn d₀)) ∧ (q.2.1.2).1 ∈ K ∧ q.2.2 = 0}
  have hS : IsClosed S :=
    (isClosed_singleton.preimage continuous_fst).inter
      ((isClosed_closure.preimage (by fun_prop : Continuous (fun q : B × Feature ↦ q.2.1.1))).inter
        ((hK.preimage (by fun_prop : Continuous (fun q : B × Feature ↦ q.2.1.2.1))).inter
          (isClosed_singleton.preimage (by fun_prop : Continuous (fun q : B × Feature ↦ q.2.2)))))
  have hIns : range (relativeJetFeatures (graphPolygonSectionBackground (E := E) hn d₀ j)
      (graphPolygonSectionRead hn d₀ δ p F read) (0,xₚ)) ⊆ S := by
    rintro _ ⟨z,rfl⟩
    rw [relativeJetFeatures_apply,map_zero,FunLike.coe_zero,Pi.zero_apply,add_zero,
      graphPolygonSectionBackground_apply]
    exact ⟨rfl,subset_closure (mem_range_self z),hJ z,rfl⟩
  refine (closure_minimal hIns hS).trans ?_
  intro q hq
  change q.1 = xₚ ∧ _ at hq
  have hp : q.1 ∈ (Mₐ).transportParameters := hq.1.symm ▸ harmonicNormalizedSource_center_mem hn d₀
  have hz := harmonicBlockSourceFeature_closed_range_subset hn d₀ hq.2.1
  exact ⟨⟨harmonicBlockCoefficientGuard_of_surface hn d₀ δ hp hz,hp,hU hq.2.2.1⟩,
    hq.2.2.2.symm ▸ mem_ball_self hr⟩

end JainFirst.NativeInterface.V2
