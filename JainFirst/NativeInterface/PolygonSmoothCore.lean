module

public import JainFirst.NativeInterface.PolygonSurfaceLp
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.NativeInterface.Sobolev

/-! Exact smooth representatives of the declared native polygon jets form
a linear domain with dense image in the original completed jet space. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} (S : SobolevData) (d : Domain n) (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "W" => PolygonW1p S d F p
local notation "Raw" => Lp (V × V × V) p S.measure

theorem ae_mem_polygonOpenDisc : ∀ᵐ w ∂S.measure, w ∈ Floer.openDisc :=
  ae_restrict_mem isOpen_ball.measurableSet

private theorem weightedJet_add {ξ η : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) (hη : ContDiffOn ℝ ∞ η d.surface)
    {w : ℂ} (hw : w ∈ d.surface) :
    weightedJet S d (ξ + η) w = weightedJet S d ξ w + weightedJet S d η w := by
  have hdξ := hξ.differentiableOn (by simp) w hw
  have hdη := hη.differentiableOn (by simp) w hw
  simp only [weightedJet, fderivWithin_add (d.uniqueDiffOn_surface w hw) hdξ hdη,
    Pi.add_apply, add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]

private theorem weightedJet_smul (c : ℝ) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    weightedJet S d (c • ξ) w = c • weightedJet S d ξ w := by
  have hdξ := hξ.differentiableOn (by simp) w hw
  rw [weightedJet, weightedJet, fderivWithin_const_smul (d.uniqueDiffOn_surface w hw) hdξ]
  simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm]

/-- Every represented field carries exactly the original raw weighted jet.
The arbitrary smooth representative clause is stronger than testing only
the initially compactly supported generators. -/
def polygonSmoothRepresented : Submodule ℝ ((ℂ → V) × W) where
  carrier := {a | ContDiffOn ℝ ∞ a.1 d.surface ∧
    (a.2.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d a.1}
  zero_mem' := by
    refine ⟨contDiffOn_const, (Lp.coeFn_zero (V × V × V) p S.measure).trans ?_⟩
    exact ae_of_all _ fun w ↦ by simp [weightedJet]; rfl
  add_mem' := by
    rintro a b ⟨ha, hva⟩ ⟨hb, hvb⟩
    refine ⟨ha.add hb, ?_⟩
    filter_upwards [Lp.coeFn_add a.2.val b.2.val, hva, hvb, ae_mem_polygonOpenDisc S]
      with w hw hwa hwb hwo
    change ((a.2.val + b.2.val : Raw) : ℂ → V × V × V) w = weightedJet S d (a.1 + b.1) w
    rw [hw, Pi.add_apply, hwa, hwb, weightedJet_add S d ha hb
      (DiscBoundaryExpansion.openDisc_subset_surface d hwo)]
  smul_mem' := by
    rintro c a ⟨ha, hva⟩
    refine ⟨ha.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c a.2.val, hva, ae_mem_polygonOpenDisc S]
      with w hw hwa hwo
    change ((c • a.2.val : Raw) : ℂ → V × V × V) w = weightedJet S d (c • a.1) w
    rw [hw, Pi.smul_apply, hwa, weightedJet_smul S d c ha
      (DiscBoundaryExpansion.openDisc_subset_surface d hwo)]

/-- The actual raw represented coordinate, as a linear map to the prescribed completion. -/
def polygonRepresentedInclusion : polygonSmoothRepresented S d F p →ₗ[ℝ] W :=
  (LinearMap.snd ℝ _ _).comp (polygonSmoothRepresented S d F p).subtype

theorem denseRange_polygonRepresentedInclusion :
    DenseRange (polygonRepresentedInclusion S d F p) := by
  let R := (LinearMap.range (polygonRepresentedInclusion S d F p)).map (W).subtype
  have hspan : Submodule.span ℝ (polygonCore S d F p) ≤ R := by
    apply Submodule.span_le.mpr
    rintro v ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hv : v ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    exact ⟨⟨v, hv⟩, ⟨⟨(ξ, ⟨v, hv⟩), hξ, hreal⟩, rfl⟩, rfl⟩
  have hcl : W ≤ R.topologicalClosure := Submodule.topologicalClosure_mono hspan
  intro v
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change v.val ∈ closure ((Subtype.val : W → Raw) '' range (polygonRepresentedInclusion S d F p))
  have he : (R : Set Raw) = (Subtype.val : W → Raw) '' range (polygonRepresentedInclusion S d F p) := by
    ext w
    rfl
  rw [← he]
  exact hcl v.property

end JainFirst.NativeInterface
