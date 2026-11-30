module

public import JainFirst.NativeInterface.PolygonSmoothCore
public import JainFirst.NativeInterface.V2.Sobolev
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The bounded completed value gives the literal native trace along each
open labelled side. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {n : ℕ} (d : Domain n)

private def sideStart (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
  else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem sideStart_lt (i : Fin (n + 1)) : sideStart d i < d.angle i := by
  by_cases hi : i.val = 0
  · simpa [sideStart, hi] using lt_of_lt_of_le (sub_neg.mpr (d.angle_lt (Fin.last n)))
      (d.angle_nonneg i)
  · have hlt : i.val - 1 < i.val := by omega
    simpa [sideStart, hi] using d.ordered
      (show (⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (n + 1)) < i from hlt)

/-- True constant-speed angular parametrization of the original open side. -/
def polygonTraceArc (i : Fin (n + 1)) (t : ℝ) : ℂ :=
  Complex.exp (((sideStart d i + (d.angle i - sideStart d i) * t : ℝ) : ℂ) * Complex.I)

theorem continuous_polygonTraceArc (i : Fin (n + 1)) : Continuous (polygonTraceArc d i) := by
  unfold polygonTraceArc
  fun_prop

theorem polygonTraceArc_image (i : Fin (n + 1)) :
    polygonTraceArc d i '' Ioo (0 : ℝ) 1 = d.side i := by
  let a := sideStart d i
  let b := d.angle i
  have hab : a < b := sideStart_lt d i
  have hpos := sub_pos.2 hab
  change (fun t : ℝ ↦ Complex.exp (((a + (b - a) * t : ℝ) : ℂ) * Complex.I)) '' Ioo 0 1 =
    (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' Ioo a b
  rw [show (fun t : ℝ ↦ Complex.exp (((a + (b - a) * t : ℝ) : ℂ) * Complex.I)) =
    (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘ (fun t ↦ a + (b - a) * t) from rfl,
    image_comp]
  congr 1
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by linarith only [mul_pos hpos hs.1],
      by linarith only [mul_lt_mul_of_pos_left hs.2 hpos]⟩
  · intro ht
    refine ⟨(t - a) / (b - a), ⟨div_pos (sub_pos.2 ht.1) hpos,
      (div_lt_one hpos).2 (sub_lt_sub_right ht.2 a)⟩, ?_⟩
    change a + (b - a) * ((t - a) / (b - a)) = t
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
    ring

private theorem polygonTraceArc_mem_surface (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : polygonTraceArc d i t ∈ d.surface := by
  have hI : polygonTraceArc d i t ∈ d.side i := by
    rw [← polygonTraceArc_image]
    exact mem_image_of_mem _ ht
  have hall : polygonTraceArc d i t ∈ ⋃ i, d.side i := mem_iUnion.2 ⟨i, hI⟩
  rw [DiscBoundaryExpansion.originalSides_partition d] at hall
  exact hall.1

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "W" => PolygonW1p S d F p

/-- The actual completed trace, computed in the exact original polygon
weights and the chosen arclength parameter. -/
theorem exists_polygonTraceRealization
    (read : W →L[ℝ] (↥d.surface →ᵇ V))
    (hRead : ∀ (ξ : ℂ → V) (v : W), ContDiffOn ℝ ∞ ξ d.surface →
      (v.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ →
      ∀ w : d.surface, read v w = ξ w.val)
    (i : Fin (n + 1)) :
    ∃ trace : W →L[ℝ] Lp V p (volume.restrict (Ioo (0 : ℝ) 1)),
      V2.TraceRealization S F p (polygonTraceArc d i) i trace := by
  let T := Ioo (0 : ℝ) 1
  let μ : Measure T := (volume : Measure ℝ).comap (Subtype.val : T → ℝ)
  have hmT : MeasurableSet T := measurableSet_Ioo
  have hme : MeasurableEmbedding (Subtype.val : T → ℝ) := MeasurableEmbedding.subtype_coe hmT
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = (volume : Measure ℝ) T by
      rw [Measure.comap_apply _ hme.injective (fun _ h ↦ hme.measurableSet_image.2 h) _ MeasurableSet.univ]
      rw [image_univ, Subtype.range_coe]]
    simp [T, Real.volume_Ioo]⟩
  let γ : C(T, d.surface) :=
    ⟨fun t ↦ ⟨polygonTraceArc d i t, polygonTraceArc_mem_surface d i t.property⟩,
      ((continuous_polygonTraceArc d i).comp continuous_subtype_val).subtype_mk _⟩
  let R : (d.surface →ᵇ V) →L[ℝ] (T →ᵇ V) :=
    { toFun := fun f ↦ f.compContinuous γ
      map_add' := fun a b ↦ by ext t; rfl
      map_smul' := fun r a ↦ by ext t; rfl
      cont := BoundedContinuousFunction.continuous_compContinuous γ }
  let L : Lp V p (volume.restrict T) ≃ₗᵢ[ℝ] Lp V p μ :=
    Lp.comapSubtypeEquivₗᵢ ℝ volume hmT
  let I := (BoundedContinuousFunction.toLp p μ ℝ).comp (R.comp read)
  let trace := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp I
  refine ⟨trace, polygonTraceArc_image d i, fun ξ v hξ hjet ↦ ?_⟩
  apply (ae_restrict_iff_subtype hmT).2
  have he := Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) hmT (trace v)
  change L (L.symm (I v)) =ᵐ[μ] (fun t : T ↦ trace v t.val) at he
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  have hf := BoundedContinuousFunction.coeFn_toLp p μ ℝ (R (read v))
  exact he.symm.trans (hf.trans (ae_of_all _ fun t ↦
    hRead ξ v hξ hjet (γ t)))

end JainFirst.NativeInterface
