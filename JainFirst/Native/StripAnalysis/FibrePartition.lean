module

public import JainFirst.Native.BlockF2FibreFieldTransport
public import JainFirst.Native.StripAnalysis.Rellich
import JainFirst.Native.StripAnalysis.Sobolev

/-!
# Localized fibre maps which sum to the identity on the completed strip

A pointwise fibre partition gives exact identities on the weighted source and
target. Injectivity of the weak value map recovers the source identity including
both derivative slots.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreFieldTransport stripFibreFieldTransport_ae
  stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Point" => (ℝ × ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- A smooth bounded fibre map, with bounded first jet, respecting the indicated
strip planes. The map may vanish outside its localization patch. -/
structure StripFibreMap (P Q : Bool → ℝ → Submodule ℝ V) where
  /-- The fibre map as a function on the cylinder coordinates. -/
  toFun : (ℝ × ℝ) → V →L[ℝ] V
  /-- The fibre map is smooth up to the two edges. -/
  smooth : ContDiffOn ℝ ∞ toFun Floer.closedStrip
  /-- The exact product-rule jet symbol is essentially bounded. -/
  jetBound : MemLp (stripFibreJetField toFun) ∞ μStrip
  /-- The value symbol is essentially bounded. -/
  valueBound : MemLp toFun ∞ μStrip
  /-- Both trace planes are preserved in the direction of the map. -/
  mapsPlanes : ∀ s, MapsTo (toFun (s, 0)) (P false s) (Q false s) ∧
    MapsTo (toFun (s, 1)) (P true s) (Q true s)

namespace StripFibreMap

variable {P Q : Bool → ℝ → Submodule ℝ V} (A : StripFibreMap P Q)

/-- The localized fibre map on the actual raw strip domain. -/
def sourceMap (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p →L[ℝ] StripW1p δ Q p :=
  stripFibreFieldTransport A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p

/-- The localized fibre map on the actual target. -/
def targetMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p →L[ℝ] StripLp (E := V) p :=
  Lp.operatorMultiplication p (A.valueBound.toLp A.toFun)

theorem targetMap_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripLp (E := V) p) :
    A.targetMap p x =ᵐ[μStrip] fun z ↦ A.toFun z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae (A.valueBound.toLp A.toFun) x,
    A.valueBound.coeFn_toLp] with z hx hA
  change A.targetMap p x z = _ at hx
  rw [hx, hA]

theorem sourceMap_value_ae (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    stripGrowingValueL δ Q p (A.sourceMap δ p x) =ᵐ[μStrip]
      fun z ↦ A.toFun z (stripGrowingValueL δ P p x z) := by
  let y := A.sourceMap δ p x
  filter_upwards [stripGrowingValueL_ae δ Q p y, stripGrowingValueL_ae δ P p x,
    stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p x]
    with z hy hx hA
  change y.val z = _ at hA
  rw [hy, hx, hA, stripFibreJetField_apply]

end StripFibreMap

variable [CompleteSpace V]

private theorem stripGrowingValueL_injective (δ : ℝ) (hδ : 0 ≤ δ)
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Injective (stripGrowingValueL δ P p) := by
  intro x y hxy
  apply stripSobolevValue_injective δ hδ P p
  apply Lp.ext
  filter_upwards [stripSobolevValue_ae δ hδ P p x, stripSobolevValue_ae δ hδ P p y,
    stripGrowingValueL_ae δ P p x, stripGrowingValueL_ae δ P p y]
    with z hx hy hvx hvy
  have h := congrArg (fun u : StripLp (E := V) p ↦ u z) hxy
  rw [hvx, hvy] at h
  rw [hx, hy, h]

variable {ι : Type} [Fintype ι] {P : Bool → ℝ → Submodule ℝ V}
  {Q : ι → Bool → ℝ → Submodule ℝ V}
  (A : ∀ i, StripFibreMap P (Q i)) (B : ∀ i, StripFibreMap (Q i) P)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A finite pointwise partition of the identity gives the exact partition of the
source in the raw weighted strip norm. -/
theorem stripFibrePartition_source (δ : ℝ) (hδ : 0 ≤ δ)
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V, ∑ i, (B i).toFun z ((A i).toFun z v) = v) :
    (∑ i, ((B i).sourceMap δ p).comp ((A i).sourceMap δ p)) =
      ContinuousLinearMap.id ℝ (StripW1p δ P p) := by
  classical
  ext1 x
  apply stripGrowingValueL_injective δ hδ P p
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_sum]
  let v := stripGrowingValueL δ P p x
  let read := fun i ↦ stripGrowingValueL δ P p ((B i).sourceMap δ p ((A i).sourceMap δ p x))
  have hread (i : ι) : read i =ᵐ[μStrip] fun z ↦ (B i).toFun z ((A i).toFun z (v z)) := by
    filter_upwards [(B i).sourceMap_value_ae δ p ((A i).sourceMap δ p x),
      (A i).sourceMap_value_ae δ p x] with z hb ha
    rw [hb, ha]
  apply Lp.ext
  change ⇑(∑ i, read i) =ᵐ[μStrip] v
  filter_upwards [Lp.coeFn_finsetSum Finset.univ read, ae_all_iff.2 hread, hpartition] with z hs hr hp
  rw [hs, Finset.sum_apply]
  simp_rw [hr]
  exact hp _

omit [CompleteSpace V] in
/-- A finite pointwise partition of the identity gives the exact partition of the
actual equation target. -/
theorem stripFibrePartition_target
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V, ∑ i, (B i).toFun z ((A i).toFun z v) = v) :
    (∑ i, ((B i).targetMap p).comp ((A i).targetMap p)) =
      ContinuousLinearMap.id ℝ (StripLp (E := V) p) := by
  classical
  ext1 x
  let read := fun i ↦ (B i).targetMap p ((A i).targetMap p x)
  have hread (i : ι) : read i =ᵐ[μStrip] fun z ↦ (B i).toFun z ((A i).toFun z (x z)) := by
    filter_upwards [(B i).targetMap_ae p ((A i).targetMap p x), (A i).targetMap_ae p x]
      with z hb ha
    rw [hb, ha]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  apply Lp.ext
  change ⇑(∑ i, read i) =ᵐ[μStrip] x
  filter_upwards [Lp.coeFn_finsetSum Finset.univ read, ae_all_iff.2 hread, hpartition] with z hs hr hp
  rw [hs, Finset.sum_apply]
  simp_rw [hr]
  exact hp _

end JainFirst.Native.StripAnalysis
