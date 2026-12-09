module

public import JainFirst.Unconditional.Polygon.Centre.EndCommutators
public import JainFirst.Unconditional.Polygon.Chart.CentreFredholm
import all JainFirst.Unconditional.Polygon.Chart.CentreFredholm

/-!
# End models at all ends (package C2, assembly)

`polygonEndModels_of_forall_end`: if every end `i` of the polygon completion has, beyond some
depth `start i`, end data at every cutoff (an isomorphism onto a strip model and read/write maps
with compact commutators and the exact cutoff compositions; the output of
`Centre.exists_polygonEndModel`), then one common cutoff gives `Chart.PolygonEndModels`, the end
input of `graphPolygon_isFredholm_of_endModels`. `EndModelAt R δ D i cutoff Q` is literally the
conclusion of `exists_polygonEndModel`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {d : Domain n}
  {hn : 1 ≤ n} (R : AffineEndRadii d hn) {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (δ : ℝ) (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4)

/-- The end data at end `i` with strip planes `Q` and cutoff `cutoff`. -/
@[expose] def EndModelAt (i : Fin (n + 1)) (cutoff : ℝ) (Q : Bool → ℝ → Submodule ℝ V) : Prop :=
  ∃ (eEnd : StripW1p δ Q 4 ≃L[ℝ] StripLp (E := V) 4)
    (rX : PolygonW1p S d F 4 →L[ℝ] StripW1p δ Q 4)
    (wX : StripW1p δ Q 4 →L[ℝ] PolygonW1p S d F 4)
    (rY : PolygonLp (V := V) S 4 →L[ℝ] StripLp (E := V) 4)
    (wY : StripLp (E := V) 4 →L[ℝ] PolygonLp (V := V) S 4),
    IsCompactOperator (eEnd.toContinuousLinearMap.comp rX - rY.comp D) ∧
    IsCompactOperator (D.comp wX - wY.comp eEnd.toContinuousLinearMap) ∧
    (∀ v : PolygonW1p S d F 4, (fun z ↦ ((wX (rX v)).val z).1) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • (v.val z).1) ∧
    (∀ y : PolygonLp (V := V) S 4, (wY (rY y) : ℂ → V) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • y z)

/-- **End models at one common cutoff** from end data beyond a depth at every end. -/
theorem polygonEndModels_of_forall_end
    (h : ∀ i : Fin (n + 1), ∃ (Q : Bool → ℝ → Submodule ℝ V) (start : ℝ), ∀ cutoff : ℝ,
      start < cutoff → EndModelAt R δ D i cutoff Q) :
    ∃ cutoff : ℝ, 0 ≤ cutoff ∧ Chart.PolygonEndModels hn R cutoff D := by
  classical
  choose Q start hQ using h
  let cutoff : ℝ := ∑ i, |start i| + 1
  have hcut : ∀ i, start i < cutoff := by
    intro i
    have h1 : |start i| ≤ ∑ j, |start j| :=
      Finset.single_le_sum (f := fun j ↦ |start j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (start i)
    change start i < ∑ j, |start j| + 1
    linarith
  have hpos : 0 ≤ cutoff := by
    have : 0 ≤ ∑ j, |start j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    change 0 ≤ ∑ j, |start j| + 1
    linarith
  choose eEnd rX wX rY wY hIn hOut hX hY using fun i ↦ hQ i cutoff (hcut i)
  unfold Chart.PolygonEndModels
  exact ⟨cutoff, hpos, fun i ↦ StripW1p δ (Q i) 4, fun _ ↦ StripLp (E := V) 4,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    eEnd, rX, wX, rY, wY, hIn, hOut, hX, hY⟩

end JainFirst.Unconditional.Polygon.Centre
