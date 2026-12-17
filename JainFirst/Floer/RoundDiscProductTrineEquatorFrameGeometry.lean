module

public import JainFirst.Floer.RoundDiscProductTrineEquatorSection
public import JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundDiscProductTangentFrame

/-! True product inverse frame bounds and the exact two embedded boundary
tangent ranges at every allowed physical trine–equator chart state. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2 JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "V₁" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "mapₚ(" hq "," d "," a ")" => roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "frameₚ" => roundTrineEquatorNativeFrame

private theorem prod_frame_apply (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (x : W(i)) (z : ℂ)
    (v : TangentSpace Iₚ (mapₚ(hq,d,a) x z)) :
    frameₚ hq i d a x z v = (d.frame (E(i) x).1 z v.1,
      roundDiscEquatorNativeFrame hq a (E(i) x).2 z v.2) :=
  roundDiscProductTangentFrame_apply (I := triangleModel) (J := 𝓡 2)
    (d.frame (E(i) x).1 z) (roundDiscEquatorNativeFrame hq a (E(i) x).2 z) v

/-- The selected frame of the true product tube has one two-sided constant
on the full native region, with no bound assumed for the product. -/
theorem exists_roundTrineEquatorNativeFrame_bounds (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : W(i), ∀ z : K,
      (E(i) x).1 ∈ d.U → (E(i) x).2 ∈ roundDiscEquatorNativeRegion hq →
      ∀ v : TangentSpace Iₚ (mapₚ(hq,d,a) x z),
        ‖frameₚ hq i d a x z v‖ ≤ C * ‖tangentSpaceCastModel Iₚ (mapₚ(hq,d,a) x z) v‖ ∧
          ‖tangentSpaceCastModel Iₚ (mapₚ(hq,d,a) x z) v‖ ≤ C * ‖frameₚ hq i d a x z v‖ := by
  obtain ⟨C₁, hC₁, hB₁⟩ := d.frame_bounds
  obtain ⟨C₂, _, hB₂⟩ := exists_roundDiscEquatorNativeFrame_bounds hq a
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun x z h₁ h₂ w ↦ ?_⟩
  let x₁ := (E(i) x).1
  let x₂ := (E(i) x).2
  let A := d.frame x₁ z
  let B := roundDiscEquatorNativeFrame hq a x₂ z
  let s := tangentSpaceCastModel triangleModel (d.map x₁ z) w.1
  let t := tangentSpaceCastModel (𝓡 2) (roundDiscEquatorNativeMap hq a x₂ z) w.2
  have ha := hB₁ x₁ h₁ z z.property w.1
  have hb := hB₂ x₂ h₂ z w.2
  rw [prod_frame_apply]
  change max ‖A w.1‖ ‖B w.2‖ ≤ C * max ‖s‖ ‖t‖ ∧
    max ‖s‖ ‖t‖ ≤ C * max ‖A w.1‖ ‖B w.2‖
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · exact ha.1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le))
  · exact hb.1.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le))
  · exact ha.2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le))
  · exact hb.2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le))

/-- The two boundary rows are the true moving trine inclusion and the
actual real Cayley embedded equator tangent at the physical boundary value. -/
theorem roundTrineEquatorNativeFrame_boundary (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (x : W(i))
    (h₁ : (E(i) x).1 ∈ d.U) (h₂ : (E(i) x).2 ∈ roundDiscEquatorNativeRegion hq) (w : Circle) :
    let z := ((circleInclusion w : K) : ℂ)
    let y := mapₚ(hq,d,a) x z
    let c := (roundDiscEquatorModelLinear (roundDiscEquatorNativeValue hq (E(i) x).2 (circleInclusion w))).re
    ∃ h : y.1 ∈ triangle,
      ∀ v : TangentSpace Iₚ y,
        frameₚ hq i d a x z v ∈ (roundTrineAmbientPlanes i z).prod (roundDiscEquatorNativePlanes z) ↔
          v.1 ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) ⟨y.1, h⟩).range ∧
          v.2 ∈ (mfderiv 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ (roundDiscEquatorRealPoint a s).val) c).range := by
  obtain ⟨hh, ht⟩ := d.frame_tangent (E(i) x).1 h₁ w
  refine ⟨hh, fun v ↦ ?_⟩
  rw [prod_frame_apply]
  change (d.frame (E(i) x).1 w v.1 ∈ roundTrineAmbientPlanes i w ∧
    roundDiscEquatorNativeFrame hq a (E(i) x).2 (circleInclusion w) v.2 ∈ roundDiscEquatorNativePlanes w) ↔ _
  exact (ht v.1).and (roundDiscEquatorNativeFrame_boundary hq a h₂ w v.2)

end JainFirst.NativeInterface.V2
