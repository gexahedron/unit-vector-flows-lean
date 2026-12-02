module

public import JainFirst.Pairwise.PlaneHandleOverlapProducts
public import JainFirst.Pairwise.PlaneHandleEndSets
import all JainFirst.Pairwise.PlaneHandleLocalEnds

/-! # The topology of the actual incoming circle

The incoming circle meets the central patch in one explicitly parametrized
open arc. Its restrictions to the exterior and its overlap are the fixed
planar sections of the product descriptions.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation
local notation "νi" => horizontalTraceRotation.im

/-- The literal equatorial incoming circle in the actual reduced surface. -/
def traceIncomingCircle {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : C(Circle, planeHandle hR) where
  toFun c := ⟨equatorTraceProduct R (q, c),
    (planeHandle_mem_after hR (by linarith) (equatorTraceProduct R (q, c))
      (horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero q) hq).mpr
      (Or.inl ⟨rfl, mem_range_self c⟩)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (equatorTraceProduct_isClosedEmbedding hR).continuous.comp
      (continuous_const.prodMk continuous_id)

/-- The open arc on the incoming circle which maps into the local patch. -/
def traceIncomingLocalArc {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : Opens Circle :=
  ⟨traceIncomingCircle hR hsmall hq ⁻¹' traceCoverLocal hR hsmall,
    (traceCoverLocal_isOpen hR hsmall).preimage (traceIncomingCircle hR hsmall hq).continuous⟩

theorem horizontalTraceRotation_im_lt_one : νi < 1 := by
  have hn := horizontalTraceRotation_normSq
  rw [Complex.normSq_apply, horizontalTraceRotation_re] at hn
  nlinarith [horizontalTraceRotation_im_pos]

/-- The angular parametrization stays in the original injective longitude chart. -/
def traceIncomingLocalAngle (t : Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Ioo (0 : ℝ) (2 * Real.pi) :=
  ⟨Real.pi + 4 * νi * t.val, by
    have hl := mul_pos horizontalTraceRotation_im_pos (sub_pos.mpr t.property.1)
    have hr := mul_pos horizontalTraceRotation_im_pos (sub_pos.mpr t.property.2)
    constructor <;> nlinarith [Real.pi_gt_three, horizontalTraceRotation_im_lt_one]⟩

theorem traceIncomingLocalAngle_isEmbedding : IsEmbedding traceIncomingLocalAngle := by
  let recover : Ioo (0 : ℝ) (2 * Real.pi) → ℝ := fun θ =>
    (θ.val - Real.pi) / (4 * νi)
  have he : recover ∘ traceIncomingLocalAngle = Subtype.val := by
    funext t
    dsimp [recover, traceIncomingLocalAngle]
    field_simp [horizontalTraceRotation_im_pos.ne']
    ring
  apply IsEmbedding.of_comp (by unfold traceIncomingLocalAngle; fun_prop)
    (show Continuous recover from by fun_prop)
  rw [he]
  exact IsEmbedding.subtypeVal

/-- The incoming local arc, parametrized by the retained transverse coordinate. -/
def traceIncomingLocalArcMap : C(Ioo (-(1 / 2 : ℝ)) (1 / 2), Circle) where
  toFun t := Circle.exp (Real.pi + 4 * νi * t.val)
  continuous_toFun := by fun_prop

theorem traceIncomingLocalArcMap_isEmbedding : IsEmbedding traceIncomingLocalArcMap :=
  circleExp_interval_isOpenEmbedding.isEmbedding.comp traceIncomingLocalAngle_isEmbedding

/-- Every point of the displayed arc is on the actual local patch. -/
theorem traceIncomingLocalArcMap_mem {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q)
    (t : Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    traceIncomingLocalArcMap t ∈ traceIncomingLocalArc hR hsmall hq := by
  let p := incomingTraceCoordinates hR (-1) (by norm_num) ⟨(q, t.val), hq⟩
  have ht : |(stretchedHandleBase R p).2| < 1 / 2 := by
    rw [incomingTraceCoordinates_base]
    exact abs_lt.mpr t.property
  let u : traceLocalSource (1 / 2) := ⟨p.val, p.property, ht⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  have hp := incomingTraceCoordinates_planar_axis hR hq (-1) (by norm_num) (t := t.val)
  rw [rotation_fibre_real] at hp
  apply Prod.ext
  · change (completedLocalTrace R ν p).1 = horizontalPlanarArc R (-1) ν q
    exact congrArg Prod.fst hp
  · apply Prod.ext
    · apply Subtype.ext
      change (completedLocalTrace R ν p).2.im / 2 = 0
      rw [hp]
      simp
    · change Circle.exp (Real.pi + 2 * (completedLocalTrace R ν p).2.re) =
        Circle.exp (Real.pi + 4 * νi * t.val)
      rw [hp]
      congr 1
      simp only [Complex.ofReal_re]
      ring

/-- Every incoming point in the local patch has the displayed transverse parameter. -/
theorem traceIncomingLocalArcMap_range {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    range traceIncomingLocalArcMap = traceIncomingLocalArc hR hsmall hq := by
  ext c
  constructor
  · rintro ⟨t, rfl⟩
    exact traceIncomingLocalArcMap_mem hR hsmall hq t
  · rintro ⟨u, hu⟩
    let p := traceLocalSourceInclusion (1 / 2) u
    have hplanar : (completedLocalTrace R ν p).1 = horizontalPlanarArc R (-1) ν q :=
      congrArg (fun z : planeHandle hR => z.val.1) hu
    have hbase : (stretchedHandleBase R p).1 = q := by
      rw [← completedLocalTrace_retained_planar, hplanar]
      exact horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero q
    have he := completedLocalTrace_incoming_horizontal hR horizontalTraceRotation_re p
      (by rwa [hbase])
    have hsign : roundedHandleEndSign p = -1 := by
      have hi := congrArg Complex.im hplanar
      rw [he, horizontalPlanarArc_incoming_coordinates hR (-1)
        horizontalTraceRotation_re q hq] at hi
      have hnonzero : 4 * R * νi ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hR.ne') horizontalTraceRotation_im_pos.ne'
      have hz : (4 * R * νi) * (roundedHandleEndSign p + 1) = 0 := by
        calc
          _ = 4 * R * (roundedHandleEndSign p + 1) * νi := by ring
          _ = 0 := by simpa using hi
      have hs := (mul_eq_zero.mp hz).resolve_left hnonzero
      linarith
    rw [hsign, rotation_fibre_real] at he
    refine ⟨⟨(stretchedHandleBase R p).2, abs_lt.mp u.property.2⟩, ?_⟩
    have hc := congrArg (fun z : planeHandle hR => z.val.2.2) hu
    change Circle.exp (Real.pi + 2 * (completedLocalTrace R ν p).2.re) = c at hc
    change Circle.exp (Real.pi + 4 * νi * (stretchedHandleBase R p).2) = c
    rw [he] at hc
    convert hc using 1; simp only [Complex.ofReal_re]; congr 1; ring

/-- The actual local preimage is an open interval. -/
def traceIncomingLocalArcHomeomorph {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Ioo (-(1 / 2 : ℝ)) (1 / 2) ≃ₜ traceIncomingLocalArc hR hsmall hq :=
  traceIncomingLocalArcMap_isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (traceIncomingLocalArcMap_range hR hsmall hq))

theorem traceIncomingLocalArc_contractible {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    ContractibleSpace (traceIncomingLocalArc hR hsmall hq) := by
  let : ContractibleSpace (Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    (convex_Ioo (-(1 / 2 : ℝ)) (1 / 2)).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  exact (traceIncomingLocalArcHomeomorph hR hsmall hq).symm.contractibleSpace

theorem traceIncomingCircle_mem_exterior_iff {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (c : Circle) :
    traceIncomingCircle hR hsmall hq c ∈ traceCoverEquator hR ↔ c ∈ traceExteriorCircle := by
  constructor
  · exact And.left
  · intro hc
    have he : traceEquatorExteriorMap hR (q, ⟨c, hc⟩) ∈ traceCoverEquator hR := by
      rw [← traceEquatorExteriorMap_range hR hsmall]
      exact mem_range_self _
    exact he

/-- The two actual preimages cover the incoming circle. -/
theorem traceIncomingCircle_cover {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    (traceIncomingLocalArc hR hsmall hq : Set Circle) ∪ traceExteriorCircle = univ := by
  apply eq_univ_of_forall
  intro c
  have hc : traceIncomingCircle hR hsmall hq c ∈
      traceCoverLocal hR hsmall ∪ traceCoverEquator hR ∪ traceCoverMeridian hR := by
    rw [traceCover_union hR hsmall]
    trivial
  rcases hc with (h | h) | h
  · exact Or.inl h
  · exact Or.inr ((traceIncomingCircle_mem_exterior_iff hR hsmall hq c).mp h)
  · exact False.elim (h.2 rfl)

/-- The part of the actual reduced surface obtained before attaching the two
meridian pieces. -/
def traceEquatorialRegion {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (planeHandle hR) := traceCoverLocal hR hsmall ∪ traceCoverEquator hR

theorem traceEquatorialRegion_isOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsOpen (traceEquatorialRegion hR hsmall) :=
  (traceCoverLocal_isOpen hR hsmall).union (traceCoverEquator_isOpen hR)

/-- The incoming circle regarded as a map into its actual equatorial region. -/
def traceIncomingReducedMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : C(Circle, traceEquatorialRegion hR hsmall) where
  toFun c := ⟨traceIncomingCircle hR hsmall hq c, by
    have hc : c ∈ (traceIncomingLocalArc hR hsmall hq : Set Circle) ∪
        traceExteriorCircle := by rw [traceIncomingCircle_cover hR hsmall hq]; trivial
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr ((traceIncomingCircle_mem_exterior_iff hR hsmall hq c).mpr h)⟩
  continuous_toFun := (traceIncomingCircle hR hsmall hq).continuous.subtype_mk _

/-- The overlap in the incoming circle is the base of its actual exterior
product overlap. -/
def traceIncomingOverlapHomeomorph {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    ↥((traceIncomingLocalArc hR hsmall hq : Set Circle) ∩ traceExteriorCircle) ≃ₜ
      traceEquatorOverlapBase hR hsmall q where
  toFun c := ⟨⟨c.val, c.property.2⟩, c.property.1⟩
  invFun c := ⟨c.val.val, c.property, c.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end JainFirst.Pairwise.GraphTrace
