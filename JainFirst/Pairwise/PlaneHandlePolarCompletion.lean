module

public import JainFirst.Pairwise.PlaneHandleHeightBand
public import JainFirst.Pairwise.SpherePolarBandTopology

/-! # The actual polar completion and its height cover

The completed trace is a subset of the native ambient product: the
previously constructed lifted equatorial region together with the two
ordinary product caps along the meridian planar arc. All cover members
are described by inequalities in the sphere height coordinate.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift SpherePolarCapTopology

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation
local notation "M" => (ℂ × (UnitSphere × UnitSphere))

/-- The height in the second native sphere. -/
def traceNativeHeight : C(M, ℝ) where
  toFun p := (p.2.2 : Vec3) 2
  continuous_toFun := by fun_prop

/-- A native polar product cap along the actual meridian planar arc. -/
def traceNativePolarMap {R : ℝ} (hR : 0 < R) (sign : ℝ) :
    C(ℝ × polarCap sign (1 / 4), M) where
  toFun p := polarArc (horizontalPlanarArc R 1 ν) (p.1, p.2.val)
  continuous_toFun :=
    (horizontalPlanarCaps_isClosedEmbedding hR 1 horizontalTraceRotation_ne_zero).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem traceNativePolarMap_isEmbedding {R : ℝ} (hR : 0 < R) (sign : ℝ) :
    IsEmbedding (traceNativePolarMap hR sign) :=
  (horizontalPlanarCaps_isClosedEmbedding hR 1 horizontalTraceRotation_ne_zero).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

def traceNativePolarRegion {R : ℝ} (hR : 0 < R) (sign : ℝ) : Set M :=
  range (traceNativePolarMap hR sign)

/-- The concrete completed trace, including both poles in the native sphere product. -/
def traceNativeCompletion {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : Set M :=
  traceNativeEquatorialRegion hR hsmall ∪ traceNativePolarRegion hR 1 ∪
    traceNativePolarRegion hR (-1)

theorem traceNativePolarRegion_subset_completion {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    traceNativePolarRegion hR sign ⊆ traceNativeCompletion hR hsmall := by
  rcases sq_eq_one_iff.mp hsign with rfl | rfl
  · exact subset_union_of_subset_left subset_union_right _
  · exact subset_union_right

theorem traceNativeEquatorialRegion_height_lt {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p : M} (hp : p ∈ traceNativeEquatorialRegion hR hsmall) :
    |traceNativeHeight p| < traceHeightRadius := by
  obtain ⟨⟨x, v⟩, rfl⟩ := hp
  change |-(x.val.val.2.1 : ℝ)| < traceHeightRadius
  rw [abs_neg]
  exact (traceEquatorialRegion_mem_iff_height hR hsmall x.val).mp x.property

theorem traceNativePolarRegion_height_gt {R sign : ℝ} (hR : 0 < R)
    {p : M} (hp : p ∈ traceNativePolarRegion hR sign) :
    1 / 4 < sign * traceNativeHeight p := by
  obtain ⟨⟨q, b⟩, rfl⟩ := hp
  exact b.property

/-- In a polar height range, every point of the actual equatorial lift is
already on the corresponding native polar product. -/
theorem traceNativeEquatorialRegion_mem_polar_of_height {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) {p : M}
    (hp : p ∈ traceNativeEquatorialRegion hR hsmall)
    (hh : 1 / 4 < sign * traceNativeHeight p) : p ∈ traceNativePolarRegion hR sign := by
  obtain ⟨⟨x, v⟩, rfl⟩ := hp
  have hn : (-sign) ^ 2 = 1 := by simpa using hsign
  have hx : x.val ∈ traceCoverSignedMeridian hR (-sign) := by
    change 1 / 4 < -sign * (x.val.val.2.1 : ℝ)
    change 1 / 4 < sign * -(x.val.val.2.1 : ℝ) at hh
    nlinarith
  rw [← traceMeridianExteriorMap_range hR hsmall hn] at hx
  obtain ⟨⟨q, h⟩, he⟩ := hx
  let b := point (negHeight (traceSignedHeightInclusion (-sign) h)) v
  have hb : b ∈ polarCap sign (1 / 4) := by
    change 1 / 4 < sign * -(h.val : ℝ)
    have ht := h.property.2
    change 1 / 4 < -sign * h.val at ht
    nlinarith
  refine ⟨(q, ⟨b, hb⟩), ?_⟩
  change polarArc (horizontalPlanarArc R 1 ν) (q, b) =
    (x.val.val.1, (lift x.val.val.2 v : UnitSphere × UnitSphere))
  have he' := congrArg Subtype.val he
  rw [← he']
  exact horizontalPlanarCaps_nonpolar_overlap R 1 ν q (traceSignedHeightInclusion (-sign) h) v

/-- A point of a native polar cap is in the equatorial region exactly below
the outer height of the central patch. -/
theorem traceNativePolarMap_mem_equatorial_iff {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) (p : ℝ × polarCap sign (1 / 4)) :
    traceNativePolarMap hR sign p ∈ traceNativeEquatorialRegion hR hsmall ↔
      |traceNativeHeight (traceNativePolarMap hR sign p)| < traceHeightRadius := by
  constructor
  · exact traceNativeEquatorialRegion_height_lt hR hsmall
  · intro hh
    have hb : ((p.2.val : UnitSphere) : Vec3) 2 ∈ Ioo (-1 : ℝ) 1 := by
      change |(p.2.val : Vec3) 2| < traceHeightRadius at hh
      constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2, traceHeightRadius_lt_half]
    have hbr : p.2.val ∈ range nativeCirclePoint := by rw [nativeCirclePoint_range]; exact hb
    obtain ⟨⟨h, c⟩, he⟩ := hbr
    have hheight : (h : ℝ) = (p.2.val : Vec3) 2 := congrArg (fun b : UnitSphere => (b : Vec3) 2) he
    have ha : 1 / 4 < |(h : ℝ)| := by
      have hp := p.2.property
      change 1 / 4 < sign * (p.2.val : Vec3) 2 at hp
      rw [← hheight] at hp
      exact traceSignedHeight_abs_gt hsign hp
    let z : planeHandle hR := ⟨meridianTraceProduct R (p.1, negHeight h),
      Or.inr ⟨Or.inr (mem_range_self _), by
        apply (surgeryMeridian_mem_core_iff _).not.mpr
        simpa only [negHeight_coe, abs_neg] using not_le_of_gt ha⟩⟩
    have hz : z ∈ traceEquatorialRegion hR hsmall := by
      apply (traceEquatorialRegion_mem_iff_height hR hsmall z).mpr
      change |-(h : ℝ)| < traceHeightRadius
      rw [abs_neg, hheight]
      exact hh
    refine ⟨(⟨z, hz⟩, c), ?_⟩
    have hn : negHeight (negHeight h) = h := by
      apply Subtype.ext
      simp only [negHeight_coe, neg_neg]
    have ho := horizontalPlanarCaps_nonpolar_overlap R 1 ν p.1 (negHeight h) c
    rw [hn] at ho
    change polarArc (horizontalPlanarArc R 1 ν) (p.1, nativeCirclePoint (h, c)) = _ at ho
    rw [he] at ho
    exact ho.symm

/-- On the completed native trace the equatorial part is an ordinary open
height band, including at the junctions with both polar products. -/
theorem traceNativeCompletion_equatorial_iff_height {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p : M} (hp : p ∈ traceNativeCompletion hR hsmall) :
    p ∈ traceNativeEquatorialRegion hR hsmall ↔ |traceNativeHeight p| < traceHeightRadius := by
  constructor
  · exact traceNativeEquatorialRegion_height_lt hR hsmall
  · intro hh
    rcases hp with (hp | hp) | hp
    · exact hp
    · obtain ⟨z, rfl⟩ := hp
      exact (traceNativePolarMap_mem_equatorial_iff hR hsmall (by norm_num) z).mpr hh
    · obtain ⟨z, rfl⟩ := hp
      exact (traceNativePolarMap_mem_equatorial_iff hR hsmall (by norm_num) z).mpr hh

/-- Each polar part is exactly the corresponding open height cut in the
actual completed trace. -/
theorem traceNativeCompletion_polar_iff_height {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) {p : M}
    (hp : p ∈ traceNativeCompletion hR hsmall) :
    p ∈ traceNativePolarRegion hR sign ↔ 1 / 4 < sign * traceNativeHeight p := by
  constructor
  · exact traceNativePolarRegion_height_gt hR
  · intro hh
    rcases hp with (hp | hp) | hp
    · exact traceNativeEquatorialRegion_mem_polar_of_height hR hsmall hsign hp hh
    · have hpos := traceNativePolarRegion_height_gt hR hp
      rcases sq_eq_one_iff.mp hsign with rfl | rfl
      · exact hp
      · change 1 / 4 < -1 * traceNativeHeight p at hh
        linarith
    · have hneg := traceNativePolarRegion_height_gt hR hp
      rcases sq_eq_one_iff.mp hsign with rfl | rfl
      · change 1 / 4 < 1 * traceNativeHeight p at hh
        linarith
      · exact hp

/-- The full original nonpolar lift of the actual reduced surface. -/
def traceNativeNonpolarMap {R : ℝ} (hR : 0 < R) : C(planeHandle hR × Circle, M) where
  toFun := traceLift (fun p : planeHandle hR => p.val)
  continuous_toFun := (isEmbedding_traceLift IsEmbedding.subtypeVal).continuous

theorem traceNativeNonpolarMap_mem_polar_of_height {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) (p : planeHandle hR × Circle)
    (hh : 1 / 4 < sign * traceNativeHeight (traceNativeNonpolarMap hR p)) :
    traceNativeNonpolarMap hR p ∈ traceNativePolarRegion hR sign := by
  have hn : (-sign) ^ 2 = 1 := by simpa using hsign
  have hx : p.1 ∈ traceCoverSignedMeridian hR (-sign) := by
    change 1 / 4 < -sign * (p.1.val.2.1 : ℝ)
    change 1 / 4 < sign * -(p.1.val.2.1 : ℝ) at hh
    nlinarith
  rw [← traceMeridianExteriorMap_range hR hsmall hn] at hx
  obtain ⟨⟨q, h⟩, he⟩ := hx
  let b := point (negHeight (traceSignedHeightInclusion (-sign) h)) p.2
  have hb : b ∈ polarCap sign (1 / 4) := by
    change 1 / 4 < sign * -(h.val : ℝ)
    have ht : 1 / 4 < -sign * h.val := h.property.2
    nlinarith
  refine ⟨(q, ⟨b, hb⟩), ?_⟩
  change polarArc (horizontalPlanarArc R 1 ν) (q, b) =
    (p.1.val.1, (lift p.1.val.2 p.2 : UnitSphere × UnitSphere))
  have he' := congrArg Subtype.val he
  rw [← he']
  exact horizontalPlanarCaps_nonpolar_overlap R 1 ν q (traceSignedHeightInclusion (-sign) h) p.2

theorem traceNativeNonpolarMap_mem_completion {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : planeHandle hR × Circle) :
    traceNativeNonpolarMap hR p ∈ traceNativeCompletion hR hsmall := by
  by_cases hh : |traceNativeHeight (traceNativeNonpolarMap hR p)| < traceHeightRadius
  · have hx : p.1 ∈ traceEquatorialRegion hR hsmall := by
      apply (traceEquatorialRegion_mem_iff_height hR hsmall p.1).mpr
      change |-(p.1.val.2.1 : ℝ)| < traceHeightRadius at hh
      simpa only [abs_neg] using hh
    exact Or.inl (Or.inl ⟨(⟨p.1, hx⟩, p.2), rfl⟩)
  · have hh' : 1 / 4 < |traceNativeHeight (traceNativeNonpolarMap hR p)| :=
      traceHeightRadius_gt_quarter.trans_le (le_of_not_gt hh)
    rcases lt_abs.mp hh' with hp | hn
    · apply traceNativePolarRegion_subset_completion hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1)
      exact traceNativeNonpolarMap_mem_polar_of_height hR hsmall (by norm_num) p (by simpa using hp)
    · apply traceNativePolarRegion_subset_completion hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1)
      exact traceNativeNonpolarMap_mem_polar_of_height hR hsmall (by norm_num) p (by simpa using hn)

/-- The nonpolar part of either cap is already part of the original lift. -/
theorem traceNativePolarMap_mem_nonpolar {R sign : ℝ} (hR : 0 < R)
    (hsign : sign ^ 2 = 1) (p : ℝ × polarCap sign (1 / 4))
    (hh : |traceNativeHeight (traceNativePolarMap hR sign p)| < 1) :
    traceNativePolarMap hR sign p ∈ range (traceNativeNonpolarMap hR) := by
  have hbr : p.2.val ∈ range nativeCirclePoint := by
    rw [nativeCirclePoint_range]
    exact abs_lt.mp hh
  obtain ⟨⟨h, c⟩, he⟩ := hbr
  have hheight : (h : ℝ) = (p.2.val : Vec3) 2 := congrArg (fun b : UnitSphere => (b : Vec3) 2) he
  have ha : 1 / 4 < |(h : ℝ)| := by
    have hp : 1 / 4 < sign * (p.2.val : Vec3) 2 := p.2.property
    rw [← hheight] at hp
    exact traceSignedHeight_abs_gt hsign hp
  let z : planeHandle hR := ⟨meridianTraceProduct R (p.1, negHeight h),
    Or.inr ⟨Or.inr (mem_range_self _), by
      apply (surgeryMeridian_mem_core_iff _).not.mpr
      simpa only [negHeight_coe, abs_neg] using not_le_of_gt ha⟩⟩
  refine ⟨(z, c), ?_⟩
  have hn : negHeight (negHeight h) = h := by
    apply Subtype.ext
    simp only [negHeight_coe, neg_neg]
  have ho := horizontalPlanarCaps_nonpolar_overlap R 1 ν p.1 (negHeight h) c
  rw [hn] at ho
  change polarArc (horizontalPlanarArc R 1 ν) (p.1, nativeCirclePoint (h, c)) = _ at ho
  rw [he] at ho
  exact ho.symm

/-- The two native polar curves, specified by height ±1 on the unit sphere. -/
def traceNativePolarPoles (R : ℝ) : Set M :=
  {p | ∃ q : ℝ, ∃ b : UnitSphere, |(b : Vec3) 2| = 1 ∧
    polarArc (horizontalPlanarArc R 1 ν) (q, b) = p}

/-- The completed set is exactly the original full nonpolar lift together
with its two actual polar curves. Thus the height cover completes the
specified geometric trace and does not replace it by an abstract space. -/
theorem traceNativeCompletion_eq_nonpolar_union_poles {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : traceNativeCompletion hR hsmall =
      range (traceNativeNonpolarMap hR) ∪ traceNativePolarPoles R := by
  ext p
  constructor
  · rintro ((hp | hp) | hp)
    · obtain ⟨⟨x, v⟩, rfl⟩ := hp
      exact Or.inl ⟨(x.val, v), rfl⟩
    all_goals
      obtain ⟨⟨q, b⟩, rfl⟩ := hp
      by_cases hh : |(b.val : Vec3) 2| < 1
      · exact Or.inl (traceNativePolarMap_mem_nonpolar hR (by norm_num) (q, b) hh)
      · refine Or.inr ⟨q, b.val, ?_, rfl⟩
        have hn := horizontal_norm_sq b.val
        nlinarith [sq_nonneg ‖horizontal b.val‖, sq_abs ((b.val : Vec3) 2),
          abs_nonneg ((b.val : Vec3) 2), le_of_not_gt hh]
  · rintro (⟨x, rfl⟩ | ⟨q, b, hb, rfl⟩)
    · exact traceNativeNonpolarMap_mem_completion hR hsmall x
    · have hh : 1 / 4 < |(b : Vec3) 2| := by rw [hb]; norm_num
      rcases lt_abs.mp hh with hp | hn
      · apply traceNativePolarRegion_subset_completion hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1)
        exact ⟨(q, ⟨b, by simpa [polarCap] using hp⟩), rfl⟩
      · apply traceNativePolarRegion_subset_completion hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1)
        exact ⟨(q, ⟨b, by simpa [polarCap] using hn⟩), rfl⟩

end JainFirst.Pairwise.GraphTrace
