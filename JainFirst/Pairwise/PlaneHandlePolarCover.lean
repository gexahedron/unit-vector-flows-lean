module

public import JainFirst.Pairwise.PlaneHandlePolarCompletion

/-! # The actual open polar cover

The equatorial member and the two polar members are open height cuts in
the native completed trace. Their product parametrizations establish
contractibility of each polar member and path connectedness of both
intersections with the equatorial member.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift SpherePolarCapTopology

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation

def traceNativeCentralOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Opens (traceNativeCompletion hR hsmall) :=
  ⟨{p | |traceNativeHeight p.val| < traceHeightRadius},
    isOpen_lt ((traceNativeHeight.continuous.comp continuous_subtype_val).abs) continuous_const⟩

def traceNativePolarOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (sign : ℝ) :
    Opens (traceNativeCompletion hR hsmall) :=
  ⟨{p | 1 / 4 < sign * traceNativeHeight p.val},
    isOpen_lt continuous_const (continuous_const.mul
      (traceNativeHeight.continuous.comp continuous_subtype_val))⟩

def traceNativeCentralMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceNativeEquatorialRegion hR hsmall, traceNativeCompletion hR hsmall) where
  toFun p := ⟨p.val, Or.inl (Or.inl p.property)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem traceNativeCentralMap_isEmbedding {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsEmbedding (traceNativeCentralMap hR hsmall) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact IsEmbedding.subtypeVal

theorem traceNativeCentralMap_range {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    range (traceNativeCentralMap hR hsmall) = traceNativeCentralOpen hR hsmall := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact traceNativeEquatorialRegion_height_lt hR hsmall x.property
  · intro hp
    exact ⟨⟨p.val, (traceNativeCompletion_equatorial_iff_height hR hsmall p.property).mpr hp⟩, rfl⟩

def traceNativeCentralHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceNativeEquatorialRegion hR hsmall ≃ₜ traceNativeCentralOpen hR hsmall :=
  (traceNativeCentralMap_isEmbedding hR hsmall).toHomeomorph.trans
    (Homeomorph.setCongr (traceNativeCentralMap_range hR hsmall))

def traceNativeCapMap {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : C(ℝ × polarCap sign (1 / 4), traceNativeCompletion hR hsmall) where
  toFun p := ⟨traceNativePolarMap hR sign p,
    traceNativePolarRegion_subset_completion hR hsmall hsign (mem_range_self _)⟩
  continuous_toFun := (traceNativePolarMap hR sign).continuous.subtype_mk _

theorem traceNativeCapMap_isEmbedding {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : IsEmbedding (traceNativeCapMap hR hsmall hsign) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact traceNativePolarMap_isEmbedding hR sign

theorem traceNativeCapMap_range {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) :
    range (traceNativeCapMap hR hsmall hsign) = traceNativePolarOpen hR hsmall sign := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.property
  · intro hp
    obtain ⟨x, hx⟩ := (traceNativeCompletion_polar_iff_height hR hsmall hsign p.property).mpr hp
    exact ⟨x, Subtype.ext hx⟩

def traceNativeCapHomeomorph {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) :
    (ℝ × polarCap sign (1 / 4)) ≃ₜ traceNativePolarOpen hR hsmall sign :=
  (traceNativeCapMap_isEmbedding hR hsmall hsign).toHomeomorph.trans
    (Homeomorph.setCongr (traceNativeCapMap_range hR hsmall hsign))

theorem traceNativePolarOpen_contractible {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : ContractibleSpace (traceNativePolarOpen hR hsmall sign) := by
  let := polarProduct_contractible hsign (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact (traceNativeCapHomeomorph hR hsmall hsign).symm.contractibleSpace

theorem traceSignedHeight_abs_eq {sign h : ℝ} (hsign : sign ^ 2 = 1)
    (hh : 0 ≤ sign * h) : |h| = sign * h := by
  have ha : |sign| = 1 := by nlinarith [sq_abs sign, abs_nonneg sign]
  calc
    |h| = |sign * h| := by rw [abs_mul, ha, one_mul]
    _ = sign * h := abs_of_nonneg hh

def traceNativeBandMap {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) :
    C(ℝ × polarBand sign (1 / 4) traceHeightRadius, traceNativeCompletion hR hsmall) where
  toFun p := traceNativeCapMap hR hsmall hsign (p.1, ⟨p.2.val, p.2.property.1⟩)
  continuous_toFun := (traceNativeCapMap hR hsmall hsign).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem traceNativeBandMap_isEmbedding {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : IsEmbedding (traceNativeBandMap hR hsmall hsign) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact (horizontalPlanarCaps_isClosedEmbedding hR 1 horizontalTraceRotation_ne_zero).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem traceNativeBandMap_range {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : range (traceNativeBandMap hR hsmall hsign) =
      (traceNativePolarOpen hR hsmall sign : Set (traceNativeCompletion hR hsmall)) ∩
        traceNativeCentralOpen hR hsmall := by
  ext p
  constructor
  · rintro ⟨⟨q, b⟩, rfl⟩
    refine ⟨b.property.1, ?_⟩
    change |(b.val : Vec3) 2| < traceHeightRadius
    rw [traceSignedHeight_abs_eq hsign (by linarith [b.property.1])]
    exact b.property.2
  · rintro ⟨hp, hc⟩
    rw [← traceNativeCapMap_range hR hsmall hsign] at hp
    obtain ⟨⟨q, b⟩, rfl⟩ := hp
    have hb : b.val ∈ polarBand sign (1 / 4) traceHeightRadius := by
      refine ⟨b.property, ?_⟩
      change |(b.val : Vec3) 2| < traceHeightRadius at hc
      rw [traceSignedHeight_abs_eq hsign (by
        have hbpos : (1 / 4 : ℝ) < sign * (b.val : Vec3) 2 := b.property
        linarith)] at hc
      exact hc
    exact ⟨(q, ⟨b.val, hb⟩), rfl⟩

def traceNativeBandHomeomorph {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : (ℝ × polarBand sign (1 / 4) traceHeightRadius) ≃ₜ
      ↥((traceNativePolarOpen hR hsmall sign : Set (traceNativeCompletion hR hsmall)) ∩
        traceNativeCentralOpen hR hsmall) :=
  (traceNativeBandMap_isEmbedding hR hsmall hsign).toHomeomorph.trans
    (Homeomorph.setCongr (traceNativeBandMap_range hR hsmall hsign))

theorem traceNativePolar_inter_central_pathConnected {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    PathConnectedSpace ↥((traceNativePolarOpen hR hsmall sign : Set (traceNativeCompletion hR hsmall)) ∩
      traceNativeCentralOpen hR hsmall) := by
  let := polarBandProduct_pathConnected hsign (by norm_num : (0 : ℝ) < 1 / 4)
    traceHeightRadius_gt_quarter (by linarith [traceHeightRadius_lt_half])
  exact (traceNativeBandHomeomorph hR hsmall hsign).pathConnectedSpace

theorem traceNativePolarOpen_disjoint {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Disjoint (traceNativePolarOpen hR hsmall 1 : Set (traceNativeCompletion hR hsmall))
      (traceNativePolarOpen hR hsmall (-1)) := by
  rw [Set.disjoint_left]
  intro p hp hn
  change 1 / 4 < 1 * traceNativeHeight p.val at hp
  change 1 / 4 < -1 * traceNativeHeight p.val at hn
  linarith

theorem traceNative_heightCover {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (traceNativeCentralOpen hR hsmall : Set (traceNativeCompletion hR hsmall)) ∪
      traceNativePolarOpen hR hsmall 1 ∪ traceNativePolarOpen hR hsmall (-1) = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hh : |traceNativeHeight p.val| < traceHeightRadius
  · exact Or.inl (Or.inl hh)
  · have hh' : 1 / 4 < |traceNativeHeight p.val| :=
      traceHeightRadius_gt_quarter.trans_le (le_of_not_gt hh)
    rcases lt_abs.mp hh' with hp | hn
    · exact Or.inl (Or.inr (by simpa [traceNativePolarOpen] using hp))
    · exact Or.inr (by simpa [traceNativePolarOpen] using hn)

end JainFirst.Pairwise.GraphTrace
