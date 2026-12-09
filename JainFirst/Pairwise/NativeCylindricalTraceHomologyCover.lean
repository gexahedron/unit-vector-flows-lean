module

public import JainFirst.Pairwise.NativeCylindricalTrace
public import JainFirst.Pairwise.PlaneHandleIncomingLiftHomology
public import JainFirst.Pairwise.SpherePolarCapTopology
public import Mathlib.Analysis.Convex.Contractible
import all JainFirst.Pairwise.PlaneHandle

/-! # The actual three-set homology cover of the complete cylindrical trace

The middle member is the literal lift of `U ∪ Eτ`, not the whole nonpolar
carrier. The other members use the enlarged spherical caps at latitude
`1/4`. Their actual overlaps with the middle member are path connected.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation
local notation "νi" => horizontalTraceRotation.im
local notation "A" => (ℂ × (UnitSphere × UnitSphere))

theorem traceHomology_rotation_im_sq : 2 * νi ^ 2 = 1 := by
  have h := horizontalTraceRotation_normSq
  rw [Complex.normSq_apply, horizontalTraceRotation_re] at h
  nlinarith

theorem traceHomology_rotation_im_bounds : (3 : ℝ) / 5 < νi ∧ νi < 1 := by
  refine ⟨?_, horizontalTraceRotation_im_lt_one⟩
  by_contra hn
  have hs := mul_self_le_mul_self horizontalTraceRotation_im_pos.le (le_of_not_gt hn)
  nlinarith [traceHomology_rotation_im_sq]

theorem traceHomology_height_sq_iff (h : ℝ) :
    h ^ 2 < 1 / 8 ↔ |h| < νi / 2 := by
  have hν := horizontalTraceRotation_im_pos
  have hs := traceHomology_rotation_im_sq
  constructor
  · intro hh
    by_contra hn
    have he := mul_self_le_mul_self (by positivity : 0 ≤ νi / 2) (le_of_not_gt hn)
    nlinarith [sq_abs h]
  · intro hh
    have he := mul_self_lt_mul_self (abs_nonneg h) hh
    nlinarith [sq_abs h]

/-- On a signed meridian exterior, central-patch membership is exactly one
open latitude interval. The proof uses the actual injective annular chart. -/
theorem traceMeridianExteriorMap_mem_local_iff_height_sq {R sign : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1)
    (q : ℝ) (h : traceSignedHeight sign) :
    traceMeridianExteriorMap hR hsign (q, h) ∈ traceCoverLocal hR hsmall ↔
      (h : ℝ) ^ 2 < 1 / 8 := by
  let w : ℂ := ⟨0, 2 * (h : ℝ)⟩
  let a : annulusChartDomain := ⟨(horizontalPlanarArc R 1 ν q, w), by
    change |2 * (h : ℝ)| < 2 ∧ |(0 : ℝ)| < Real.pi / 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨by linarith [(abs_lt.mpr h.property.1)],
      by simpa only [abs_zero] using (half_pos Real.pi_pos)⟩⟩
  have ha : annulusChart a = (traceMeridianExteriorMap hR hsign (q, h)).val := by
    change (horizontalPlanarArc R 1 ν q, (annulusHeight a, Circle.exp (Real.pi + 2 * w.re))) =
      (horizontalPlanarArc R 1 ν q, (traceSignedHeightInclusion sign h, -1))
    apply Prod.ext
    · rfl
    apply Prod.ext
    · apply Subtype.ext
      change (2 * (h : ℝ)) / 2 = (h : ℝ)
      ring
    · change Circle.exp (Real.pi + 2 * 0) = -1
      simpa using planeHandle_circleExp_pi
  have hw : Complex.normSq w = 4 * (h : ℝ) ^ 2 := by
    rw [Complex.normSq_apply]
    change 0 * 0 + (2 * (h : ℝ)) * (2 * (h : ℝ)) = 4 * (h : ℝ) ^ 2
    ring
  have hn : 1 / 2 < ‖w‖ := by
    have hh := traceSignedHeight_abs_gt hsign h.property.2
    have hi := Complex.abs_im_le_norm w
    change |2 * (h : ℝ)| ≤ ‖w‖ at hi
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
    linarith
  constructor
  · rintro ⟨u, hu⟩
    let b := localAnnularTraceCoordinates hR (traceCoverLocalAnnularSource hR hsmall u)
    have he : annulusChart b = annulusChart a := (congrArg Subtype.val hu).trans ha.symm
    have hb := congrArg (fun z : annulusChartDomain => z.val.2)
      (annulusChart_isOpenEmbedding.injective he)
    have hnorm : 1 / 2 < ‖(completedLocalTrace R ν
        (traceLocalSourceInclusion (1 / 2) u)).2‖ := by
      change 1 / 2 < ‖b.val.2‖
      rwa [hb]
    have hs := completedLocalTrace_tail_normSq hR
      (traceLocalSourceInclusion (1 / 2) u)
      (completedLocalTrace_tail_of_norm_gt hR hsmall _ hnorm)
    change Complex.normSq b.val.2 = _ at hs
    rw [hb, hw] at hs
    have ht := u.property.2
    change |(stretchedHandleBase R (traceLocalSourceInclusion (1 / 2) u)).2| < 1 / 2 at ht
    nlinarith [sq_abs (stretchedHandleBase R
      (traceLocalSourceInclusion (1 / 2) u)).2,
      abs_nonneg (stretchedHandleBase R (traceLocalSourceInclusion (1 / 2) u)).2]
  · intro hh
    have hm : annulusChart a ∈ planeHandle hR := ha.symm ▸
      (traceMeridianExteriorMap hR hsign (q, h)).property
    obtain ⟨p, hp⟩ := (mem_planeHandle_in_chart_iff hR (by linarith) a).mp hm
    have hnorm : 1 / 2 < ‖(completedLocalTrace R ν p).2‖ := by
      rw [hp]
      exact hn
    have hs := completedLocalTrace_tail_normSq hR p
      (completedLocalTrace_tail_of_norm_gt hR hsmall p hnorm)
    rw [hp, hw] at hs
    have ht : |(stretchedHandleBase R p).2| < 1 / 2 := by
      nlinarith [sq_abs (stretchedHandleBase R p).2,
        abs_nonneg (stretchedHandleBase R p).2]
    refine ⟨⟨p.val, p.property, ht⟩, ?_⟩
    apply Subtype.ext
    exact (congrArg annulusChart (Subtype.ext hp)).trans ha

/-- The retained signed latitude interval on a central/exterior overlap. -/
def traceMeridianOverlapHeight (sign : ℝ) : Opens ℝ :=
  ⟨Ioo (-(νi / 2)) (νi / 2) ∩ {h | 1 / 4 < sign * h},
    isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop))⟩

theorem traceMeridianOverlapHeight_contractible {sign : ℝ} (hsign : sign ^ 2 = 1) :
    ContractibleSpace (traceMeridianOverlapHeight sign) := by
  have hc : Convex ℝ (Ioo (-(νi / 2)) (νi / 2) ∩ {h : ℝ | 1 / 4 < sign * h}) := by
    refine (convex_Ioo (-(νi / 2)) (νi / 2)).inter ?_
    intro x hx y hy a b ha hb hab
    change 1 / 4 < sign * (a * x + b * y)
    change 1 / 4 < sign * x at hx
    change 1 / 4 < sign * y at hy
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hx
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith [mul_nonneg ha (le_of_lt (sub_pos.mpr hx)),
        mul_pos hbpos (sub_pos.mpr hy)]
  apply hc.contractibleSpace
  refine ⟨sign * (3 / 10), ?_⟩
  rcases sq_eq_one_iff.mp hsign with rfl | rfl
  all_goals
    constructor
    · constructor <;> norm_num <;> linarith [traceHomology_rotation_im_bounds.1]
    · norm_num

def traceMeridianOverlapHeightInclusion (sign : ℝ) :
    C(traceMeridianOverlapHeight sign, traceSignedHeight sign) where
  toFun h := ⟨h.val, ⟨by linarith [h.property.1.1, traceHomology_rotation_im_bounds.2],
    by linarith [h.property.1.2, traceHomology_rotation_im_bounds.2]⟩, h.property.2⟩
  continuous_toFun := by fun_prop

theorem traceMeridianOverlapHeightInclusion_isEmbedding (sign : ℝ) :
    IsEmbedding (traceMeridianOverlapHeightInclusion sign) := by
  apply IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
  exact IsEmbedding.subtypeVal

def traceMeridianOverlapMap {R sign : ℝ} (hR : 0 < R) (hsign : sign ^ 2 = 1) :
    C(ℝ × traceMeridianOverlapHeight sign, planeHandle hR) :=
  (traceMeridianExteriorMap hR hsign).comp
    ⟨fun p => (p.1, traceMeridianOverlapHeightInclusion sign p.2), by fun_prop⟩

theorem traceMeridianOverlapMap_isEmbedding {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    IsEmbedding (traceMeridianOverlapMap hR hsign) :=
  (traceMeridianExteriorMap_isOpenEmbedding hR hsmall hsign).isEmbedding.comp
    (IsEmbedding.id.prodMap (traceMeridianOverlapHeightInclusion_isEmbedding sign))

theorem traceMeridianOverlapMap_range {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    range (traceMeridianOverlapMap hR hsign) =
      traceCoverLocal hR hsmall ∩ traceCoverSignedMeridian hR sign := by
  ext p
  constructor
  · rintro ⟨⟨q, h⟩, rfl⟩
    refine ⟨?_, h.property.2⟩
    apply (traceMeridianExteriorMap_mem_local_iff_height_sq hR hsmall hsign q _).mpr
    exact (traceHomology_height_sq_iff h.val).mpr (abs_lt.mpr h.property.1)
  · intro hp
    obtain ⟨⟨q, h⟩, he⟩ := (traceMeridianExteriorMap_range hR hsmall hsign).symm ▸ hp.2
    have hl : traceMeridianExteriorMap hR hsign (q, h) ∈ traceCoverLocal hR hsmall :=
      he.symm ▸ hp.1
    have hh := (traceHomology_height_sq_iff h.val).mp
      ((traceMeridianExteriorMap_mem_local_iff_height_sq hR hsmall hsign q h).mp hl)
    refine ⟨(q, ⟨h.val, abs_lt.mp hh, h.property.2⟩), ?_⟩
    exact he

def traceMeridianOverlapHomeomorph {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    (ℝ × traceMeridianOverlapHeight sign) ≃ₜ
      ↥(traceCoverLocal hR hsmall ∩ traceCoverSignedMeridian hR sign) :=
  (traceMeridianOverlapMap_isEmbedding hR hsmall hsign).toHomeomorph.trans
    (Homeomorph.setCongr (traceMeridianOverlapMap_range hR hsmall hsign))

theorem traceMeridianOverlap_contractible {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    ContractibleSpace ↥(traceCoverLocal hR hsmall ∩ traceCoverSignedMeridian hR sign) := by
  let := traceMeridianOverlapHeight_contractible hsign
  exact (traceMeridianOverlapHomeomorph hR hsmall hsign).symm.contractibleSpace

/-- The actual map from the smaller equatorial product into the complete carrier. -/
def traceHomologyCorePiece {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceEquatorialRegion hR hsmall × Circle, cylindricalTrace hR) where
  toFun p := nonpolarCylindricalTracePiece hR (p.1.val, p.2)
  continuous_toFun :=
    (nonpolarCylindricalTracePiece_isOpenEmbedding hR (by linarith)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem traceHomologyCorePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsOpenEmbedding (traceHomologyCorePiece hR hsmall) :=
  (nonpolarCylindricalTracePiece_isOpenEmbedding hR (by linarith)).comp
    ((traceEquatorialRegion_isOpen hR hsmall).isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id)

def traceHomologyCore {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (cylindricalTrace hR) := range (traceHomologyCorePiece hR hsmall)

theorem traceHomologyCore_isOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsOpen (traceHomologyCore hR hsmall) :=
  (traceHomologyCorePiece_isOpenEmbedding hR hsmall).isOpen_range

def traceHomologyCoreHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (traceEquatorialRegion hR hsmall × Circle) ≃ₜ traceHomologyCore hR hsmall :=
  (traceHomologyCorePiece_isOpenEmbedding hR hsmall).isEmbedding.toHomeomorph

@[simp] theorem traceHomologyCorePiece_val {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : traceEquatorialRegion hR hsmall × Circle) :
    (traceHomologyCorePiece hR hsmall p).val = traceEquatorialLiftMap hR hsmall p := rfl

/-- The same `V₀` already used by the incoming-map theorem, now inside the full trace. -/
def traceNativeEquatorialCoreHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceNativeEquatorialRegion hR hsmall ≃ₜ traceHomologyCore hR hsmall :=
  (traceEquatorialLiftHomeomorph hR hsmall).symm.trans
    (traceHomologyCoreHomeomorph hR hsmall)

theorem polarArc_mem_cylindricalTrace_of_quarter {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q : ℝ) (b : UnitSphere)
    (hb : 1 / 4 < |(b : Vec3) 2|) : polarArc (horizontalPlanarArc R 1 ν) (q, b) ∈
      cylindricalTrace hR := by
  by_cases hn : |(b : Vec3) 2| < 1
  · exact Or.inl (polarArc_mem_nonpolarCylindricalTrace hR (by linarith) q b hn hb)
  · exact Or.inr ⟨mem_range_self (q, b), by
      change 1 / 2 < |(b : Vec3) 2|
      linarith [le_of_not_gt hn]⟩

theorem mem_cylindricalTrace_quarter_iff {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : A) (hp : 1 / 4 < |cylindricalTraceHeight p|) :
    p ∈ cylindricalTrace hR ↔ p ∈ range (polarArc (horizontalPlanarArc R 1 ν)) := by
  constructor
  · rintro (⟨⟨a, v⟩, rfl⟩ | ⟨hc, _⟩)
    · have hh : 1 / 4 < |(a.val.2.1 : ℝ)| := by
        simpa only [nonpolarCylindricalTraceMap_height, abs_neg] using hp
      obtain ⟨⟨q, h⟩, he⟩ :=
        (mem_planeHandle_iff_meridian_of_height_large hR (by linarith) a.val hh).mp a.property
      refine ⟨(q, point (negHeight h) v), ?_⟩
      change polarArc (horizontalPlanarArc R 1 ν) (q, point (negHeight h) v) =
        (a.val.1, nativeCircleBundle (a.val.2, v))
      rw [← he]
      exact polarArc_nonpolar_overlap (horizontalPlanarArc R 1 ν) q h v
    · exact hc
  · rintro ⟨⟨q, b⟩, rfl⟩
    exact polarArc_mem_cylindricalTrace_of_quarter hR hsmall q b hp

def traceHomologyPolar {R : ℝ} (hR : 0 < R) (sign : ℝ) : Set (cylindricalTrace hR) :=
  {p | 1 / 4 < sign * cylindricalTraceHeight p.val}

theorem traceHomologyPolar_isOpen {R : ℝ} (hR : 0 < R) (sign : ℝ) :
    IsOpen (traceHomologyPolar hR sign) :=
  isOpen_lt continuous_const (by unfold cylindricalTraceHeight; fun_prop)

def traceHomologyPolarPiece {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hsign : sign ^ 2 = 1) : C(ℝ × SpherePolarCapTopology.polarCap sign (1 / 4),
      cylindricalTrace hR) where
  toFun p := ⟨polarArc (horizontalPlanarArc R 1 ν) (p.1, p.2.val),
    polarArc_mem_cylindricalTrace_of_quarter hR hsmall p.1 p.2.val
      (traceSignedHeight_abs_gt hsign p.2.property)⟩
  continuous_toFun :=
    (((polarArc_horizontal_isClosedEmbedding hR).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

theorem traceHomologyPolarPiece_isEmbedding {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    IsEmbedding (traceHomologyPolarPiece hR hsmall hsign) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact (polarArc_horizontal_isClosedEmbedding hR).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem traceHomologyPolarPiece_range {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    range (traceHomologyPolarPiece hR hsmall hsign) = traceHomologyPolar hR sign := by
  ext p
  constructor
  · rintro ⟨⟨q, b⟩, rfl⟩
    exact b.property
  · intro hp
    have hh : 1 / 4 < |cylindricalTraceHeight p.val| := traceSignedHeight_abs_gt hsign hp
    obtain ⟨⟨q, b⟩, he⟩ := (mem_cylindricalTrace_quarter_iff hR hsmall p.val hh).mp p.property
    refine ⟨(q, ⟨b, ?_⟩), Subtype.ext he⟩
    change 1 / 4 < sign * (b : Vec3) 2
    change 1 / 4 < sign * cylindricalTraceHeight p.val at hp
    rwa [← he] at hp

def traceHomologyPolarHomeomorph {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    (ℝ × SpherePolarCapTopology.polarCap sign (1 / 4)) ≃ₜ traceHomologyPolar hR sign :=
  (traceHomologyPolarPiece_isEmbedding hR hsmall hsign).toHomeomorph.trans
    (Homeomorph.setCongr (traceHomologyPolarPiece_range hR hsmall hsign))

theorem traceHomologyPolar_contractible {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    ContractibleSpace (traceHomologyPolar hR sign) := by
  let := SpherePolarCapTopology.polarProduct_contractible hsign
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact (traceHomologyPolarHomeomorph hR hsmall hsign).symm.contractibleSpace

theorem traceEquatorialRegion_mem_local_of_signedHeight {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p : planeHandle hR} (hp : p ∈ traceEquatorialRegion hR hsmall)
    (hh : 1 / 4 < sign * (p.val.2.1 : ℝ)) : p ∈ traceCoverLocal hR hsmall := by
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨⟨q, c⟩, he⟩ := (traceEquatorExteriorMap_range hR hsmall).symm ▸ hp
    have hz : (p.val.2.1 : ℝ) = 0 := by rw [← he]; rfl
    rw [hz, mul_zero] at hh
    norm_num at hh

/-- The actual reduced signed overlap times the orbit circle parametrizes the
entire intersection of the equatorial region with the opposite polar cap. -/
def traceHomologyOverlapMap {R sign : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C((↥(traceCoverLocal hR hsmall ∩ traceCoverSignedMeridian hR (-sign))) × Circle,
      ↥(traceHomologyPolar hR sign ∩ traceHomologyCore hR hsmall)) where
  toFun p := ⟨nonpolarCylindricalTracePiece hR (p.1.val, p.2), by
    refine ⟨?_, ⟨(⟨p.1.val, Or.inl p.1.property.1⟩, p.2), rfl⟩⟩
    change 1 / 4 < sign * (-(p.1.val.val.2.1 : ℝ))
    have hh : 1 / 4 < (-sign) * (p.1.val.val.2.1 : ℝ) := p.1.property.2
    simpa only [neg_mul, mul_neg] using hh⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (nonpolarCylindricalTracePiece_isOpenEmbedding hR (by linarith)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem traceHomologyOverlapMap_surjective {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : Function.Surjective (traceHomologyOverlapMap (sign := sign) hR hsmall) := by
  intro p
  obtain ⟨⟨a, v⟩, he⟩ := p.property.2
  have hh : 1 / 4 < (-sign) * (a.val.val.2.1 : ℝ) := by
    have hp := p.property.1
    rw [← he] at hp
    change 1 / 4 < sign * (-(a.val.val.2.1 : ℝ)) at hp
    simpa only [neg_mul, mul_neg] using hp
  have hl := traceEquatorialRegion_mem_local_of_signedHeight hR hsmall a.property hh
  refine ⟨(⟨a.val, hl, hh⟩, v), ?_⟩
  apply Subtype.ext
  exact he

theorem traceHomologyOverlap_pathConnected {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    PathConnectedSpace ↥(traceHomologyPolar hR sign ∩ traceHomologyCore hR hsmall) := by
  have hn : (-sign) ^ 2 = 1 := by nlinarith
  let := traceMeridianOverlap_contractible hR hsmall hn
  exact (traceHomologyOverlapMap_surjective hR hsmall).pathConnectedSpace
    (traceHomologyOverlapMap hR hsmall).continuous

theorem traceHomologyPolars_disjoint {R : ℝ} (hR : 0 < R) :
    Disjoint (traceHomologyPolar hR 1) (traceHomologyPolar hR (-1)) := by
  rw [Set.disjoint_left]
  intro p hp hn
  change 1 / 4 < 1 * cylindricalTraceHeight p.val at hp
  change 1 / 4 < -1 * cylindricalTraceHeight p.val at hn
  linarith

/-- The smaller equatorial lift and the two enlarged actual caps cover the
complete carrier, including both poles. -/
theorem traceHomologyCover_union {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (traceHomologyCore hR hsmall ∪ traceHomologyPolar hR 1) ∪
      traceHomologyPolar hR (-1) = univ := by
  apply eq_univ_of_forall
  intro p
  rcases p.property with ⟨⟨a, v⟩, he⟩ | ⟨⟨⟨q, b⟩, he⟩, hb⟩
  · have ha : a ∈ traceCoverLocal hR hsmall ∪ traceCoverEquator hR ∪
        (traceCoverSignedMeridian hR 1 ∪ traceCoverSignedMeridian hR (-1)) := by
      rw [traceCover_four_union hR hsmall]
      trivial
    rcases ha with (ha | ha) | (ha | ha)
    · exact Or.inl (Or.inl ⟨(⟨a, Or.inl ha⟩, v), Subtype.ext he⟩)
    · exact Or.inl (Or.inl ⟨(⟨a, Or.inr ha⟩, v), Subtype.ext he⟩)
    · apply Or.inr
      change 1 / 4 < -1 * cylindricalTraceHeight p.val
      rw [← he, nonpolarCylindricalTraceMap_height]
      change 1 / 4 < 1 * (a.val.2.1 : ℝ) at ha
      simpa only [one_mul, neg_mul, neg_neg] using ha
    · apply Or.inl ∘ Or.inr
      change 1 / 4 < 1 * cylindricalTraceHeight p.val
      rw [← he, nonpolarCylindricalTraceMap_height]
      change 1 / 4 < -1 * (a.val.2.1 : ℝ) at ha
      simpa only [one_mul, neg_mul] using ha
  · change 1 / 2 < |cylindricalTraceHeight p.val| at hb
    have hh : 1 / 4 < |cylindricalTraceHeight p.val| := by linarith
    rcases lt_abs.mp hh with hp | hn
    · exact Or.inl (Or.inr (by simpa [traceHomologyPolar] using hp))
    · exact Or.inr (by simpa [traceHomologyPolar] using hn)

end JainFirst.Pairwise.GraphTrace
