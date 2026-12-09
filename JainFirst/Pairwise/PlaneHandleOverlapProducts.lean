module

public import JainFirst.Pairwise.PlaneHandleExteriorTopology
import all JainFirst.Pairwise.PlaneHandle

/-! # The actual overlap products

Outside the central disk, membership in the local patch depends only on
the annulus coordinate. Consequently its intersections with the exterior
products retain the full planar coordinate. This gives product
parametrizations without making choices of connected components.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation

theorem completedLocalTrace_tail_of_norm_gt {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : completedTraceDomain)
    (hp : 1 / 2 < ‖(completedLocalTrace R ν p).2‖) :
    R < |(stretchedHandleBase R p).2| := by
  have hn := norm_completedLocalTrace_snd_le hR p
  by_contra ht
  have ht' : |(stretchedHandleBase R p).2| ≤ R := le_of_not_gt ht
  linarith

/-- On the exterior, the local patch is unchanged when only the planar
coordinate is changed within the actual surface. -/
theorem traceCoverLocal_mem_of_same_annulus {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p p' : planeHandle hR}
    (hk : p.val.2 ∉ planeHandleCore) (hb : p.val.2 = p'.val.2)
    (hp : p ∈ traceCoverLocal hR hsmall) : p' ∈ traceCoverLocal hR hsmall := by
  obtain ⟨u, hu⟩ := hp
  let a := localAnnularTraceCoordinates hR (traceCoverLocalAnnularSource hR hsmall u)
  have ha : annulusChart a = p.val := congrArg Subtype.val hu
  have hn : 1 / 2 < ‖a.val.2‖ := by
    apply lt_of_not_ge
    intro h
    apply hk
    rw [← ha]
    exact (annulusChart_mem_core_iff a).mpr h
  let a' : annulusChartDomain := ⟨(p'.val.1, a.val.2), a.property⟩
  have ha' : annulusChart a' = p'.val :=
    Prod.ext rfl ((congrArg Prod.snd ha).trans hb)
  obtain ⟨v, hv⟩ := (mem_planeHandle_in_chart_iff hR (by linarith) a').mp
    (ha'.symm ▸ p'.property)
  have hnv : 1 / 2 < ‖(completedLocalTrace R ν v).2‖ := by rw [hv]; exact hn
  have htu := completedLocalTrace_tail_normSq hR
    (traceLocalSourceInclusion (1 / 2) u)
    (completedLocalTrace_tail_of_norm_gt hR hsmall _ hn)
  have htv := completedLocalTrace_tail_normSq hR v
    (completedLocalTrace_tail_of_norm_gt hR hsmall v hnv)
  have hsmallu : |(stretchedHandleBase R (traceLocalSourceInclusion (1 / 2) u)).2| <
      1 / 2 := u.property.2
  change Complex.normSq a.val.2 = _ at htu
  rw [hv] at htv
  have hsmallv : |(stretchedHandleBase R v).2| < 1 / 2 := by
    change Complex.normSq a.val.2 = _ at htv
    nlinarith [sq_abs (stretchedHandleBase R v).2,
      sq_abs (stretchedHandleBase R (traceLocalSourceInclusion (1 / 2) u)).2,
      abs_nonneg (stretchedHandleBase R v).2,
      abs_nonneg (stretchedHandleBase R (traceLocalSourceInclusion (1 / 2) u)).2]
  refine ⟨⟨v.val, v.property, hsmallv⟩, ?_⟩
  apply Subtype.ext
  exact (congrArg annulusChart (Subtype.ext hv)).trans ha'

theorem traceCoverLocal_mem_iff_same_annulus {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {p p' : planeHandle hR}
    (hk : p.val.2 ∉ planeHandleCore) (hb : p.val.2 = p'.val.2) :
    p ∈ traceCoverLocal hR hsmall ↔ p' ∈ traceCoverLocal hR hsmall :=
  ⟨traceCoverLocal_mem_of_same_annulus hR hsmall hk hb,
    traceCoverLocal_mem_of_same_annulus hR hsmall (hb ▸ hk) hb.symm⟩

/-- The actual equatorial overlap is independent of the planar parameter. -/
theorem traceEquatorExteriorMap_mem_local_iff {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q q' : ℝ) (c : traceExteriorCircle) :
    traceEquatorExteriorMap hR (q, c) ∈ traceCoverLocal hR hsmall ↔
      traceEquatorExteriorMap hR (q', c) ∈ traceCoverLocal hR hsmall :=
  traceCoverLocal_mem_iff_same_annulus hR hsmall c.property rfl

/-- The same statement holds for either actual meridian overlap. -/
theorem traceMeridianExteriorMap_mem_local_iff {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) (q q' : ℝ)
    (h : traceSignedHeight sign) :
    traceMeridianExteriorMap hR hsign (q, h) ∈ traceCoverLocal hR hsmall ↔
      traceMeridianExteriorMap hR hsign (q', h) ∈ traceCoverLocal hR hsmall := by
  apply traceCoverLocal_mem_iff_same_annulus hR hsmall
    (p := traceMeridianExteriorMap hR hsign (q, h))
    (p' := traceMeridianExteriorMap hR hsign (q', h)) ?_ rfl
  exact (surgeryMeridian_mem_core_iff _).not.mpr
    (not_le_of_gt (traceSignedHeight_abs_gt hsign h.property.2))

/-- A product with a restriction only on the second coordinate. -/
def traceProductSubtypeSnd {B : Type*} [TopologicalSpace B] (S : Set B) :
    (ℝ × S) ≃ₜ {p : ℝ × B | p.2 ∈ S} where
  toFun p := ⟨(p.1, p.2.val), p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The annular part of the equatorial overlap, using any fixed planar section. -/
def traceEquatorOverlapBase {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (q₀ : ℝ) : Opens traceExteriorCircle :=
  ⟨{c | traceEquatorExteriorMap hR (q₀, c) ∈ traceCoverLocal hR hsmall},
    (traceCoverLocal_isOpen hR hsmall).preimage
      ((traceEquatorExteriorMap hR).continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem traceEquatorOverlap_preimage {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) :
    {p : ℝ × traceExteriorCircle | p.2 ∈ traceEquatorOverlapBase hR hsmall q₀} =
      traceEquatorExteriorMap hR ⁻¹' (traceCoverLocal hR hsmall ∩ traceCoverEquator hR) := by
  ext p
  have he : traceEquatorExteriorMap hR p ∈ traceCoverEquator hR := by
    rw [← traceEquatorExteriorMap_range hR hsmall]
    exact mem_range_self p
  change (traceEquatorExteriorMap hR (q₀, p.2) ∈ traceCoverLocal hR hsmall) ↔ _
  rw [Set.mem_preimage, Set.mem_inter_iff, and_iff_left he]
  exact traceEquatorExteriorMap_mem_local_iff hR hsmall q₀ p.1 p.2

/-- An explicit product parametrization of the entire actual overlap. -/
def traceEquatorOverlapHomeomorph {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) :
    (ℝ × traceEquatorOverlapBase hR hsmall q₀) ≃ₜ
      ↥(traceCoverLocal hR hsmall ∩ traceCoverEquator hR) :=
  (traceProductSubtypeSnd (B := traceExteriorCircle)
    (traceEquatorOverlapBase hR hsmall q₀ : Set traceExteriorCircle)).trans
    ((Homeomorph.setCongr (traceEquatorOverlap_preimage hR hsmall q₀)).trans
      ((traceEquatorExteriorMap_isOpenEmbedding hR hsmall).isEmbedding.homeomorphOfSubsetRange
        (by rw [traceEquatorExteriorMap_range hR hsmall]; exact inter_subset_right)))

@[simp] theorem traceEquatorOverlapHomeomorph_apply {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) (p : ℝ × traceEquatorOverlapBase hR hsmall q₀) :
    (traceEquatorOverlapHomeomorph hR hsmall q₀ p).val =
      traceEquatorExteriorMap hR (p.1, p.2.val) := rfl

/-- A fixed section of a real product, with its literal inclusion as forward map. -/
def traceRealProductSectionEquiv (B : Type*) [TopologicalSpace B] (q₀ : ℝ) :
    B ≃ₕ (ℝ × B) where
  toFun := ⟨fun b => (q₀, b), by fun_prop⟩
  invFun := ContinuousMap.snd
  left_inv := by
    have he : (ContinuousMap.snd : C(ℝ × B, B)).comp
        ⟨fun b => (q₀, b), by fun_prop⟩ = ContinuousMap.id B := by ext; rfl
    rw [he]
  right_inv := ⟨{
    toFun := fun p => ((1 - (p.1 : ℝ)) * q₀ + (p.1 : ℝ) * p.2.1, p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro p; ext <;> simp
    map_one_left := by intro p; ext <;> simp }⟩

/-- The actual constant-planar-parameter section is a homotopy equivalence
onto the equatorial overlap, even when that overlap is disconnected. -/
def traceEquatorOverlapSectionEquiv {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) :
    traceEquatorOverlapBase hR hsmall q₀ ≃ₕ
      ↥(traceCoverLocal hR hsmall ∩ traceCoverEquator hR) :=
  (traceRealProductSectionEquiv _ q₀).trans
    (traceEquatorOverlapHomeomorph hR hsmall q₀).toHomotopyEquiv

@[simp] theorem traceEquatorOverlapSectionEquiv_apply {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) (c : traceEquatorOverlapBase hR hsmall q₀) :
    (traceEquatorOverlapSectionEquiv hR hsmall q₀ c).val =
      traceEquatorExteriorMap hR (q₀, c.val) := rfl

/-- The same literal section gives the comparison on the whole exterior. -/
def traceEquatorExteriorSectionEquiv {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) :
    traceExteriorCircle ≃ₕ traceCoverEquator hR :=
  (traceRealProductSectionEquiv _ q₀).trans
    (traceEquatorExteriorHomeomorph hR hsmall).toHomotopyEquiv

@[simp] theorem traceEquatorExteriorSectionEquiv_apply {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (q₀ : ℝ) (c : traceExteriorCircle) :
    (traceEquatorExteriorSectionEquiv hR hsmall q₀ c).val =
      traceEquatorExteriorMap hR (q₀, c) := rfl

end JainFirst.Pairwise.GraphTrace
