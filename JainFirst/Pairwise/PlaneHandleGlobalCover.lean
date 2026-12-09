module

public import JainFirst.Pairwise.PlaneHandleLocalTopology
public import JainFirst.Pairwise.PlaneHandleFourArms
public import Mathlib.Analysis.Real.Pi.Bounds
import all JainFirst.Pairwise.PlaneHandle

/-!
# An open cover of the actual reduced surgery surface

The local source is enlarged to `|τ im c| < 1/2`. It still lies in the
injective annulus chart, and it meets the exterior products already used in
the definition of the surgery surface. No new exterior embedding or
comparison with a compact surface is required.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "A" => (ℂ × (heightDomain × Circle))
local notation "ν" => horizontalTraceRotation

/-- The larger contractible patch remains inside the original injective chart. -/
theorem traceCoverLocalSource_in_annulusChart {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (p : traceLocalSource (1 / 2)) :
    completedLocalTrace R ν (traceLocalSourceInclusion (1 / 2) p)
      ∈ annulusChartDomain := by
  let z := completedLocalTrace R ν (traceLocalSourceInclusion (1 / 2) p)
  have hb := norm_completedLocalTrace_snd_le hR (traceLocalSourceInclusion (1 / 2) p)
  have ht := p.property.2
  change |p.val.1 * (p.val.2 : ℂ).im| < 1 / 2 at ht
  change ‖z.2‖ ≤ 2 * |p.val.1 * (p.val.2 : ℂ).im| + R at hb
  have hz : ‖z.2‖ < 9 / 8 := by linarith
  rw [mem_annulusChartDomain]
  constructor
  · exact (Complex.abs_im_le_norm z.2).trans_lt (by linarith)
  · exact (Complex.abs_re_le_norm z.2).trans_lt (by linarith [Real.pi_gt_three])

def traceCoverLocalAnnularSource {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (p : traceLocalSource (1 / 2)) : localAnnularTraceSource hR :=
  ⟨traceLocalSourceInclusion (1 / 2) p, traceCoverLocalSource_in_annulusChart hR hsmall p⟩

theorem traceCoverLocalAnnularSource_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsOpenEmbedding (traceCoverLocalAnnularSource hR hsmall) := by
  have he : IsEmbedding (traceCoverLocalAnnularSource hR hsmall) := by
    apply IsEmbedding.of_comp (by unfold traceCoverLocalAnnularSource; fun_prop)
      continuous_subtype_val
    exact traceLocalSourceInclusion_isEmbedding (1 / 2)
  refine ⟨he, ?_⟩
  have hr : range (traceCoverLocalAnnularSource hR hsmall) =
      {p : localAnnularTraceSource hR | |p.val.val.1 * (p.val.val.2 : ℂ).im| < 1 / 2} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property.2
    · intro hp
      exact ⟨⟨p.val.val, p.val.property, hp⟩, rfl⟩
  rw [hr]
  exact isOpen_lt (by fun_prop) continuous_const

/-- The actual map from the enlarged source into the reduced surgery surface. -/
def traceCoverLocalMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceLocalSource (1 / 2), planeHandle hR) where
  toFun p := ⟨localAnnularTrace hR (traceCoverLocalAnnularSource hR hsmall p),
    Or.inl (mem_range_self _)⟩
  continuous_toFun := by
    change Continuous (localTracePiece hR ∘ traceCoverLocalAnnularSource hR hsmall)
    exact (localTracePiece_isOpenEmbedding hR (by linarith)).continuous.comp
      (traceCoverLocalAnnularSource_isOpenEmbedding hR hsmall).continuous

theorem traceCoverLocalMap_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsOpenEmbedding (traceCoverLocalMap hR hsmall) := by
  change IsOpenEmbedding (localTracePiece hR ∘ traceCoverLocalAnnularSource hR hsmall)
  exact (localTracePiece_isOpenEmbedding hR (by linarith)).comp
    (traceCoverLocalAnnularSource_isOpenEmbedding hR hsmall)

def traceCoverLocal {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : Set (planeHandle hR) :=
  range (traceCoverLocalMap hR hsmall)

theorem traceCoverLocal_isOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsOpen (traceCoverLocal hR hsmall) :=
  (traceCoverLocalMap_isOpenEmbedding hR hsmall).isOpen_range

theorem traceCoverLocal_contractible {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ContractibleSpace (traceCoverLocal hR hsmall) := by
  let := traceLocalSource_contractible (by norm_num : (0 : ℝ) < 1 / 2)
  exact (traceCoverLocalMap_isOpenEmbedding hR hsmall).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- The original longitude exterior in the actual surface. -/
def traceCoverEquator {R : ℝ} (hR : 0 < R) : Set (planeHandle hR) :=
  {p | p.val.2 ∉ planeHandleCore ∧ p.val.2.2 ≠ -1}

/-- The two original meridian exteriors, still grouped together. -/
def traceCoverMeridian {R : ℝ} (hR : 0 < R) : Set (planeHandle hR) :=
  {p | p.val.2 ∉ planeHandleCore ∧ (p.val.2.1 : ℝ) ≠ 0}

theorem traceCoverEquator_isOpen {R : ℝ} (hR : 0 < R) :
    IsOpen (traceCoverEquator hR) :=
  equatorExteriorRegion.isOpen.preimage continuous_subtype_val

theorem traceCoverMeridian_isOpen {R : ℝ} (hR : 0 < R) :
    IsOpen (traceCoverMeridian hR) :=
  meridianExteriorRegion.isOpen.preimage continuous_subtype_val

/-- The actual straight arms have squared transverse norm `2t²`. -/
theorem completedLocalTrace_tail_normSq {R : ℝ} (hR : 0 < R)
    (p : completedTraceDomain) (ht : R < |(stretchedHandleBase R p).2|) :
    Complex.normSq (completedLocalTrace R ν p).2 =
      2 * (stretchedHandleBase R p).2 ^ 2 := by
  rw [completedLocalTrace_fourArm_formula hR ν p ht, Complex.normSq_mul,
    horizontalTraceRotation_normSq, one_mul]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    Complex.sub_im, Complex.mul_im, zero_add, one_mul, zero_sub]
  calc
    _ = roundedHandleSign p ^ 2 * |(stretchedHandleBase R p).2| ^ 2 +
        (stretchedHandleBase R p).2 ^ 2 := by ring
    _ = _ := by rw [roundedHandleSign_sq p, sq_abs]; ring

/-- A source point outside the enlarged patch lies strictly outside the
closed disk used in the definition of the exterior products. -/
theorem traceCover_outsideLocal_norm {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (p : completedTraceDomain) (ht : 1 / 2 ≤ |(stretchedHandleBase R p).2|) :
    1 / 2 < ‖(completedLocalTrace R ν p).2‖ := by
  have hn := completedLocalTrace_tail_normSq hR p (by linarith)
  rw [Complex.normSq_eq_norm_sq] at hn
  have hs := sq_abs (stretchedHandleBase R p).2
  nlinarith [norm_nonneg (completedLocalTrace R ν p).2]

/-- The local patch and the two exterior product regions cover the actual
global surgery surface. No abstract realization is assumed. -/
theorem traceCover_union {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceCoverLocal hR hsmall ∪ traceCoverEquator hR ∪ traceCoverMeridian hR = univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hk : p.val.2 ∈ planeHandleCore
  · obtain ⟨a, ha⟩ := mem_annulusChart_of_mem_core hk
    have hp : annulusChart a ∈ planeHandle hR := ha ▸ p.property
    obtain ⟨q, hq⟩ := (mem_planeHandle_in_chart_iff hR (by linarith) a).mp hp
    have hqsmall : |(stretchedHandleBase R q).2| < 1 / 2 := by
      by_contra hn
      have hlarge := traceCover_outsideLocal_norm hR hsmall q (le_of_not_gt hn)
      have hcore := (annulusChart_mem_core_iff a).mp (by rwa [ha])
      rw [hq] at hlarge
      linarith
    refine Or.inl (Or.inl ⟨⟨q.val, q.property, hqsmall⟩, ?_⟩)
    apply Subtype.ext
    exact (congrArg annulusChart (Subtype.ext hq)).trans ha
  · rcases (mem_planeHandle_outside_core_iff hR (by linarith) hk).mp p.property with he | hm
    · exact Or.inl (Or.inr ⟨hk, mem_range_equatorTraceProduct_longitude_ne he hk⟩)
    · exact Or.inr ⟨hk, mem_range_meridianTraceProduct_height_ne hm hk⟩

/-- The two different exterior products are disjoint in the actual surface. -/
theorem traceCover_exteriors_disjoint {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Disjoint (traceCoverEquator hR) (traceCoverMeridian hR) := by
  rw [Set.disjoint_left]
  intro p he hm
  rcases (mem_planeHandle_outside_core_iff hR (by linarith) he.1).mp p.property with
      ⟨q, hq⟩ | ⟨q, hq⟩
  · exact hm.2 (by rw [← hq]; rfl)
  · exact he.2 (by rw [← hq]; rfl)

end JainFirst.Pairwise.GraphTrace
