module

public import JainFirst.Pairwise.PlaneHandle
public import JainFirst.Pairwise.PlaneHandleLocalEnds

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

local notation "B" => (heightDomain × Circle)
local notation "A" => (ℂ × (heightDomain × Circle))
local notation "ν" => horizontalTraceRotation

/-- The two rounded branches, in the actual chart of the reduced annulus. -/
def localSmoothedSurgeryArc (R : ℝ) : Set B :=
  (fun p : annulusChartDomain => (annulusChart p).2) ''
    {p | ∃ σ t : ℝ, σ ^ 2 = 1 ∧ p.val.2 = horizontalHandleFibreArc R σ t}

/-- The outgoing smoothing rejoins the two local branches by the exterior
equator and continues to the two missing poles along the original meridian. -/
def smoothedSurgeryArc (R : ℝ) : Set B :=
  localSmoothedSurgeryArc R ∪ ((range surgeryEquator ∪ range surgeryMeridian) \ planeHandleCore)

theorem annulusChart_mem_localSmoothedSurgeryArc_iff (R : ℝ) (p : annulusChartDomain) :
    (annulusChart p).2 ∈ localSmoothedSurgeryArc R ↔
      ∃ σ t : ℝ, σ ^ 2 = 1 ∧ p.val.2 = horizontalHandleFibreArc R σ t := by
  constructor
  · rintro ⟨q, ⟨σ, t, hs, ht⟩, he⟩
    have h := annulusChart_isOpenEmbedding.injective
      (show annulusChart (⟨(p.val.1, q.val.2), q.property⟩ : annulusChartDomain) =
        annulusChart p from Prod.ext rfl he)
    exact ⟨σ, t, hs, (congrArg (fun z : annulusChartDomain => z.val.2) h).symm.trans ht⟩
  · exact fun h => ⟨p, h, rfl⟩

private theorem annulusChart_mem_equator_iff (p : annulusChartDomain) :
    (annulusChart p).2 ∈ range surgeryEquator ↔ p.val.2.im = 0 := by
  rw [mem_range_surgeryEquator_iff]
  change p.val.2.im / 2 = 0 ↔ p.val.2.im = 0
  constructor <;> intro h <;> linarith

private theorem annulusChart_mem_meridian_iff (p : annulusChartDomain) :
    (annulusChart p).2 ∈ range surgeryMeridian ↔ p.val.2.re = 0 :=
  (mem_range_surgeryMeridian_iff _).trans (meridian_annulusChart_iff p)

/-- At any sufficiently positive retained coordinate, both exact incoming
fibres are the original curves, through the chart and the attached exterior. -/
theorem planeHandle_mem_after {R q : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (p : A) (hqBase : (ν⁻¹ * p.1).re = q) (hq : 5 * R < q) :
    p ∈ planeHandle hR ↔
      (p.1 = horizontalPlanarArc R (-1) ν q ∧ p.2 ∈ range surgeryEquator) ∨
        (p.1 = horizontalPlanarArc R 1 ν q ∧ p.2 ∈ range surgeryMeridian) := by
  by_cases hk : p.2 ∈ planeHandleCore
  · obtain ⟨a, rfl⟩ := mem_annulusChart_of_mem_core hk
    rw [mem_planeHandle_in_chart_iff hR hsmall a,
      completedLocalTrace_mem_after hR a.val hqBase hq,
      annulusChart_mem_equator_iff, annulusChart_mem_meridian_iff]
    rfl
  rw [mem_planeHandle_outside_core_iff hR hsmall hk]
  constructor
  · rintro (⟨⟨s, c⟩, rfl⟩ | ⟨⟨s, h⟩, rfl⟩)
    · have he : s = q := (horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero s).symm.trans hqBase
      subst s
      exact Or.inl ⟨rfl, mem_range_self c⟩
    · have he : s = q := (horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero s).symm.trans hqBase
      subst s
      exact Or.inr ⟨rfl, mem_range_self h⟩
  · rintro (⟨h, c, hc⟩ | ⟨h, a, ha⟩)
    · exact Or.inl ⟨(q, c), Prod.ext h.symm hc⟩
    · exact Or.inr ⟨(q, a), Prod.ext h.symm ha⟩

/-- At any sufficiently negative retained coordinate, the exact outgoing
fibre is the rounded surgery arc with its full exterior continuation. -/
theorem planeHandle_mem_before {R q : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (p : A) (hqBase : (ν⁻¹ * p.1).re = q) (hq : q < -5 * R) :
    p ∈ planeHandle hR ↔ p.1 = horizontalPlanarArc R 1 ν q ∧ p.2 ∈ smoothedSurgeryArc R := by
  have hcommon := horizontalPlanarArc_common_outgoing hR (-1) 1 ν q (by linarith)
  constructor
  · rintro (⟨a, rfl⟩ | ⟨he, hk⟩)
    · let u := localAnnularTraceCoordinates hR a
      have hu := (completedLocalTrace_mem_before hR u.val hqBase hq).mp (mem_range_self a.val)
      exact ⟨hu.1, Or.inl ((annulusChart_mem_localSmoothedSurgeryArc_iff R u).mpr hu.2)⟩
    · rcases he with ⟨⟨s, c⟩, rfl⟩ | ⟨⟨s, h⟩, rfl⟩
      · have he : s = q := (horizontalPlanarArc_base R (-1) horizontalTraceRotation_ne_zero s).symm.trans hqBase
        subst s
        exact ⟨hcommon, Or.inr ⟨Or.inl (mem_range_self c), hk⟩⟩
      · have he : s = q := (horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero s).symm.trans hqBase
        subst s
        exact ⟨rfl, Or.inr ⟨Or.inr (mem_range_self h), hk⟩⟩
  · rintro ⟨hplanar, ⟨a, ha, he⟩ | ⟨he, hk⟩⟩
    · let u : annulusChartDomain := ⟨(p.1, a.val.2), a.property⟩
      have hp : annulusChart u = p := Prod.ext rfl he
      rw [← hp, mem_planeHandle_in_chart_iff hR hsmall u]
      exact (completedLocalTrace_mem_before hR u.val hqBase hq).mpr ⟨hplanar, ha⟩
    · apply (mem_planeHandle_outside_core_iff hR hsmall hk).mpr
      rcases he with ⟨c, hc⟩ | ⟨h, hh⟩
      · exact Or.inl ⟨(q, c), Prod.ext (hcommon.trans hplanar.symm) hc⟩
      · exact Or.inr ⟨(q, h), Prod.ext hplanar.symm hh⟩

/-- In the surgery chart, the complete outgoing section is exactly the two
rounded branches, including where the exterior continuation overlaps them. -/
theorem annulusChart_mem_smoothedSurgeryArc_iff {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (p : annulusChartDomain) :
    (annulusChart p).2 ∈ smoothedSurgeryArc R ↔
      ∃ σ t : ℝ, σ ^ 2 = 1 ∧ p.val.2 = horizontalHandleFibreArc R σ t := by
  let q := -6 * R
  let z := horizontalPlanarArc R 1 ν q
  let a : annulusChartDomain := ⟨(z, p.val.2), p.property⟩
  have hq : q < -5 * R := by dsimp [q]; linarith
  have hbase : (ν⁻¹ * z).re = q :=
    horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero q
  have hg : annulusChart a ∈ planeHandle hR ↔ (annulusChart p).2 ∈ smoothedSurgeryArc R := by
    rw [planeHandle_mem_before hR hsmall (annulusChart a) hbase hq]
    change (z = z ∧ (annulusChart p).2 ∈ smoothedSurgeryArc R) ↔ _
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  have hc : a.val ∈ range (completedLocalTrace R ν) ↔
      ∃ σ t : ℝ, σ ^ 2 = 1 ∧ p.val.2 = horizontalHandleFibreArc R σ t := by
    rw [completedLocalTrace_mem_before hR a.val hbase hq]
    change (z = z ∧ (∃ σ t : ℝ, σ ^ 2 = 1 ∧ p.val.2 = horizontalHandleFibreArc R σ t)) ↔ _
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  exact hg.symm.trans ((mem_planeHandle_in_chart_iff hR hsmall a).trans hc)

end JainFirst.Pairwise.GraphTrace
