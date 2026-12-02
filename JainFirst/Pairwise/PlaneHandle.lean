module

public import JainFirst.Pairwise.PlaneHandleAnnulus
public import JainFirst.Pairwise.PlaneHandleProducts
public import JainFirst.Pairwise.PlaneHandleTails
public import JainFirst.Pairwise.PlaneHandleAtlas

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

local notation "B" => (heightDomain × Circle)
local notation "A" => (ℂ × (heightDomain × Circle))
local notation "ν" => horizontalTraceRotation

theorem centralBall_in_chart (w : Metric.closedBall (0 : ℂ) (1 / 2)) :
    ∀ z : ℂ, (z, w.val) ∈ annulusChartDomain := by
  have hw : ‖w.val‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using w.property
  intro z
  change |w.val.im| < 2 ∧ |w.val.re| < Real.pi / 2
  exact ⟨by linarith [Complex.abs_im_le_norm w.val],
    by linarith [Complex.abs_re_le_norm w.val, Real.two_le_pi]⟩

def centralBallPoint (w : Metric.closedBall (0 : ℂ) (1 / 2)) : B :=
  (annulusChart ⟨(0, w.val), centralBall_in_chart w 0⟩).2

/-- The closed inner disk at which the two exterior products are truncated. -/
def planeHandleCore : Set B := range centralBallPoint

theorem isClosed_planeHandleCore : IsClosed planeHandleCore := by
  let : CompactSpace (Metric.closedBall (0 : ℂ) (1 / 2)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : Continuous (fun w : Metric.closedBall (0 : ℂ) (1 / 2) =>
      (⟨(0, w.val), centralBall_in_chart w 0⟩ : annulusChartDomain)) :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  exact (isCompact_range ((annulusChart_isOpenEmbedding.continuous.comp hc).snd)).isClosed

theorem annulusChart_mem_core_iff (p : annulusChartDomain) :
    (annulusChart p).2 ∈ planeHandleCore ↔ ‖p.val.2‖ ≤ 1 / 2 := by
  constructor
  · rintro ⟨w, hw⟩
    have he : annulusChart ⟨(p.val.1, w.val), centralBall_in_chart w p.val.1⟩ = annulusChart p :=
      Prod.ext rfl hw
    have he' := congrArg (fun z : annulusChartDomain => z.val.2)
      (annulusChart_isOpenEmbedding.injective he)
    rw [← he']
    simpa [Metric.mem_closedBall, dist_zero_right] using w.property
  · intro hp
    exact ⟨⟨p.val.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩, rfl⟩

theorem mem_annulusChart_of_mem_core {p : A} (hp : p.2 ∈ planeHandleCore) :
    p ∈ range annulusChart := by
  obtain ⟨w, hw⟩ := hp
  exact ⟨⟨(p.1, w.val), centralBall_in_chart w p.1⟩, Prod.ext rfl hw⟩

private theorem planeHandle_circleExp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] using Complex.exp_pi_mul_I

/-- Every equator point except the opposite longitude is in the surgery chart. -/
theorem annulusChart_equator_preimage (c : Circle) (hc : c ≠ 1) :
    ∃ p : annulusChartDomain, p.val.2.im = 0 ∧ (annulusChart p).2 = surgeryEquator c := by
  let θ := Complex.arg ((-c : Circle) : ℂ)
  have hlower : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hupper : θ < Real.pi := by
    have hle : θ ≤ Real.pi := Complex.arg_le_pi _
    apply lt_of_le_of_ne hle
    intro he
    have hn : Circle.exp θ = -c := Circle.exp_arg (-c)
    rw [he, planeHandle_circleExp_pi] at hn
    exact hc (by simpa using congrArg (fun u : Circle => -u) hn.symm)
  let w : ℂ := ((θ / 2 : ℝ) : ℂ)
  have hw : (0, w) ∈ annulusChartDomain := by
    change |w.im| < 2 ∧ |w.re| < Real.pi / 2
    simp only [w, Complex.ofReal_im, Complex.ofReal_re, abs_zero, abs_lt]
    exact ⟨by norm_num, ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨(0, w), hw⟩, Complex.ofReal_im _, Prod.ext (Subtype.ext ?_) ?_⟩
  · change w.im / 2 = 0
    simp [w]
  · change Circle.exp (Real.pi + 2 * w.re) = c
    rw [show 2 * w.re = θ by simp only [w, Complex.ofReal_re]; ring,
      Circle.exp_add, planeHandle_circleExp_pi,
      show Circle.exp θ = -c from Circle.exp_arg (-c)]
    simp

theorem surgeryEquator_one_not_mem_planeHandleCore : surgeryEquator (1 : Circle) ∉ planeHandleCore := by
  rintro ⟨w, hw⟩
  have he : Circle.exp (Real.pi + 2 * w.val.re) = 1 := congrArg Prod.snd hw
  have hb : |w.val.re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using w.property)
  have hpos : 0 < Real.pi + 2 * w.val.re := by linarith [Real.two_le_pi, (abs_le.mp hb).1]
  have hlt : Real.pi + 2 * w.val.re < 2 * Real.pi := by linarith [Real.two_le_pi, (abs_le.mp hb).2]
  rw [← Circle.exp_zero] at he
  have heq := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    ⟨hpos.le, hlt⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩ he
  linarith

private theorem crossing_mem_core : surgeryEquator (-1) ∈ planeHandleCore := by
  let w : Metric.closedBall (0 : ℂ) (1 / 2) := ⟨0, by simp [Metric.mem_closedBall]⟩
  refine ⟨w, Prod.ext (Subtype.ext ?_) ?_⟩
  · change (0 : ℝ) / 2 = 0
    norm_num
  · change Circle.exp (Real.pi + 2 * 0) = -1
    simpa only [mul_zero, add_zero] using planeHandle_circleExp_pi

theorem meridian_annulusChart_iff (p : annulusChartDomain) :
    (annulusChart p).2.2 = -1 ↔ p.val.2.re = 0 := by
  change Circle.exp (Real.pi + 2 * p.val.2.re) = -1 ↔ p.val.2.re = 0
  have hr : |p.val.2.re| < Real.pi / 2 := p.property.2
  constructor
  · intro he
    rw [← planeHandle_circleExp_pi] at he
    have hj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    have h := hj (show Real.pi + 2 * p.val.2.re ∈ Ico 0 (2 * Real.pi) from
      ⟨by linarith [(abs_lt.mp hr).1], by linarith [(abs_lt.mp hr).2]⟩)
      (show Real.pi ∈ Ico 0 (2 * Real.pi) from ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩) he
    linarith
  · intro hr
    simpa only [hr, mul_zero, add_zero] using planeHandle_circleExp_pi

/-- Restriction of the original local source to the injective reduced chart. -/
def localAnnularTraceSource {R : ℝ} (hR : 0 < R) : Opens completedTraceDomain :=
  ⟨completedLocalTrace R ν ⁻¹' annulusChartDomain,
    annulusChartDomain.isOpen.preimage (contMDiff_completedLocalTrace hR ν).continuous⟩

def localAnnularTraceCoordinates {R : ℝ} (hR : 0 < R) (p : localAnnularTraceSource hR) :
    annulusChartDomain := ⟨completedLocalTrace R ν p.val, p.property⟩

def localAnnularTrace {R : ℝ} (hR : 0 < R) : localAnnularTraceSource hR → A :=
  annulusChart ∘ localAnnularTraceCoordinates hR

private theorem localAnnularTraceCoordinates_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (localAnnularTraceCoordinates hR) :=
  (completedLocalTrace_isClosedEmbedding hR horizontalTraceRotation_ne_zero).restrictPreimage _

theorem localAnnularTrace_isEmbedding {R : ℝ} (hR : 0 < R) :
    IsEmbedding (localAnnularTrace hR) :=
  annulusChart_isOpenEmbedding.isEmbedding.comp
    (localAnnularTraceCoordinates_isClosedEmbedding hR).isEmbedding

theorem annulusChart_mem_localAnnularTrace_iff {R : ℝ} (hR : 0 < R) (p : annulusChartDomain) :
    annulusChart p ∈ range (localAnnularTrace hR) ↔
      p.val ∈ range (completedLocalTrace R ν) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.val, congrArg Subtype.val (annulusChart_isOpenEmbedding.injective hq)⟩
  · rintro ⟨q, hq⟩
    have hm : completedLocalTrace R ν q ∈ annulusChartDomain := hq ▸ p.property
    exact ⟨⟨q, hm⟩, congrArg annulusChart (Subtype.ext hq)⟩

private theorem annulusChart_mem_equatorTraceProduct_iff (R : ℝ) (p : annulusChartDomain) :
    annulusChart p ∈ range (equatorTraceProduct R) ↔
      p.val ∈ range (fun a : ℝ × ℝ => (horizontalPlanarArc R (-1) ν a.1, (a.2 : ℂ))) := by
  constructor
  · rintro ⟨⟨q, u⟩, h⟩
    have hz : horizontalPlanarArc R (-1) ν q = p.val.1 := congrArg Prod.fst h
    have hw : 0 = p.val.2.im / 2 := congrArg (fun a : A => (a.2.1 : ℝ)) h
    exact ⟨(q, p.val.2.re), Prod.ext hz (Complex.ext rfl (by simpa using (by linarith : 0 = p.val.2.im)))⟩
  · rintro ⟨⟨q, x⟩, h⟩
    have hz : horizontalPlanarArc R (-1) ν q = p.val.1 := congrArg Prod.fst h
    refine ⟨(q, (annulusChart p).2.2), Prod.ext hz (Prod.ext (Subtype.ext ?_) rfl)⟩
    have hw : 0 = p.val.2.im := congrArg (fun a : ℂ × ℂ => a.2.im) h
    change 0 = p.val.2.im / 2
    linarith

private theorem annulusChart_mem_meridianTraceProduct_iff (R : ℝ) (p : annulusChartDomain) :
    annulusChart p ∈ range (meridianTraceProduct R) ↔
      p.val ∈ range (fun a : ℝ × ℝ =>
        (horizontalPlanarArc R 1 ν a.1, (a.2 : ℂ) * Complex.I)) := by
  constructor
  · rintro ⟨⟨q, h⟩, he⟩
    have hz : horizontalPlanarArc R 1 ν q = p.val.1 := congrArg Prod.fst he
    have hr := (meridian_annulusChart_iff p).mp (congrArg (fun a : A => a.2.2) he).symm
    exact ⟨(q, p.val.2.im), Prod.ext hz (Complex.ext (by simp [hr]) (by simp))⟩
  · rintro ⟨⟨q, y⟩, he⟩
    have hz : horizontalPlanarArc R 1 ν q = p.val.1 := congrArg Prod.fst he
    have hr : p.val.2.re = 0 := by
      simpa using (congrArg (fun a : ℂ × ℂ => a.2.re) he).symm
    exact ⟨(q, (annulusChart p).2.1), Prod.ext hz
      (Prod.ext rfl ((meridian_annulusChart_iff p).mpr hr).symm)⟩

/-- The exterior products coincide with the local trace on the entire
overlap, with their original planar parametrization. -/
theorem planeHandle_exterior_overlap {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (p : annulusChartDomain) (hp : (annulusChart p).2 ∉ planeHandleCore) :
    annulusChart p ∈ range (localAnnularTrace hR) ↔
      annulusChart p ∈ range (equatorTraceProduct R) ∪ range (meridianTraceProduct R) := by
  have hw : 1 / 2 < ‖p.val.2‖ := lt_of_not_ge (fun h => hp ((annulusChart_mem_core_iff p).mpr h))
  rw [annulusChart_mem_localAnnularTrace_iff hR, mem_union,
    annulusChart_mem_equatorTraceProduct_iff, annulusChart_mem_meridianTraceProduct_iff]
  exact completedLocalTrace_mem_range_iff_exterior hR p.val (hsmall.trans hw)

/-- The global planar trace, as an actual subset of the native reduced annulus product. -/
def planeHandle {R : ℝ} (hR : 0 < R) : Set A :=
  range (localAnnularTrace hR) ∪
    ((range (equatorTraceProduct R) ∪ range (meridianTraceProduct R)) ∩
      (Prod.snd ⁻¹' planeHandleCore)ᶜ)

theorem mem_planeHandle_in_chart_iff {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (p : annulusChartDomain) : annulusChart p ∈ planeHandle hR ↔
      p.val ∈ range (completedLocalTrace R ν) := by
  rw [← annulusChart_mem_localAnnularTrace_iff hR]
  constructor
  · rintro (hl | ⟨he, hp⟩)
    · exact hl
    · exact (planeHandle_exterior_overlap hR hsmall p hp).mpr he
  · exact Or.inl

theorem mem_planeHandle_outside_core_iff {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    {p : A} (hp : p.2 ∉ planeHandleCore) : p ∈ planeHandle hR ↔
      p ∈ range (equatorTraceProduct R) ∪ range (meridianTraceProduct R) := by
  constructor
  · rintro (⟨q, rfl⟩ | ⟨he, _⟩)
    · exact (planeHandle_exterior_overlap hR hsmall (localAnnularTraceCoordinates hR q) hp).mp
        (mem_range_self q)
    · exact he
  · exact fun he => Or.inr ⟨he, hp⟩

theorem isClosed_planeHandle {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsClosed (planeHandle hR) := by
  rw [← isOpen_compl_iff]
  have he : (planeHandle hR)ᶜ =
      annulusChart '' {p | p.val ∉ range (completedLocalTrace R ν)} ∪
        ((Prod.snd ⁻¹' planeHandleCore)ᶜ \
          (range (equatorTraceProduct R) ∪ range (meridianTraceProduct R))) := by
    ext p
    constructor
    · intro hp
      by_cases hk : p.2 ∈ planeHandleCore
      · obtain ⟨q, rfl⟩ := mem_annulusChart_of_mem_core hk
        exact Or.inl ⟨q, fun hq => hp ((mem_planeHandle_in_chart_iff hR hsmall q).mpr hq), rfl⟩
      · exact Or.inr ⟨hk, fun h => hp ((mem_planeHandle_outside_core_iff hR hsmall hk).mpr h)⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨hk, hq⟩) hp
      · exact hq ((mem_planeHandle_in_chart_iff hR hsmall q).mp hp)
      · exact hq ((mem_planeHandle_outside_core_iff hR hsmall hk).mp hp)
  rw [he]
  exact (annulusChart_isOpenEmbedding.isOpenMap _ <|
    (completedLocalTrace_isClosedEmbedding hR horizontalTraceRotation_ne_zero).isClosed_range
      |>.isOpen_compl.preimage continuous_subtype_val).union
    ((isClosed_planeHandleCore.preimage continuous_snd).isOpen_compl.sdiff
      ((equatorTraceProduct_isClosedEmbedding hR).isClosed_range.union
        (meridianTraceProduct_isClosedEmbedding hR).isClosed_range))

private def equatorExteriorRegion : Opens A :=
  ⟨{p | p.2 ∉ planeHandleCore ∧ p.2.2 ≠ -1},
    (isClosed_planeHandleCore.preimage continuous_snd).isOpen_compl.inter
      (isClosed_eq continuous_snd.snd continuous_const).isOpen_compl⟩

private def meridianExteriorRegion : Opens A :=
  ⟨{p | p.2 ∉ planeHandleCore ∧ (p.2.1 : ℝ) ≠ 0},
    (isClosed_planeHandleCore.preimage continuous_snd).isOpen_compl.inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd.fst) continuous_const).isOpen_compl⟩

private def equatorExteriorSource {R : ℝ} (hR : 0 < R) : Opens (ℝ × Circle) :=
  ⟨equatorTraceProduct R ⁻¹' equatorExteriorRegion,
    equatorExteriorRegion.isOpen.preimage (equatorTraceProduct_isClosedEmbedding hR).continuous⟩

private def meridianExteriorSource {R : ℝ} (hR : 0 < R) : Opens (ℝ × heightDomain) :=
  ⟨meridianTraceProduct R ⁻¹' meridianExteriorRegion,
    meridianExteriorRegion.isOpen.preimage (meridianTraceProduct_isClosedEmbedding hR).continuous⟩

private def localTracePiece {R : ℝ} (hR : 0 < R) (p : localAnnularTraceSource hR) : planeHandle hR :=
  ⟨localAnnularTrace hR p, Or.inl (mem_range_self p)⟩

private def equatorTracePiece {R : ℝ} (hR : 0 < R) (p : equatorExteriorSource hR) : planeHandle hR :=
  ⟨equatorTraceProduct R p.val, Or.inr ⟨Or.inl (mem_range_self p.val), p.property.1⟩⟩

private def meridianTracePiece {R : ℝ} (hR : 0 < R) (p : meridianExteriorSource hR) : planeHandle hR :=
  ⟨meridianTraceProduct R p.val, Or.inr ⟨Or.inr (mem_range_self p.val), p.property.1⟩⟩

private theorem mem_range_equatorTraceProduct_longitude_ne {R : ℝ} {p : A}
    (hp : p ∈ range (equatorTraceProduct R)) (hk : p.2 ∉ planeHandleCore) : p.2.2 ≠ -1 := by
  obtain ⟨⟨q, u⟩, rfl⟩ := hp
  intro he
  change u = -1 at he
  subst u
  exact hk crossing_mem_core

private theorem mem_range_meridianTraceProduct_height_ne {R : ℝ} {p : A}
    (hp : p ∈ range (meridianTraceProduct R)) (hk : p.2 ∉ planeHandleCore) : (p.2.1 : ℝ) ≠ 0 := by
  obtain ⟨⟨q, h⟩, rfl⟩ := hp
  intro he
  have hh : h = (surgeryEquator (-1)).1 := Subtype.ext he
  rw [hh] at hk
  exact hk crossing_mem_core

private theorem localTracePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsOpenEmbedding (localTracePiece hR) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (localAnnularTrace_isEmbedding hR), ?_⟩
  have he : range (localTracePiece hR) = Subtype.val ⁻¹' range annulusChart := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_range_self (localAnnularTraceCoordinates hR q)
    · rintro ⟨q, hq⟩
      have hp := p.property
      rw [← hq] at hp
      obtain ⟨r, hr⟩ := (mem_planeHandle_in_chart_iff hR hsmall q).mp hp
      refine ⟨⟨r, ?_⟩, Subtype.ext ?_⟩
      · change completedLocalTrace R ν r ∈ annulusChartDomain
        rw [hr]
        exact q.property
      exact (congrArg annulusChart (Subtype.ext hr)).trans hq
  rw [he]
  exact annulusChart_isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

private theorem equatorTracePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsOpenEmbedding (equatorTracePiece hR) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    ((equatorTraceProduct_isClosedEmbedding hR).isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  have he : range (equatorTracePiece hR) = Subtype.val ⁻¹' equatorExteriorRegion := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hp
      have hup : p.val ∈ equatorExteriorRegion := hp
      rcases (mem_planeHandle_outside_core_iff hR hsmall hup.1).mp p.property with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
        change equatorTraceProduct R q ∈ equatorExteriorRegion
        rwa [hq]
      · exact False.elim (hup.2 (congrArg (fun a : A => a.2.2) hq).symm)
  rw [he]
  exact equatorExteriorRegion.isOpen.preimage continuous_subtype_val

private theorem meridianTracePiece_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsOpenEmbedding (meridianTracePiece hR) := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    ((meridianTraceProduct_isClosedEmbedding hR).isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  have he : range (meridianTracePiece hR) = Subtype.val ⁻¹' meridianExteriorRegion := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hp
      have hup : p.val ∈ meridianExteriorRegion := hp
      rcases (mem_planeHandle_outside_core_iff hR hsmall hup.1).mp p.property with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact False.elim (hup.2 (congrArg (fun a : A => (a.2.1 : ℝ)) hq).symm)
      · refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
        change meridianTraceProduct R q ∈ meridianExteriorRegion
        rwa [hq]
  rw [he]
  exact meridianExteriorRegion.isOpen.preimage continuous_subtype_val

theorem localAnnularTrace_isLagrangianEmbedding {R : ℝ} (hR : 0 < R) :
    nativeAnnulusForm_isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 1))
      (localAnnularTrace hR) := by
  apply annulusChart_comp_isLagrangianEmbedding
  exact (completedLocalTrace_isLagrangianEmbedding hR horizontalTraceRotation_normSq).comp_subtype_val
    (localAnnularTraceSource hR)

/-- The topology of the global trace is its subspace topology. The local
surface and the two exterior product charts give it a smooth manifold
structure for which the one inclusion is a proper Lagrangian embedding. -/
theorem planeHandle_isProperLagrangian {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    ∃ c : ChartedSpace (ℝ × ℝ) (planeHandle hR),
      letI := c
      IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (planeHandle hR) ∧
        nativeAnnulusForm_isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val : planeHandle hR → A) ∧
        IsProperMap (Subtype.val : planeHandle hR → A) := by
  apply JainFirst.Pairwise.exists_planeHandleAtlas nativeAnnulusForm_isNondegenerate
    (planeHandle hR) (isClosed_planeHandle hR hsmall)
  let e : (ℝ × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (ℝ × ℝ) :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by simp [Module.finrank_prod])).some
  intro p
  rcases p.property with ⟨q, hq⟩ | ⟨he, hk⟩
  · rw [← show localTracePiece hR q = p from Subtype.ext hq]
    exact JainFirst.Pairwise.exists_lagrangianModelPatch_of_openEmbedding
      nativeAnnulusForm_isNondegenerate _ _ (localTracePiece_isOpenEmbedding hR hsmall)
      (localAnnularTrace_isLagrangianEmbedding hR) e q
  · rcases he with he | he
    · obtain ⟨q, hq⟩ := he
      have ha : equatorTraceProduct R q ∈ equatorExteriorRegion := by
        rw [hq]
        exact ⟨hk, mem_range_equatorTraceProduct_longitude_ne ⟨q, hq⟩ hk⟩
      let a : equatorExteriorSource hR := ⟨q, ha⟩
      rw [← show equatorTracePiece hR a = p from Subtype.ext hq]
      exact JainFirst.Pairwise.exists_lagrangianModelPatch_of_openEmbedding
        nativeAnnulusForm_isNondegenerate _ _ (equatorTracePiece_isOpenEmbedding hR hsmall)
        ((equatorTraceProduct_isLagrangianEmbedding annulusAreaForm_isNondegenerate hR).comp_subtype_val
          (equatorExteriorSource hR)) e a
    · obtain ⟨q, hq⟩ := he
      have ha : meridianTraceProduct R q ∈ meridianExteriorRegion := by
        rw [hq]
        exact ⟨hk, mem_range_meridianTraceProduct_height_ne ⟨q, hq⟩ hk⟩
      let a : meridianExteriorSource hR := ⟨q, ha⟩
      rw [← show meridianTracePiece hR a = p from Subtype.ext hq]
      exact JainFirst.Pairwise.exists_lagrangianModelPatch_of_openEmbedding
        nativeAnnulusForm_isNondegenerate _ _ (meridianTracePiece_isOpenEmbedding hR hsmall)
        ((meridianTraceProduct_isLagrangianEmbedding annulusAreaForm_isNondegenerate hR).comp_subtype_val
          (meridianExteriorSource hR)) (ContinuousLinearEquiv.refl ℝ _) a

end JainFirst.Pairwise.GraphTrace
