module

public import JainFirst.Floer.UnaryStripPerturbations
import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport

/-! The full unary chart is a conformal coordinate on the actual punctured disc,
with its inverse continuous up to both Lagrangian sides. -/

public noncomputable section

open Complex Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem openStrip_open : IsOpen openStrip :=
  isOpen_Ioo.preimage continuous_snd

private theorem closedStrip_of_open {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    p ∈ closedStrip :=
  Ioo_subset_Icc_self hp

private theorem shiftedZero_eq_full : shiftedStripChart 0 = fullStripChart :=
  funext fun p ↦ by rw [shiftedStripChart_apply, add_zero]

private theorem fullStripChart_contDiffAt {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    ContDiffAt ℝ ∞ fullStripChart p := by
  rw [← shiftedZero_eq_full]
  exact contDiffAt_shiftedStripChart 0 hp

/-- The full strip has its usual actual punctured-disc source including the sides. -/
def unaryFullStripHomeomorph (d : PolygonDomain 1) : closedStrip ≃ₜ d.surface where
  toFun p := ⟨unaryFullStripChart d p, (unaryFullStripChart_bijOn d).mapsTo p.property⟩
  invFun z := ⟨unaryStripCoordinate d z, unaryStripCoordinate_mem d z.property⟩
  left_inv p := Subtype.ext (unaryStripCoordinate_chart d p.property)
  right_inv z := Subtype.ext (unaryStripChart_coordinate d z.property)
  continuous_toFun := ((unaryFullStripChart_contDiffOn d).continuousOn.comp_continuous
    continuous_subtype_val Subtype.property).subtype_mk _
  continuous_invFun := by
    have h : ContinuousOn (unaryStripCoordinate d) d.surface :=
      fun z hz ↦ (unaryStripCoordinate_contDiffAt d hz).continuousAt.continuousWithinAt
    exact (h.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _

/-- Interior points correspond to the actual open disc. -/
theorem unaryFullStripChart_mapsTo_openDisc (d : PolygonDomain 1) :
    MapsTo (unaryFullStripChart d) openStrip openDisc := by
  intro p hp
  change (normalizeUnaryDomain d).toFun (fullStripChart p) ∈ openDisc
  apply (normalizeUnaryDomain d).interior
  rw [← shiftedZero_eq_full]
  exact shiftedStripChart_interior 0 hp

/-- Boundary points of the full strip go to the boundary circle. -/
theorem unaryFullStripChart_mem_boundary (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p.2 = 0 ∨ p.2 = 1) :
    unaryFullStripChart d p ∈ discBoundary := by
  change (normalizeUnaryDomain d).toFun (fullStripChart p) ∈ discBoundary
  apply (normalizeUnaryDomain d).boundary
  rw [← shiftedZero_eq_full]
  exact shiftedStripChart_boundary 0 hp

/-- The full chart is bijective between the actual interiors. -/
theorem unaryFullStripChart_bijOn_open (d : PolygonDomain 1) :
    BijOn (unaryFullStripChart d) openStrip openDisc := by
  refine ⟨unaryFullStripChart_mapsTo_openDisc d,
    (unaryFullStripChart_bijOn d).injOn.mono (fun _ ↦ closedStrip_of_open), ?_⟩
  intro z hz
  obtain ⟨p, hp, rfl⟩ :=
    (unaryFullStripChart_bijOn d).surjOn (DiscBoundaryExpansion.openDisc_subset_surface d hz)
  refine ⟨p, ?_, rfl⟩
  have hp' : p.2 ∈ Icc (0 : ℝ) 1 := hp
  by_contra hn
  have hc : p.2 = 0 ∨ p.2 = 1 := by
    by_contra hn'
    push Not at hn'
    exact hn ⟨lt_of_le_of_ne hp'.1 (Ne.symm hn'.1), lt_of_le_of_ne hp'.2 hn'.2⟩
  have hboundary := unaryFullStripChart_mem_boundary d hc
  exact (ne_of_lt (Metric.mem_ball.mp hz)) (Metric.mem_sphere.mp hboundary)

/-- The chart is real differentiable at every interior strip point. -/
theorem unaryFullStripChart_differentiableAt (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    DifferentiableAt ℝ (unaryFullStripChart d) p := by
  have hs : closedStrip ∈ 𝓝 p :=
    mem_of_superset (openStrip_open.mem_nhds hp) (fun _ ↦ closedStrip_of_open)
  exact ((unaryFullStripChart_contDiffOn d p (closedStrip_of_open hp)).contDiffAt hs)
    |>.differentiableAt (by simp)

/-- The transverse derivative equals the longitudinal derivative multiplied by `I`. -/
theorem unaryFullStripChart_conformal (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    fderiv ℝ (unaryFullStripChart d) p (0, 1) =
      I * fderiv ℝ (unaryFullStripChart d) p (1, 0) := by
  let f := normalizeUnaryDomain d
  have he : fullStripChart p ∈ openDisc := by
    rw [← shiftedZero_eq_full]
    exact shiftedStripChart_interior 0 hp
  have hf := ((f.holomorphic _ he).differentiableAt (Metric.isOpen_ball.mem_nhds he)).hasDerivAt
  have hc := ((fullStripChart_contDiffAt (closedStrip_of_open hp)).differentiableAt
    (by simp)).hasFDerivAt
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp p hc
  rw [show fderiv ℝ (unaryFullStripChart d) p = _ from h.fderiv]
  have hbase := shiftedStripChart_conformal 0 (closedStrip_of_open hp)
  rw [shiftedZero_eq_full] at hbase
  change fderiv ℝ fullStripChart p (0, 1) * deriv f.toFun (fullStripChart p) =
    I * (fderiv ℝ fullStripChart p (1, 0) * deriv f.toFun (fullStripChart p))
  rw [hbase, mul_assoc]

/-- No interior point has a zero longitudinal vector in the full chart. -/
theorem unaryFullStripChart_first_ne_zero (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    fderiv ℝ (unaryFullStripChart d) p (1, 0) ≠ 0 := by
  let f := unaryFullStripChart d
  let g := unaryStripCoordinate d
  have hleft : (g ∘ f) =ᶠ[𝓝 p] id := mem_of_superset (openStrip_open.mem_nhds hp)
    (fun _ hq ↦ unaryStripCoordinate_chart d (closedStrip_of_open hq))
  have hg := (unaryStripCoordinate_contDiffAt d
    ((unaryFullStripChart_bijOn d).mapsTo (closedStrip_of_open hp))).differentiableAt (by simp)
  have hd := (hg.hasFDerivAt.comp p (unaryFullStripChart_differentiableAt d hp).hasFDerivAt).fderiv
  rw [hleft.fderiv_eq, fderiv_id] at hd
  intro hzero
  have he := DFunLike.congr_fun hd (1, 0)
  change (1, 0) = fderiv ℝ g (f p) (fderiv ℝ f p (1, 0)) at he
  rw [show fderiv ℝ f p (1, 0) = 0 from hzero, map_zero] at he
  exact one_ne_zero (congrArg Prod.fst he)

end JainFirst.Floer.UnaryStrip
