module

public import JainFirst.Pairwise.PlaneHandleTails
public import JainFirst.Pairwise.PlaneHandle
public import Mathlib.Analysis.Convex.Contractible
import all JainFirst.Pairwise.PlaneHandle

/-!
# A contractible open patch in the actual completed plane handle

The retained transverse coordinate is `τ * im c`. Bounding this coordinate
gives an open source which contracts first in `τ`, then in the punctured
circle. Its image under the constructed embedding is therefore contractible.
The fixed bound `1/4` stays inside the actual annulus chart for `R < 1/8`.
No classification of surfaces or comparison with an abstract compact core
is used here. The exterior-cover and global lifted-cover identifications are
separate from these source and image statements.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

set_option backward.isDefEq.respectTransparency false

/-- The circle coordinate in the completed source, with the point `-1` deleted. -/
def traceCircleSlit : Opens Circle :=
  ⟨{c | -1 < (c : ℂ).re}, isOpen_lt continuous_const (by fun_prop)⟩

theorem traceCircleSlit_mem_slitPlane (c : traceCircleSlit) :
    (c.val : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (c.val : ℂ).im = 0
  · left
    have hn := Circle.normSq_coe c.val
    rw [Complex.normSq_apply, hi] at hn
    have hr := c.property
    change -1 < (c.val : ℂ).re at hr
    nlinarith
  · exact Or.inr hi

theorem traceCircleSlit_exp_mem {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    Circle.exp t ∈ traceCircleSlit := by
  have ha := Circle.arg_exp ht.1 ht.2.le
  have hn := Circle.normSq_coe (Circle.exp t)
  have hnorm := Complex.abs_re_le_norm ((Circle.exp t : Circle) : ℂ)
  rw [Circle.norm_coe] at hnorm
  have hlower : -1 ≤ (((Circle.exp t : Circle) : ℂ)).re := (abs_le.mp hnorm).1
  change -1 < (((Circle.exp t : Circle) : ℂ)).re
  by_contra h
  have hr : (((Circle.exp t : Circle) : ℂ)).re = -1 := le_antisymm (le_of_not_gt h) hlower
  rw [Complex.normSq_apply, hr] at hn
  have hi : (((Circle.exp t : Circle) : ℂ)).im = 0 := by nlinarith [sq_nonneg (((Circle.exp t : Circle) : ℂ)).im]
  have hp := Complex.arg_eq_pi_iff.mpr ⟨by rw [hr]; norm_num, hi⟩
  rw [ha] at hp
  exact ht.2.ne hp

/-- The ordinary argument chart identifies the slit circle with an interval. -/
def traceCircleSlitAngle : traceCircleSlit ≃ₜ Ioo (-Real.pi) Real.pi where
  toFun c := ⟨Complex.arg (c.val : ℂ), Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi
      (traceCircleSlit_mem_slitPlane c))⟩
  invFun t := ⟨Circle.exp t, traceCircleSlit_exp_mem t.property⟩
  left_inv c := Subtype.ext (Circle.exp_arg c.val)
  right_inv t := Subtype.ext (Circle.arg_exp t.property.1 t.property.2.le)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro c
    have hc : Continuous (fun x : traceCircleSlit => (x.val : ℂ)) := by fun_prop
    exact (Complex.continuousAt_arg (traceCircleSlit_mem_slitPlane c)).comp
      (x := c) hc.continuousAt
  continuous_invFun := by fun_prop

theorem traceCircleSlit_contractible : ContractibleSpace traceCircleSlit := by
  let : ContractibleSpace (Ioo (-Real.pi) Real.pi) :=
    (convex_Ioo (-Real.pi) Real.pi).contractibleSpace ⟨0, by
      constructor <;> linarith [Real.pi_pos]⟩
  exact traceCircleSlitAngle.contractibleSpace

/-- An open source patch defined by the actual retained transverse coordinate. -/
def traceLocalSource (T : ℝ) : Opens (ℝ × Circle) :=
  ⟨{p | -1 < (p.2 : ℂ).re ∧ |p.1 * (p.2 : ℂ).im| < T},
    (isOpen_lt continuous_const (show Continuous (fun p : ℝ × Circle => (p.2 : ℂ).re)
      from by fun_prop)).inter
      (isOpen_lt (show Continuous (fun p : ℝ × Circle => |p.1 * (p.2 : ℂ).im|)
        from by fun_prop) continuous_const)⟩

/-- Inclusion in the completed local source constructed for the plane handle. -/
def traceLocalSourceInclusion (T : ℝ) : C(traceLocalSource T, completedTraceDomain) where
  toFun p := ⟨p.val, p.property.1⟩
  continuous_toFun := by fun_prop

theorem traceLocalSourceInclusion_isEmbedding (T : ℝ) :
    IsEmbedding (traceLocalSourceInclusion T) := by
  apply IsEmbedding.of_comp (traceLocalSourceInclusion T).continuous continuous_subtype_val
  exact IsEmbedding.subtypeVal

def traceLocalCircleProjection (T : ℝ) : C(traceLocalSource T, traceCircleSlit) where
  toFun p := ⟨p.val.2, p.property.1⟩
  continuous_toFun := by fun_prop

def traceLocalZeroSection {T : ℝ} (hT : 0 < T) : C(traceCircleSlit, traceLocalSource T) where
  toFun c := ⟨(0, c.val), c.property, by simpa using hT⟩
  continuous_toFun := by fun_prop

/-- Scaling only the longitudinal source parameter preserves the open patch. -/
def traceLocalSourceDeformation {T : ℝ} (hT : 0 < T) :
    (ContinuousMap.id (traceLocalSource T)).Homotopy
      ((traceLocalZeroSection hT).comp (traceLocalCircleProjection T)) where
  toFun p := ⟨((1 - (p.1 : ℝ)) * p.2.val.1, p.2.val.2), p.2.property.1, by
    have hs : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
    have hs' : 1 - (p.1 : ℝ) ≤ 1 := by linarith [p.1.property.1]
    rw [mul_assoc, abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans_lt p.2.property.2⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by apply Subtype.ext; simp
  map_one_left p := by apply Subtype.ext; simp [traceLocalZeroSection, traceLocalCircleProjection]

/-- The explicit source patch retracts onto its punctured-circle zero section. -/
def traceLocalSourceEquiv {T : ℝ} (hT : 0 < T) : traceLocalSource T ≃ₕ traceCircleSlit where
  toFun := traceLocalCircleProjection T
  invFun := traceLocalZeroSection hT
  left_inv := ⟨(traceLocalSourceDeformation hT).symm⟩
  right_inv := by
    have he : (traceLocalCircleProjection T).comp (traceLocalZeroSection hT) =
        ContinuousMap.id traceCircleSlit := by ext; rfl
    rw [he]

theorem traceLocalSource_contractible {T : ℝ} (hT : 0 < T) :
    ContractibleSpace (traceLocalSource T) := by
  let := traceCircleSlit_contractible
  exact (traceLocalSourceEquiv hT).contractibleSpace

/-- The corresponding patch in the actual completed embedded plane trace. -/
def traceLocalImage (R T : ℝ) (ν : ℂ) : Set (ℂ × ℂ) :=
  range (fun p : traceLocalSource T => completedLocalTrace R ν (traceLocalSourceInclusion T p))

theorem traceLocalImage_contractible {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ν : ℂ} (hν : ν ≠ 0) : ContractibleSpace (traceLocalImage R T ν) := by
  let := traceLocalSource_contractible hT
  exact ((completedLocalTrace_isClosedEmbedding hR hν).isEmbedding.comp
    (traceLocalSourceInclusion_isEmbedding T)).toHomeomorph.symm.contractibleSpace

/-- The fixed patch stays inside the injective reduced annulus chart. -/
theorem traceLocalSource_in_annulusChart {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (p : traceLocalSource (1 / 4)) :
    completedLocalTrace R horizontalTraceRotation (traceLocalSourceInclusion (1 / 4) p)
      ∈ annulusChartDomain := by
  let z := completedLocalTrace R horizontalTraceRotation (traceLocalSourceInclusion (1 / 4) p)
  have hb := norm_completedLocalTrace_snd_le hR (traceLocalSourceInclusion (1 / 4) p)
  have ht := p.property.2
  change |p.val.1 * (p.val.2 : ℂ).im| < 1 / 4 at ht
  change ‖z.2‖ ≤ 2 * |p.val.1 * (p.val.2 : ℂ).im| + R at hb
  have hz : ‖z.2‖ < 5 / 8 := by linarith
  rw [mem_annulusChartDomain]
  constructor
  · exact (Complex.abs_im_le_norm z.2).trans_lt (by linarith)
  · exact (Complex.abs_re_le_norm z.2).trans_lt (by linarith [Real.two_le_pi])

/-- Restriction of the bounded source to the already constructed annular source. -/
def traceLocalAnnularSource {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (p : traceLocalSource (1 / 4)) : localAnnularTraceSource hR :=
  ⟨traceLocalSourceInclusion (1 / 4) p, traceLocalSource_in_annulusChart hR hsmall p⟩

theorem traceLocalAnnularSource_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsOpenEmbedding (traceLocalAnnularSource hR hsmall) := by
  have he : IsEmbedding (traceLocalAnnularSource hR hsmall) := by
    apply IsEmbedding.of_comp (by unfold traceLocalAnnularSource; fun_prop) continuous_subtype_val
    exact traceLocalSourceInclusion_isEmbedding (1 / 4)
  refine ⟨he, ?_⟩
  have hr : range (traceLocalAnnularSource hR hsmall) =
      {p : localAnnularTraceSource hR | |p.val.val.1 * (p.val.val.2 : ℂ).im| < 1 / 4} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property.2
    · intro hp
      exact ⟨⟨p.val.val, p.val.property, hp⟩, rfl⟩
  rw [hr]
  exact isOpen_lt (by fun_prop) continuous_const

/-- The patch map has values in the actual global planar surgery surface. -/
def traceLocalPatchMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    C(traceLocalSource (1 / 4), planeHandle hR) where
  toFun p := ⟨localAnnularTrace hR (traceLocalAnnularSource hR hsmall p),
    Or.inl (mem_range_self _)⟩
  continuous_toFun := by
    change Continuous (localTracePiece hR ∘ traceLocalAnnularSource hR hsmall)
    exact (localTracePiece_isOpenEmbedding hR (by linarith)).continuous.comp
      (traceLocalAnnularSource_isOpenEmbedding hR hsmall).continuous

theorem traceLocalPatchMap_isOpenEmbedding {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsOpenEmbedding (traceLocalPatchMap hR hsmall) := by
  change IsOpenEmbedding (localTracePiece hR ∘ traceLocalAnnularSource hR hsmall)
  exact (localTracePiece_isOpenEmbedding hR (by linarith)).comp
    (traceLocalAnnularSource_isOpenEmbedding hR hsmall)

/-- The specific open set `U` used in the direct-cover proof. -/
def traceLocalPatch {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : Set (planeHandle hR) :=
  range (traceLocalPatchMap hR hsmall)

theorem traceLocalPatch_isOpen {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    IsOpen (traceLocalPatch hR hsmall) :=
  (traceLocalPatchMap_isOpenEmbedding hR hsmall).isOpen_range

theorem traceLocalPatch_contractible {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ContractibleSpace (traceLocalPatch hR hsmall) := by
  let := traceLocalSource_contractible (by norm_num : (0 : ℝ) < 1 / 4)
  exact (traceLocalPatchMap_isOpenEmbedding hR hsmall).isEmbedding.toHomeomorph.symm.contractibleSpace

end JainFirst.Pairwise.GraphTrace
