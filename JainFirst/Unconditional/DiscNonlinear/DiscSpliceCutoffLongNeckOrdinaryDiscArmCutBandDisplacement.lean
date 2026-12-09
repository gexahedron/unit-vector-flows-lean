module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmMarkedReaderMorrey
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPlateauChoice

import JainFirst.Native.NativeDiscFacePreglueDomainEstimates
import Mathlib.Analysis.Calculus.MeanValue

/-! Ungauged value displacement for the actual old marked disc reader on the
canonical complementary cutoff transition. The radial bounds use the smooth
regularized radius of the cutoff, not a narrower physical annulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue PlateauChoice
open ConformalRetainedDiscSection (DiscSpliceScalarCut)
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace DiscRightInverse
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
set_option quotPrecheck false in
local notation "markOne" => (⟨1, by simp [Floer.closedDisc]⟩ : Floer.closedDisc)

/-- Control the actual inverse of a fixed old disc automorphism between
two points of the closed disc, including its genuine boundary. -/
private theorem oldDiscInverse_closedDisc_displacement (f : DiscAutomorphism) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Floer.closedDisc, ∀ y ∈ Floer.closedDisc,
      ‖f.invFun y - f.invFun x‖ ≤ L * ‖y - x‖ := by
  have hf : ContDiffOn ℝ ∞ f.invFun Floer.closedDisc := f.symm.contDiffOn_closedDisc
  have hUD : UniqueDiffOn ℝ (Floer.closedDisc : Set ℂ) := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
    rw [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact nonempty_ball.2 zero_lt_one
  have hcont : ContinuousOn (fderivWithin ℝ f.invFun Floer.closedDisc) Floer.closedDisc :=
    hf.continuousOn_fderivWithin hUD
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x hx y hy
  exact (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn (by simp)) (fun w hw ↦ (hL w hw).trans (le_max_left _ _)) hx hy

/-- The nonzero overlap and the closed derivative support both lie in the
actual closed band of the canonical smooth logarithmic cutoff. -/
private theorem oldDiscCut_overlap_or_tsupport_fderiv_band
    (upper : Bool) (node ε len : ℝ) (hε : 0 < ε) (hlen : 0 < len)
    (cO cD : DiscSpliceScalarCut)
    (hO : cO.cutoff = longNeckExteriorCutoff upper node ε len)
    (hD : cD.cutoff = longNeckInteriorCutoff upper node ε len)
    {z : Point}
    (hz : z ∈ tsupport (fderiv ℝ cD.cutoff) ∨ (cO.cutoff z ≠ 0 ∧ cD.cutoff z ≠ 0)) :
    Real.exp (-2 * len) ≤ radialRadius ε (sideCoordinate upper node z) ∧
      radialRadius ε (sideCoordinate upper node z) ≤ Real.exp (-len) := by
  let ρ (p : Point) := radialRadius ε (sideCoordinate upper node p)
  let lo := Real.exp (-2 * len)
  let hi := Real.exp (-len)
  have hc : Continuous ρ :=
    (contDiff_radialRadius hε).continuous.comp (sideCoordinate_contDiff upper node).continuous
  have ho0 {p : Point} (hp : ρ p ≤ lo) : cO.cutoff p = 0 := by
    rw [hO]
    exact longNeckExteriorCutoff_zero upper node hε hlen hp
  have ho1 {p : Point} (hp : hi ≤ ρ p) : cO.cutoff p = 1 := by
    rw [hO]
    exact longNeckExteriorCutoff_one upper node hε hlen hp
  have hd1 {p : Point} (hp : ρ p ≤ lo) : cD.cutoff p = 1 := by
    rw [hD,longNeckInteriorCutoff,← hO,ho0 hp,sub_zero]
  have hd0 {p : Point} (hp : hi ≤ ρ p) : cD.cutoff p = 0 := by
    rw [hD,longNeckInteriorCutoff,← hO,ho1 hp,sub_self]
  rcases hz with hzd | ⟨hzo,hzi⟩
  · let band : Set Point := {p | lo ≤ ρ p ∧ ρ p ≤ hi}
    have hband : IsClosed band :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hsub : Function.support (fderiv ℝ cD.cutoff) ⊆ band := by
      intro p hp
      change lo ≤ ρ p ∧ ρ p ≤ hi
      constructor
      · by_contra! hn
        have hn' : ∀ᶠ y in 𝓝 p, ρ y < lo :=
          (isOpen_lt hc continuous_const).mem_nhds hn
        have he : cD.cutoff =ᶠ[𝓝 p] (fun _ : Point ↦ (1 : ℝ)) :=
          hn'.mono fun _ hy ↦ hd1 hy.le
        exact hp (he.fderiv_eq.trans (fderiv_const_apply (1 : ℝ)))
      · by_contra! hn
        have hn' : ∀ᶠ y in 𝓝 p, hi < ρ y :=
          (isOpen_lt continuous_const hc).mem_nhds hn
        have he : cD.cutoff =ᶠ[𝓝 p] (fun _ : Point ↦ (0 : ℝ)) :=
          hn'.mono fun _ hy ↦ hd0 hy.le
        exact hp (he.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))
    exact (closure_minimal hsub hband) hzd
  · exact ⟨le_of_not_gt (fun h ↦ hzo (ho0 h.le)),le_of_not_gt (fun h ↦ hzi (hd0 h.le))⟩

/-- Read the original cutoff Cayley at the actual regularized lower band
edge. A factor of two permits the physical radius to be slightly smaller
than the regularized radius; no derivative or weighted estimate enters. -/
private theorem oldDiscCut_discCoordinate_displacement_of_band
    (upper : Bool) (node len : ℝ) (hlen : Real.log 32 ≤ len)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hlo : Real.exp (-2 * len) ≤
      radialRadius (Real.exp (-3 * len)) (sideCoordinate upper node z)) :
    ‖discCoordinate upper node (Real.exp (-3 * len)) z - 1‖ ≤ 4 * Real.exp (-len) := by
  let ε := Real.exp (-3 * len)
  let a := Real.exp (-2 * len)
  let ζ := sideCoordinate upper node z
  let r := ‖ζ‖
  let ρ := radialRadius ε ζ
  have hε : 0 < ε := Real.exp_pos _
  have ha : 0 < a := Real.exp_pos _
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hratio : ε / a = Real.exp (-len) := by
    change Real.exp (-3 * len) / Real.exp (-2 * len) = Real.exp (-len)
    rw [← Real.exp_sub]
    congr 1
    ring
  have hhalf : Real.exp (-len) ≤ 1 / 2 := calc
    _ ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hlen)
    _ = 1 / 32 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 32),one_div]
    (1 / 32 : ℝ) ≤ 1 / 2 := by norm_num
  have hεa : ε ≤ a / 2 := calc
    ε = Real.exp (-len) * a := (div_eq_iff ha.ne').1 hratio
    _ ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hhalf ha.le
    _ = a / 2 := by ring
  have hρsq : ρ ^ 2 = ε ^ 2 + r ^ 2 := radialRadius_sq ε ζ
  have hρ : ρ ≤ ε + r :=
    (sq_le_sq₀ (radialRadius_pos hε ζ).le (add_nonneg hε.le hr₀)).mp
      (by nlinarith [hρsq,mul_nonneg hε.le hr₀])
  have haρ : a ≤ ρ := hlo
  have hr : a / 2 ≤ r := by linarith
  have hrpos : 0 < r := (half_pos ha).trans_le hr
  have hC : ‖discCoordinate upper node ε z - 1‖ ≤ 2 * ε / r :=
    cutoffCayley_norm_sub_one_le insertionCutoff insertionCutoff_nonneg
      insertionCutoff_pos_zero hε (sideCoordinate_mem_halfPlane upper node hz)
      (norm_pos_iff.mp hrpos) (insertionCutoff_le_one ζ)
  calc
    _ ≤ 2 * ε / r := hC
    _ ≤ 2 * ε / (a / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos ha) hr
    _ = 4 * Real.exp (-len) := by
      rw [div_div_eq_mul_div,show 2 * ε * 2 = 4 * ε by ring,mul_div_assoc,hratio]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure D

variable (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
set_option quotPrecheck false in
local notation "side" => c.2.1

variable (d : DiscFaceChart
  (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
  (μL := ordinaryFaceMaslov G φ s c.2.1)
  (p₀ := sideChordPoint c.1 c.2.1)
  (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E))
  (c.2.2 : OrdinaryFaceFibre G φ P s c.1 c.2.1) (4 : ℝ≥0∞))

/-- The actual old reader's unframed value displacement on the literal
canonical scalar-cut overlap or derivative support. Use the same f, hq,
opposite-edge identity, and reader certificate as in the retained V6
packet. The bound is independent of node, length, reader, and old input. -/
theorem exists_ordinaryMarkedDiscArmReader_cutBand_displacement (f : DiscAutomorphism) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node len : ℝ), Real.log 32 ≤ len →
      let ε := Real.exp (-3 * len)
      let q := ordinaryMarkedDiscArmSource s c f node ε
      ∀ (hq : MapsTo q Floer.closedStrip Floer.closedDisc),
        (∀ x : ℝ, q (x,if side then 0 else 1) = 1) →
        ∀ (cO cD : DiscSpliceScalarCut),
          cO.cutoff = longNeckExteriorCutoff side node ε len →
          cD.cutoff = longNeckInteriorCutoff side node ε len →
          ∀ (R : RealCompactDiscW1p (p := 4) d.planes →L[ℝ] C(Floer.closedDisc,Fibre)),
            ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R →
            ∀ (v : d.source) (z : Point) (hz : z ∈ Floer.closedStrip),
              (z ∈ tsupport (fderiv ℝ cD.cutoff) ∨ (cO.cutoff z ≠ 0 ∧ cD.cutoff z ≠ 0)) →
              ‖R v.val ⟨q z,hq hz⟩ - R v.val markOne‖ ≤
                C * Real.exp (-len / 2) * ‖v‖ := by
  obtain ⟨L,hL,hLip⟩ := oldDiscInverse_closedDisc_displacement f
  obtain ⟨C,hC,hMorrey⟩ := exists_ordinaryMarkedDiscArmReader_marked_displacement_on_old_slice d
  refine ⟨C * Real.sqrt (4 * L),mul_nonneg hC (Real.sqrt_nonneg _),?_⟩
  intro node len hLen
  dsimp only
  intro hq hOpp cO cD hO hD R hR v z hz hAct
  let ε := Real.exp (-3 * len)
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let m := ((fibreDisc c.2.2).mark : ℂ)
  let g := discCoordinate side node ε z
  have hε : 0 < ε := Real.exp_pos _
  have hlen : 0 < len :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 32)).trans_le hLen
  have hBand := oldDiscCut_overlap_or_tsupport_fderiv_band side node ε len hε hlen cO cD hO hD hAct
  have hDisc : ‖g - 1‖ ≤ 4 * Real.exp (-len) :=
    oldDiscCut_discCoordinate_displacement_of_band side node len hLen hz hBand.1
  have hm : ‖m‖ = 1 := by
    simpa only [m,discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc c.2.2).mark.property
  have hmDisc : m ∈ Floer.closedDisc := by
    rw [Floer.closedDisc,mem_closedBall_zero_iff,hm]
  have hgDisc : m * g ∈ Floer.closedDisc := by
    rw [Floer.closedDisc,mem_closedBall_zero_iff,norm_mul,hm,one_mul]
    exact discCoordinate_norm_le_one side node hε hz
  have hMark : f.invFun m = 1 := by
    simpa only [m,ordinaryMarkedDiscArmSource,discCoordinate_opposite_edge,mul_one] using hOpp 0
  have hRot : ‖m * g - m‖ = ‖g - 1‖ := by
    rw [← show m * (g - 1) = m * g - m by ring,norm_mul,hm,one_mul]
  have hqD : ‖q z - 1‖ ≤ (4 * L) * Real.exp (-len) := calc
    ‖q z - 1‖ = ‖f.invFun (m * g) - f.invFun m‖ := by
      change ‖f.invFun (m * g) - 1‖ = ‖f.invFun (m * g) - f.invFun m‖
      rw [hMark]
    _ ≤ L * ‖m * g - m‖ := hLip m hmDisc (m * g) hgDisc
    _ = L * ‖g - 1‖ := by rw [hRot]
    _ ≤ L * (4 * Real.exp (-len)) := mul_le_mul_of_nonneg_left hDisc hL
    _ = (4 * L) * Real.exp (-len) := by ring
  have hRoot : Real.sqrt ‖q z - 1‖ ≤ Real.sqrt (4 * L) * Real.exp (-len / 2) := calc
    _ ≤ Real.sqrt ((4 * L) * Real.exp (-len)) := Real.sqrt_le_sqrt hqD
    _ = Real.sqrt (4 * L) * Real.exp (-len / 2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * L),← Real.exp_half]
  have hOld := hMorrey R hR v ⟨q z,hq hz⟩
  change ‖R v.val ⟨q z,hq hz⟩ - R v.val markOne‖ ≤ C * Real.sqrt ‖q z - 1‖ * ‖v‖ at hOld
  refine hOld.trans ?_
  calc
    _ ≤ C * (Real.sqrt (4 * L) * Real.exp (-len / 2)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hC) (norm_nonneg _)
    _ = (C * Real.sqrt (4 * L)) * Real.exp (-len / 2) * ‖v‖ := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_cutBand_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_cutBand_displacement
