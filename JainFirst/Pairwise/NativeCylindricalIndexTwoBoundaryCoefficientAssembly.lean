module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCompactifiedTube
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOffset
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-! Finite three-region coefficient construction for the original
cylindrical splice. Overlap occurs only in the genuine buffered plateaux;
a coefficient is never evaluated on the physical strip outside its
validity region. This is separate from inversion of the centre derivative. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Floer
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (Icc (-(7/4) : ℝ) (7/4)) Width

/-- The transition of this left selector is entirely on the literal
left tube, but inside the common Darboux buffer. -/
def leftCoefficientWeight (s : ℝ) : ℝ := pregluingCutoff (4*(s+3/2))

/-- Symmetric transition inside the literal right tube. -/
def rightCoefficientWeight (s : ℝ) : ℝ := leftCoefficientWeight (-s)

def middleCoefficientWeight (s : ℝ) : ℝ := 1-leftCoefficientWeight s-rightCoefficientWeight s

theorem contDiff_leftCoefficientWeight : ContDiff ℝ ∞ leftCoefficientWeight :=
  contDiff_pregluingCutoff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem contDiff_rightCoefficientWeight : ContDiff ℝ ∞ rightCoefficientWeight :=
  contDiff_leftCoefficientWeight.comp contDiff_id.neg

theorem leftCoefficientWeight_active {s : ℝ} (h : leftCoefficientWeight s ≠ 0) :
    s < -(5/4) := by
  by_contra hn
  exact h (pregluingCutoff_of_one_le (by linarith [le_of_not_gt hn]))

theorem rightCoefficientWeight_active {s : ℝ} (h : rightCoefficientWeight s ≠ 0) :
    5/4 < s := by
  have h' := leftCoefficientWeight_active (s := -s) h
  linarith

theorem middleCoefficientWeight_active {s : ℝ} (h : middleCoefficientWeight s ≠ 0) :
    s ∈ Ioo (-(7/4) : ℝ) (7/4) := by
  constructor
  · by_contra hn
    have hl : leftCoefficientWeight s = 1 :=
      pregluingCutoff_of_le_neg_one (by linarith [le_of_not_gt hn])
    have hr : rightCoefficientWeight s = 0 :=
      pregluingCutoff_of_one_le (by linarith [le_of_not_gt hn])
    exact h (by simp [middleCoefficientWeight,hl,hr])
  · by_contra hn
    have hl : leftCoefficientWeight s = 0 :=
      pregluingCutoff_of_one_le (by linarith [le_of_not_gt hn])
    have hr : rightCoefficientWeight s = 1 :=
      pregluingCutoff_of_le_neg_one (by linarith [le_of_not_gt hn])
    exact h (by simp [middleCoefficientWeight,hl,hr])

/-- The time/longitudinal clipping is used only to make a bounded
extension of the true finite middle jets. The values in the active band
are unchanged; in particular this is not differentiation of a clipped
physical solution. -/
def coefficientBandClip (z : Point) : Point :=
  (max (-(7/4)) (min (7/4) z.1),chordParameter z.2)

theorem coefficientBandClip_mem (z : Point) : coefficientBandClip z ∈ Band := by
  refine ⟨⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,(chordParameter z.2).property⟩

theorem coefficientBandClip_eq {z : Point} (hz : z ∈ Band) : coefficientBandClip z = z := by
  exact Prod.ext (by simp only [coefficientBandClip,min_eq_right hz.1.2,max_eq_right hz.1.1])
    (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.2))

/-- Every actual finite jet read on the compact band gives one global
bounded continuous background that is exact at every active neck point.
Its whole closed range remains in the same coefficient domain. -/
theorem exists_exactMiddleCoefficientBackground
    {Z : Type} [NormedAddCommGroup Z] (f : Point → Z) (U : Set Z)
    (hf : ContinuousOn f Band) (hU : MapsTo f Band U) :
    ∃ b : Point →ᵇ Z, b ∈ boundedCompositionDomain U ∧ EqOn b f Band ∧
      ∀ z, b z = f (coefficientBandClip z) := by
  let K : Set Z := f '' Band
  have hc : Continuous coefficientBandClip :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hf
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let g : Point → Z := f ∘ coefficientBandClip
  have hg : Continuous g := hf.comp_continuous hc coefficientBandClip_mem
  let b := BoundedContinuousFunction.ofNormedAddCommGroup g hg C
    (fun z ↦ hC (g z) ⟨coefficientBandClip z,coefficientBandClip_mem z,rfl⟩)
  refine ⟨b,?_,fun z hz ↦ congrArg f (coefficientBandClip_eq hz),fun _ ↦ rfl⟩
  apply (closure_minimal (s := range b) (t := K) ?_ hK.isClosed).trans
    (image_subset_iff.mpr hU)
  rintro z ⟨q,rfl⟩
  exact ⟨coefficientBandClip q,coefficientBandClip_mem q,rfl⟩

section Stitch

variable {X Z Y E W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "Feature" => (ℝ × ℝ) × X × Z × Y

/-- Actual coefficients are read in a product of the three exact finite
backgrounds, with both smooth physical longitudinal weights retained. -/
def stitchedCoefficientBackground (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y) :
    Point →ᵇ Feature := by
  let f (z : Point) : Feature := ((leftCoefficientWeight z.1,rightCoefficientWeight z.1),l z,m z,r z)
  have hf : Continuous f :=
    ((contDiff_leftCoefficientWeight.continuous.comp continuous_fst).prodMk
      (contDiff_rightCoefficientWeight.continuous.comp continuous_fst)).prodMk
      (l.continuous.prodMk (m.continuous.prodMk r.continuous))
  let C := max 1 (max ‖l‖ (max ‖m‖ ‖r‖))
  refine BoundedContinuousFunction.ofNormedAddCommGroup f hf C (fun z ↦ ?_)
  have hL : ‖leftCoefficientWeight z.1‖ ≤ 1 := by
    unfold leftCoefficientWeight
    rw [Real.norm_of_nonneg (pregluingCutoff_nonneg _)]
    exact pregluingCutoff_le_one _
  have hR : ‖rightCoefficientWeight z.1‖ ≤ 1 := by
    unfold rightCoefficientWeight leftCoefficientWeight
    rw [Real.norm_of_nonneg (pregluingCutoff_nonneg _)]
    exact pregluingCutoff_le_one _
  change max (max ‖leftCoefficientWeight z.1‖ ‖rightCoefficientWeight z.1‖)
    (max ‖l z‖ (max ‖m z‖ ‖r z‖)) ≤ C
  exact max_le ((max_le hL hR).trans (le_max_left _ _))
    ((max_le_max (l.norm_coe_le_norm z) (max_le_max (m.norm_coe_le_norm z) (r.norm_coe_le_norm z))).trans
      (le_max_right _ _))

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] [NormedSpace ℝ Y] in
@[simp] theorem stitchedCoefficientBackground_apply
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y) (z : Point) :
    stitchedCoefficientBackground l m r z =
      ((leftCoefficientWeight z.1,rightCoefficientWeight z.1),l z,m z,r z) := by
  simp [stitchedCoefficientBackground]

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] [NormedSpace ℝ Y] in
/-- The active and auxiliary evaluation fields stay in their own exact
open feature domains. No extra closed-range condition must be assumed
on the combined coefficient background. -/
theorem stitchedCoefficientBackground_admissible
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    {U₀ : Set X} {U₁ : Set Z} {U₂ : Set Y}
    (hl : l ∈ boundedCompositionDomain U₀) (hm : m ∈ boundedCompositionDomain U₁)
    (hr : r ∈ boundedCompositionDomain U₂) :
    stitchedCoefficientBackground l m r ∈ boundedCompositionDomain
      ((univ : Set (ℝ × ℝ)) ×ˢ U₀ ×ˢ U₁ ×ˢ U₂) := by
  let K : Set Feature := univ ×ˢ closure (range l) ×ˢ closure (range m) ×ˢ closure (range r)
  apply (closure_minimal (s := range (stitchedCoefficientBackground l m r)) (t := K)
    (by rintro _ ⟨z,rfl⟩; exact ⟨mem_univ _,subset_closure (mem_range_self z),
      subset_closure (mem_range_self z),subset_closure (mem_range_self z)⟩)
    (isClosed_univ.prod (isClosed_closure.prod (isClosed_closure.prod isClosed_closure)))).trans
      (prod_mono le_rfl (prod_mono hl (prod_mono hm hr)))

/-- All three operators are expressed in the common source fibre of the
actual resized tube before the weights are applied. -/
def stitchedCoefficient (L : X × E → W) (M : Z × E → W) (R : Y × E → W)
    (p : Feature × E) : W :=
  let a := p.1.1.1
  let b := p.1.1.2
  a • L (p.1.2.1,p.2) + (1-a-b) • M (p.1.2.2.1,p.2) + b • R (p.1.2.2.2,p.2)

/-- The true partition gives one regular finite coefficient on an open
product, with no piecewise discontinuity on the active overlap. -/
theorem stitchedCoefficient_contDiffOn
    {L : X × E → W} {M : Z × E → W} {R : Y × E → W}
    {U₀ : Set X} {U₁ : Set Z} {U₂ : Set Y} {r : ℝ}
    (hL : ContDiffOn ℝ ∞ L (U₀ ×ˢ ball 0 r))
    (hM : ContDiffOn ℝ ∞ M (U₁ ×ˢ ball 0 r))
    (hR : ContDiffOn ℝ ∞ R (U₂ ×ˢ ball 0 r)) :
    ContDiffOn ℝ ∞ (stitchedCoefficient L M R)
      (((univ : Set (ℝ × ℝ)) ×ˢ U₀ ×ˢ U₁ ×ˢ U₂) ×ˢ ball 0 r) := by
  let a (p : Feature × E) := p.1.1.1
  let b (p : Feature × E) := p.1.1.2
  let pL (p : Feature × E) := (p.1.2.1,p.2)
  let pM (p : Feature × E) := (p.1.2.2.1,p.2)
  let pR (p : Feature × E) := (p.1.2.2.2,p.2)
  have ha : ContDiff ℝ ∞ a := by fun_prop
  have hb : ContDiff ℝ ∞ b := by fun_prop
  have hpl : ContDiff ℝ ∞ pL := by fun_prop
  have hpm : ContDiff ℝ ∞ pM := by fun_prop
  have hpr : ContDiff ℝ ∞ pR := by fun_prop
  change ContDiffOn ℝ ∞ (fun p ↦ a p • L (pL p) + (1-a p-b p) • M (pM p) + b p • R (pR p)) _
  exact (((ha.contDiffOn.smul (hL.comp hpl.contDiffOn (fun p hp ↦ by
    have hp' : p ∈ (((univ : Set (ℝ × ℝ)) ×ˢ U₀ ×ˢ U₁ ×ˢ U₂) ×ˢ ball 0 r) := hp
    exact ⟨hp'.1.2.1,hp'.2⟩))).add
    (((contDiffOn_const.sub ha.contDiffOn).sub hb.contDiffOn).smul
      (hM.comp hpm.contDiffOn (fun p hp ↦ by
        have hp' : p ∈ (((univ : Set (ℝ × ℝ)) ×ˢ U₀ ×ˢ U₁ ×ˢ U₂) ×ˢ ball 0 r) := hp
        exact ⟨hp'.1.2.2.1,hp'.2⟩)))).add
        (hb.contDiffOn.smul (hR.comp hpr.contDiffOn (fun p hp ↦ by
          have hp' : p ∈ (((univ : Set (ℝ × ℝ)) ×ˢ U₀ ×ˢ U₁ ×ˢ U₂) ×ˢ ball 0 r) := hp
          exact ⟨hp'.1.2.2.2,hp'.2⟩))))

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On every overlap the blended value is the exact physical value,
provided each active readout has been identified with that value. There
is no approximation or averaging of two different actual coefficients. -/
theorem stitchedCoefficient_eq_of_active
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    (L : X × E → W) (M : Z × E → W) (R : Y × E → W)
    (z : Point) (v : E) (w : W)
    (hL : leftCoefficientWeight z.1 ≠ 0 → L (l z,v) = w)
    (hM : middleCoefficientWeight z.1 ≠ 0 → M (m z,v) = w)
    (hR : rightCoefficientWeight z.1 ≠ 0 → R (r z,v) = w) :
    stitchedCoefficient L M R (stitchedCoefficientBackground l m r z,v) = w := by
  let a := leftCoefficientWeight z.1
  let b := rightCoefficientWeight z.1
  let c := middleCoefficientWeight z.1
  have ha : a • L (l z,v) = a • w := by
    by_cases h : a = 0
    · simp [h]
    · rw [hL h]
  have hc : c • M (m z,v) = c • w := by
    by_cases h : c = 0
    · simp [h]
    · rw [hM h]
  have hb : b • R (r z,v) = b • w := by
    by_cases h : b = 0
    · simp [h]
    · rw [hR h]
  have ht : a+c+b = 1 := by dsimp [a,b,c,middleCoefficientWeight]; ring
  change a • L (l z,v)+c • M (m z,v)+b • R (r z,v) = w
  rw [ha,hc,hb,← add_smul,← add_smul,ht,one_smul]

/-- The literal left/middle/right readback of the direct physical tube.
At the two seams the middle formula is used (it also agrees there). -/
def literalPiecewiseCoefficient
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    (L : X × E → W) (M : Z × E → W) (R : Y × E → W) (z : Point) (v : E) : W :=
  if z.1 < -1 then L (l z,v) else if 1 < z.1 then R (r z,v) else M (m z,v)

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The two actual displaced overlap equalities suffice for a single
finite smooth readback of the three literal coefficient fields. -/
theorem stitchedCoefficient_eq_literalPiecewise
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    (L : X × E → W) (M : Z × E → W) (R : Y × E → W) (z : Point) (v : E)
    (hLM : z.1 < -1 → z.1 ∈ Ioo (-(7/4) : ℝ) (7/4) → M (m z,v) = L (l z,v))
    (hRM : 1 < z.1 → z.1 ∈ Ioo (-(7/4) : ℝ) (7/4) → M (m z,v) = R (r z,v)) :
    stitchedCoefficient L M R (stitchedCoefficientBackground l m r z,v) =
      literalPiecewiseCoefficient l m r L M R z v := by
  apply stitchedCoefficient_eq_of_active
  · intro h
    have hl := leftCoefficientWeight_active h
    simp only [literalPiecewiseCoefficient,ite_eq_left (show z.1 < -1 by linarith)]
  · intro h
    by_cases hL : z.1 < -1
    · simpa only [literalPiecewiseCoefficient,ite_eq_left hL] using hLM hL (middleCoefficientWeight_active h)
    · by_cases hR : 1 < z.1
      · simpa only [literalPiecewiseCoefficient,ite_eq_right hL,ite_eq_left hR] using hRM hR (middleCoefficientWeight_active h)
      · simp only [literalPiecewiseCoefficient,ite_eq_right hL,ite_eq_right hR]
  · intro h
    have hr := rightCoefficientWeight_active h
    simp only [literalPiecewiseCoefficient,ite_eq_left (show 1 < z.1 by linarith),
      ite_eq_right (show ¬ z.1 < -1 by linarith)]

end Stitch

section ActualInputs

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "TimedJet" => ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))

/-- The locally bounded middle background reads the original timed
finite jets without alteration on every active middle point. Outside,
the evaluation is clipped but the stored first jet is the original jet
at that clipped point (not the derivative of the clipping). -/
theorem exists_actual_middle_timedCoefficientBackground
    (L : Point → X) (R : Point → Y) (ℓ : ℝ)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip)
    (U : Set TimedJet) (hMem : MapsTo (GrowingJets.actualTimedJet L R ℓ) Band U) :
    ∃ b : Point →ᵇ TimedJet,
      b ∈ boundedCompositionDomain U ∧ EqOn b (GrowingJets.actualTimedJet L R ℓ) Band ∧
      ∀ z, b z = GrowingJets.actualTimedJet L R ℓ (coefficientBandClip z) := by
  have hp := contDiffOn_spatialSpliceMiddleFeature L R ℓ hL hR
  have hClosed : UniqueDiffOn ℝ closedStrip := by
    have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext fun z ↦ by simp
    rw [he]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hd := hp.continuousOn_fderivWithin hClosed (by simp)
  exact exists_exactMiddleCoefficientBackground _ U
    ((continuous_snd.continuousOn.prodMk (hp.continuousOn.prodMk hd)).mono (fun z hz ↦ hz.2)) hMem

/-- Translating the exact original finite readout does not change the
closed feature domain or choose a new background. -/
def shiftedCoefficientBackground (l : Point →ᵇ X) (a : ℝ) : Point →ᵇ X :=
  l.compContinuous ⟨fun z ↦ z+(a,0),continuous_id.add continuous_const⟩

omit [NormedSpace ℝ X] in
@[simp] theorem shiftedCoefficientBackground_apply
    (l : Point →ᵇ X) (a : ℝ) (z : Point) :
    shiftedCoefficientBackground l a z = l (z+(a,0)) := by
  simp [shiftedCoefficientBackground]

omit [NormedSpace ℝ X] in
theorem shiftedCoefficientBackground_admissible
    (l : Point →ᵇ X) (a : ℝ) {U : Set X} (h : l ∈ boundedCompositionDomain U) :
    shiftedCoefficientBackground l a ∈ boundedCompositionDomain U := by
  apply (closure_mono ?_).trans h
  rintro _ ⟨z,rfl⟩
  exact mem_range_self (f := l) (z+(a,0))

/-- Constant eL/eR is the actual alignment of the original component
source frame. Principal and residual are both read in that same frame. -/
def exteriorPrincipal (e : E ≃L[ℝ] E) (G : X × E → E →L[ℝ] E)
    (p : X × E) : E →L[ℝ] E := e.symm.toContinuousLinearMap.comp
  ((G (p.1,e p.2)).comp e.toContinuousLinearMap)

def exteriorZeroth (e : E ≃L[ℝ] E) (F : X × E → E) (p : X × E) : E :=
  e.symm (F (p.1,e p.2))

theorem exteriorCoefficients_contDiffOn
    (e : E ≃L[ℝ] E) (G : X × E → E →L[ℝ] E) (F : X × E → E)
    {U : Set X} {r r₀ : ℝ} (hRadius : MapsTo e (ball 0 r) (ball 0 r₀))
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r₀)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r₀)) :
    ContDiffOn ℝ ∞ (exteriorPrincipal e G) (U ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ (exteriorZeroth e F) (U ×ˢ ball 0 r) := by
  let p (x : X × E) := (x.1,e x.2)
  have hp : ContDiff ℝ ∞ p := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hMap : MapsTo p (U ×ˢ ball 0 r) (U ×ˢ ball 0 r₀) :=
    fun _ h ↦ ⟨h.1,hRadius h.2⟩
  exact ⟨contDiffOn_const.clm_comp ((hG.comp hp.contDiffOn hMap).clm_comp contDiffOn_const),
    e.symm.contDiff.contDiffOn.comp (hF.comp hp.contDiffOn hMap) (mapsTo_univ _ _)⟩

end ActualInputs

section OffsetReadback

variable {X Z Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Window" => Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1)
local instance offsetExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] [NormedSpace ℝ Y] in
/-- The offset of the physical preglue, assembled before constructing
the affine section, is exactly the weighted value of the literal
piecewise zeroth coefficient. The actual component zeros handle both
exteriors, and the shared chart formula handles the two seams. -/
theorem literalPiecewiseCentreOffset_readback
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    (F₀ : X × E → E) (F₁ : Z × E → E) (F₂ : Y × E → E)
    (δ : ℝ) (offset : StripLp (E := E) 4)
    (hLeft : ∀ z ∈ openStrip, z.1 < -1 → F₀ (l z,0) = 0)
    (hRight : ∀ z ∈ openStrip, 1 < z.1 → F₂ (r z,0) = 0)
    (hMiddle : ∀ᵐ z ∂ν, z ∈ Window → offset z = Real.exp (δ*|z.1|) • F₁ (m z,0))
    (hOut : ∀ᵐ z ∂ν, z ∉ Window → offset z = 0) :
    (offset : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ*|z.1|) • literalPiecewiseCoefficient l m r F₀ F₁ F₂ z 0 := by
  filter_upwards [hMiddle,hOut,openStrip_ae] with z hM hO hz
  by_cases hl : z.1 < -1
  · have hNot : z ∉ Window := fun h ↦ not_le_of_gt hl h.1.1
    rw [hO hNot,literalPiecewiseCoefficient,ite_eq_left hl,hLeft z hz hl,smul_zero]
  · by_cases hr : 1 < z.1
    · have hNot : z ∉ Window := fun h ↦ not_le_of_gt hr h.1.2
      rw [hO hNot,literalPiecewiseCoefficient,ite_eq_right hl,ite_eq_left hr,hRight z hz hr,smul_zero]
    · rw [literalPiecewiseCoefficient,ite_eq_right hl,ite_eq_right hr]
      exact hM ⟨⟨le_of_not_gt hl,le_of_not_gt hr⟩,hz⟩

end OffsetReadback

section CompletedEquation

variable {X Z Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Feature" => (ℝ × ℝ) × X × Z × Y
open JainFirst.Native.StripAnalysis

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Dom" => StripW1p δ planes 4
local notation "Target" => StripLp (E := E) 4
local instance sectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The stitched coefficient fields plug into the checked-in affine
normal form (the centre is the preglue, not a solution). The hypotheses
are precise pointwise readbacks of the physical G/F pair in their actual
regions; positivity of each patch weight discharges exactly that region
constraint. The output reads the true first jets at every completed state. -/
theorem exists_stitched_spatialOffsetSection
    (S : SpatialStripTube I (M := M) δ planes)
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    {U₀ : Set X} {U₁ : Set Z} {U₂ : Set Y}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hl : l ∈ boundedCompositionDomain U₀) (hm : m ∈ boundedCompositionDomain U₁)
    (hr : r ∈ boundedCompositionDomain U₂)
    (G₀ : X × E → Endo) (G₁ : Z × E → Endo) (G₂ : Y × E → Endo)
    (F₀ : X × E → E) (F₁ : Z × E → E) (F₂ : Y × E → E)
    (h₀ : ContDiffOn ℝ ∞ G₀ (U₀ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₀ (U₀ ×ˢ ball 0 S.radius))
    (h₁ : ContDiffOn ℝ ∞ G₁ (U₁ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₁ (U₁ ×ˢ ball 0 S.radius))
    (h₂ : ContDiffOn ℝ ∞ G₂ (U₂ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₂ (U₂ ×ˢ ball 0 S.radius))
    (G : Point × E → Endo) (F : Point × E → E)
    (hRead₀ : ∀ z ∈ openStrip, z.1 < -(5/4) → ∀ v ∈ ball (0 : E) S.radius,
      G₀ (l z,v) = G (z,v) ∧ F₀ (l z,v) = F (z,v))
    (hRead₁ : ∀ z ∈ openStrip, z.1 ∈ Ioo (-(7/4) : ℝ) (7/4) → ∀ v ∈ ball (0 : E) S.radius,
      G₁ (m z,v) = G (z,v) ∧ F₁ (m z,v) = F (z,v))
    (hRead₂ : ∀ z ∈ openStrip, 5/4 < z.1 → ∀ v ∈ ball (0 : E) S.radius,
      G₂ (r z,v) = G (z,v) ∧ F₂ (r z,v) = F (z,v))
    (offset : Target) (hOffset : (offset : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (z,0)) :
    ∃ B : Dom → Target, ∃ D : Dom →L[ℝ] Target,
      B 0 = offset ∧ ContDiffOn ℝ ∞ B S.region ∧ HasFDerivAt B D 0 ∧
      (∀ b : Dom, D b =ᵐ[ν] fun z ↦ (b.val z).2.1 + G (z,0) (b.val z).2.2 +
        fderiv ℝ (fun x : E ↦ F (z,x)) 0 (b.val z).1) ∧
      (∀ b ∈ S.region, B b =ᵐ[ν] fun z ↦ (b.val z).2.1 +
        G (z,S.fullBoundedValue b z) (b.val z).2.2 +
          Real.exp (δ*|z.1|) • F (z,S.fullBoundedValue b z)) ∧
      ∃ A : Lp (Jet →L[ℝ] E) ∞ ν, D = stripJetOperator δ planes 4 A ∧
        ∀ᵐ z ∂ν, ∀ j : Jet, A z j = j.2.1 + G (z,0) j.2.2 +
          fderiv ℝ (fun x : E ↦ F (z,x)) 0 j.1 := by
  let β := stitchedCoefficientBackground l m r
  let U : Set Feature := univ ×ˢ U₀ ×ˢ U₁ ×ˢ U₂
  let g := stitchedCoefficient G₀ G₁ G₂
  let f := stitchedCoefficient F₀ F₁ F₂
  have hU : IsOpen U := isOpen_univ.prod (hU₀.prod (hU₁.prod hU₂))
  have hβ : β ∈ boundedCompositionDomain U := stitchedCoefficientBackground_admissible l m r hl hm hr
  have hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 S.radius) := stitchedCoefficient_contDiffOn h₀.1 h₁.1 h₂.1
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 S.radius) := stitchedCoefficient_contDiffOn h₀.2 h₁.2 h₂.2
  have hRead (z : Point) (hz : z ∈ openStrip) (v : E) (hv : v ∈ ball 0 S.radius) :
      g (β z,v) = G (z,v) ∧ f (β z,v) = F (z,v) := by
    have hl' (h : leftCoefficientWeight z.1 ≠ 0) := hRead₀ z hz (leftCoefficientWeight_active h) v hv
    have hm' (h : middleCoefficientWeight z.1 ≠ 0) := hRead₁ z hz (middleCoefficientWeight_active h) v hv
    have hr' (h : rightCoefficientWeight z.1 ≠ 0) := hRead₂ z hz (rightCoefficientWeight_active h) v hv
    exact ⟨stitchedCoefficient_eq_of_active l m r G₀ G₁ G₂ z v _
      (fun h ↦ (hl' h).1) (fun h ↦ (hm' h).1) (fun h ↦ (hr' h).1),
      stitchedCoefficient_eq_of_active l m r F₀ F₁ F₂ z v _
      (fun h ↦ (hl' h).2) (fun h ↦ (hm' h).2) (fun h ↦ (hr' h).2)⟩
  have he : (offset : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • f (β z,0) := by
    filter_upwards [hOffset,openStrip_ae] with z hE hz
    rw [hE,(hRead z hz 0 (mem_ball_self S.radius_pos)).2]
  refine ⟨S.spatialOffsetSection β U hU g f hg hf offset,
    S.spatialLinearization β U hU g f hg hf,
    S.spatialOffsetSection_zero β U hU g f hg hf offset,?_,
    S.spatialOffsetSection_hasFDerivAt_zero β U hU g f hg hf offset hβ,?_,?_,?_⟩
  · exact (contDiffOn_const (c := offset)).add (S.spatialSection_smooth β U hU g f hg hf hβ)
  · intro b
    filter_upwards [S.spatialLinearization_ae β U hU g f hg hf hβ b,openStrip_ae] with z hD hz
    have hNear : (fun x : E ↦ f (β z,x)) =ᶠ[𝓝 0] (fun x : E ↦ F (z,x)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)] with x hx
      exact (hRead z hz x hx).2
    rw [hD,(hRead z hz 0 (mem_ball_self S.radius_pos)).1,hNear.fderiv_eq]
  · intro b hb
    filter_upwards [S.spatialOffsetSection_ae β U hU g f hg hf offset he hβ b hb,openStrip_ae] with z hEq hz
    have hv : S.fullBoundedValue b z ∈ ball 0 S.radius := by
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hb _
    rw [hEq,(hRead z hz _ hv).1,(hRead z hz _ hv).2]
  · refine ⟨S.spatialCentreJetCoefficient β U hU g f hg hf,
      S.spatialLinearization_eq_centreJetOperator β U hU g f hg hf,?_⟩
    filter_upwards [S.spatialCentreJetCoefficient_ae β U hU g f hg hf hβ,openStrip_ae]
      with z hA hz j
    have hNear : (fun x : E ↦ f (β z,x)) =ᶠ[𝓝 0] (fun x : E ↦ F (z,x)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)] with x hx
      exact (hRead z hz x hx).2
    rw [hA,(hRead z hz 0 (mem_ball_self S.radius_pos)).1,hNear.fderiv_eq]

/-- Specialization of the affine-section construction to the literal
three formulas. Only the two true buffered geometric overlap equalities
and the exact centre offset are required, not a second candidate global
coefficient field. -/
theorem exists_literalPiecewise_spatialOffsetSection
    (S : SpatialStripTube I (M := M) δ planes)
    (l : Point →ᵇ X) (m : Point →ᵇ Z) (r : Point →ᵇ Y)
    {U₀ : Set X} {U₁ : Set Z} {U₂ : Set Y}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hl : l ∈ boundedCompositionDomain U₀) (hm : m ∈ boundedCompositionDomain U₁)
    (hr : r ∈ boundedCompositionDomain U₂)
    (G₀ : X × E → Endo) (G₁ : Z × E → Endo) (G₂ : Y × E → Endo)
    (F₀ : X × E → E) (F₁ : Z × E → E) (F₂ : Y × E → E)
    (h₀ : ContDiffOn ℝ ∞ G₀ (U₀ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₀ (U₀ ×ˢ ball 0 S.radius))
    (h₁ : ContDiffOn ℝ ∞ G₁ (U₁ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₁ (U₁ ×ˢ ball 0 S.radius))
    (h₂ : ContDiffOn ℝ ∞ G₂ (U₂ ×ˢ ball 0 S.radius) ∧
      ContDiffOn ℝ ∞ F₂ (U₂ ×ˢ ball 0 S.radius))
    (hLM : ∀ z ∈ openStrip, z.1 < -1 → z.1 ∈ Ioo (-(7/4) : ℝ) (7/4) →
      ∀ v ∈ ball (0 : E) S.radius, G₁ (m z,v) = G₀ (l z,v) ∧ F₁ (m z,v) = F₀ (l z,v))
    (hRM : ∀ z ∈ openStrip, 1 < z.1 → z.1 ∈ Ioo (-(7/4) : ℝ) (7/4) →
      ∀ v ∈ ball (0 : E) S.radius, G₁ (m z,v) = G₂ (r z,v) ∧ F₁ (m z,v) = F₂ (r z,v))
    (offset : Target)
    (hOffset : (offset : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ*|z.1|) • literalPiecewiseCoefficient l m r F₀ F₁ F₂ z 0) :
    ∃ B : Dom → Target, ∃ D : Dom →L[ℝ] Target,
      B 0 = offset ∧ ContDiffOn ℝ ∞ B S.region ∧ HasFDerivAt B D 0 ∧
      (∀ b : Dom, D b =ᵐ[ν] fun z ↦ (b.val z).2.1 +
        literalPiecewiseCoefficient l m r G₀ G₁ G₂ z 0 (b.val z).2.2 +
        fderiv ℝ (fun x : E ↦ literalPiecewiseCoefficient l m r F₀ F₁ F₂ z x) 0 (b.val z).1) ∧
      (∀ b ∈ S.region, B b =ᵐ[ν] fun z ↦ (b.val z).2.1 +
        literalPiecewiseCoefficient l m r G₀ G₁ G₂ z (S.fullBoundedValue b z) (b.val z).2.2 +
        Real.exp (δ*|z.1|) • literalPiecewiseCoefficient l m r F₀ F₁ F₂ z (S.fullBoundedValue b z)) ∧
      ∃ A : Lp (Jet →L[ℝ] E) ∞ ν, D = stripJetOperator δ planes 4 A ∧
        ∀ᵐ z ∂ν, ∀ j : Jet, A z j = j.2.1 +
          literalPiecewiseCoefficient l m r G₀ G₁ G₂ z 0 j.2.2 +
          fderiv ℝ (fun x : E ↦ literalPiecewiseCoefficient l m r F₀ F₁ F₂ z x) 0 j.1 := by
  let G (q : Point × E) := literalPiecewiseCoefficient l m r G₀ G₁ G₂ q.1 q.2
  let F (q : Point × E) := literalPiecewiseCoefficient l m r F₀ F₁ F₂ q.1 q.2
  apply exists_stitched_spatialOffsetSection S l m r hU₀ hU₁ hU₂ hl hm hr G₀ G₁ G₂ F₀ F₁ F₂
    h₀ h₁ h₂ G F _ _ _ offset hOffset
  · intro z _ hz v _
    have h : z.1 < -1 := by linarith
    simp only [G,F,literalPiecewiseCoefficient,ite_eq_left h, and_self]
  · intro z hz hb v hv
    by_cases hL : z.1 < -1
    · simpa only [G,F,literalPiecewiseCoefficient,ite_eq_left hL] using hLM z hz hL hb v hv
    · by_cases hR : 1 < z.1
      · simpa only [G,F,literalPiecewiseCoefficient,ite_eq_right hL,ite_eq_left hR] using hRM z hz hR hb v hv
      · simp only [G,F,literalPiecewiseCoefficient,ite_eq_right hL,ite_eq_right hR,and_self]
  · intro z _ hz v _
    have h : 1 < z.1 := by linarith
    have hn : ¬ z.1 < -1 := by linarith
    simp only [G,F,literalPiecewiseCoefficient,ite_eq_right hn,ite_eq_left h,and_self]

end CompletedEquation

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_exactMiddleCoefficientBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_exactMiddleCoefficientBackground

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_actual_middle_timedCoefficientBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_actual_middle_timedCoefficientBackground

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalPiecewiseCentreOffset_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalPiecewiseCentreOffset_readback

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_stitched_spatialOffsetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_stitched_spatialOffsetSection

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_literalPiecewise_spatialOffsetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_literalPiecewise_spatialOffsetSection
