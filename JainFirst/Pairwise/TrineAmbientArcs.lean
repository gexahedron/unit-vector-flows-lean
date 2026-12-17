module

public import JainFirst.Pairwise.TrineAmbientBoundary
public import JainFirst.Pairwise.BalancedNativeNormalProduct

@[expose] public section

/-! The two previously constructed native six-dimensional strips, composed
with actual sphere charts. These are concrete compactified ambient maps with
proved smoothness and geometric boundary conditions. Transport of Floer data
is a separate step, not a hypothesis hidden in these constructions. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The entire common-circle lift is a smooth map into the actual coordinate domain. -/
theorem contMDiff_axisPoint : ContMDiff 𝓘(ℝ, ℝ) IS ∞ axisPoint := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  change ContMDiff 𝓘(ℝ, ℝ) IS ∞ (fun q : ℝ ↦ ((q,0),((0,0),(0,0))))
  exact (show ContDiff ℝ ∞ (fun q : ℝ ↦ (((q,0),((0,0),(0,0))) : Space)) from by fun_prop).contMDiff

/-- The positive coordinate compactification lies in the closed positive half-turn. -/
theorem positiveCompactifiedAngle_mem (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (positiveCompactifiedMap ε hε z).1 ∈ Icc 0 Real.pi := by
  rcases z with ⟨s,t⟩
  obtain ⟨r,rfl⟩ := stripParameterHomeomorph.surjective s
  induction r using EReal.rec with
  | bot => simp only [stripParameterHomeomorph_bot, positiveCompactifiedMap_start]
           exact ⟨le_rfl, Real.pi_pos.le⟩
  | coe r => simp only [stripParameterHomeomorph_coe, positiveCompactifiedMap_finite]
             exact ⟨(positiveGradientAngle_range ε r).1.le, (positiveGradientAngle_range ε r).2.le⟩
  | top => simp only [stripParameterHomeomorph_top, positiveCompactifiedMap_finish]
           exact ⟨Real.pi_pos.le, le_rfl⟩

/-- The negative coordinate compactification lies in the closed negative half-turn. -/
theorem negativeCompactifiedAngle_mem (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (negativeCompactifiedMap ε hε z).1 ∈ Icc (-Real.pi) 0 := by
  rcases z with ⟨s,t⟩
  obtain ⟨r,rfl⟩ := stripParameterHomeomorph.surjective s
  induction r using EReal.rec with
  | bot => simp only [stripParameterHomeomorph_bot, negativeCompactifiedMap_start]
           exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  | coe r => simp only [stripParameterHomeomorph_coe, negativeCompactifiedMap_finite]
             exact ⟨neg_le_neg (positiveGradientAngle_range ε r).2.le,
               neg_nonpos.mpr (positiveGradientAngle_range ε r).1.le⟩
  | top => simp only [stripParameterHomeomorph_top, negativeCompactifiedMap_finish]
           exact ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- The actual positive compactified map in the coordinate chart source. -/
def positiveDomainArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval, ambientDomain) :=
  ⟨fun z ↦ axisPoint (positiveCompactifiedMap ε hε z).1,
    contMDiff_axisPoint.continuous.comp (positiveCompactifiedMap ε hε).continuous.fst⟩

/-- The actual negative compactified map in the coordinate chart source. -/
def negativeDomainArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval, ambientDomain) :=
  ⟨fun z ↦ axisPoint (negativeCompactifiedMap ε hε z).1,
    contMDiff_axisPoint.continuous.comp (negativeCompactifiedMap ε hε).continuous.fst⟩

/-- This coordinate lift is exactly the map of the previously checked native Floer strip. -/
theorem positiveDomainArc_eq_fullStrip (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (positiveDomainArc ε hε z : Space) = (positiveFullStrip ε hε).map z := by
  rw [positiveFullStrip_map]
  change (((positiveCompactifiedMap ε hε z).1,0),((0,0),(0,0))) = _
  exact Prod.ext (Prod.ext rfl (positiveCompactifiedMap_snd ε hε z.1 z.2).symm) rfl

/-- The same exact identification for the negative native Floer strip. -/
theorem negativeDomainArc_eq_fullStrip (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (negativeDomainArc ε hε z : Space) = (negativeFullStrip ε hε).map z := by
  rw [negativeFullStrip_map]
  change (((negativeCompactifiedMap ε hε z).1,0),((0,0),(0,0))) = _
  exact Prod.ext (Prod.ext rfl (negativeCompactifiedMap_snd ε hε z.1 z.2).symm) rfl

theorem positiveDomainArc_in_chart (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) : positiveDomainArc ε hε z ∈ positiveChart.source :=
  axisPoint_mem_positiveChart (positiveCompactifiedAngle_mem ε hε z)

theorem negativeDomainArc_in_chart (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) : negativeDomainArc ε hε z ∈ negativeChart.source :=
  axisPoint_mem_negativeChart (negativeCompactifiedAngle_mem ε hε z)

/-- Positive compactified arc in the actual native product of round spheres. -/
def positiveAmbientArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval, TrineProduct) :=
  ⟨fun z ↦ ambientMap (positiveDomainArc ε hε z),
    contMDiff_ambientMap.continuous.comp (positiveDomainArc ε hε).continuous⟩

/-- Negative compactified arc in the same actual ambient product. -/
def negativeAmbientArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval, TrineProduct) :=
  ⟨fun z ↦ ambientMap (negativeDomainArc ε hε z),
    contMDiff_ambientMap.continuous.comp (negativeDomainArc ε hε).continuous⟩

@[simp] theorem positiveAmbientArc_finite (ε : ℝ) (hε : 0<ε) (s : ℝ) (t : ChordInterval) :
    positiveAmbientArc ε hε (stripParameter s,t) = ambientMap (axisPoint (positiveGradientAngle ε s)) := by
  change ambientMap (axisPoint (positiveCompactifiedMap ε hε (stripParameter s,t)).1) = _
  rw [positiveCompactifiedMap_finite]

@[simp] theorem negativeAmbientArc_finite (ε : ℝ) (hε : 0<ε) (s : ℝ) (t : ChordInterval) :
    negativeAmbientArc ε hε (stripParameter s,t) = ambientMap (axisPoint (negativeGradientAngle ε s)) := by
  change ambientMap (axisPoint (negativeCompactifiedMap ε hε (stripParameter s,t)).1) = _
  rw [negativeCompactifiedMap_finite]

@[simp] theorem positiveAmbientArc_start (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    positiveAmbientArc ε hε (chordStart,t) = ambientMap (axisPoint 0) := by
  change ambientMap (axisPoint (positiveCompactifiedMap ε hε (chordStart,t)).1) = _
  rw [positiveCompactifiedMap_start]

@[simp] theorem negativeAmbientArc_start (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    negativeAmbientArc ε hε (chordStart,t) = ambientMap (axisPoint 0) := by
  change ambientMap (axisPoint (negativeCompactifiedMap ε hε (chordStart,t)).1) = _
  rw [negativeCompactifiedMap_start]

@[simp] theorem positiveAmbientArc_finish (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    positiveAmbientArc ε hε (chordFinish,t) = ambientMap (axisPoint Real.pi) := by
  change ambientMap (axisPoint (positiveCompactifiedMap ε hε (chordFinish,t)).1) = _
  rw [positiveCompactifiedMap_finish]

@[simp] theorem negativeAmbientArc_finish (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    negativeAmbientArc ε hε (chordFinish,t) = ambientMap (axisPoint (-Real.pi)) := by
  change ambientMap (axisPoint (negativeCompactifiedMap ε hε (chordFinish,t)).1) = _
  rw [negativeCompactifiedMap_finish]

/-- Both compactified arcs satisfy both actual geometric boundary equations. -/
theorem positiveAmbientArc_boundaries (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    trineMoment (positiveAmbientArc ε hε z) = 0 ∧
      (((positiveAmbientArc ε hε z).1 : Vec3) 2=0 ∧
        ((positiveAmbientArc ε hε z).2.1 : Vec3) 2=0 ∧
        ((positiveAmbientArc ε hε z).2.2 : Vec3) 2=0) :=
  axisPoint_boundaries _

theorem negativeAmbientArc_boundaries (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    trineMoment (negativeAmbientArc ε hε z) = 0 ∧
      (((negativeAmbientArc ε hε z).1 : Vec3) 2=0 ∧
        ((negativeAmbientArc ε hε z).2.1 : Vec3) 2=0 ∧
        ((negativeAmbientArc ε hε z).2.2 : Vec3) 2=0) :=
  axisPoint_boundaries _

/-- The finite positive map is smooth in the native sphere manifold, including
all points of the closed strip. -/
theorem positiveAmbientArc_smooth (ε : ℝ) (hε : 0<ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (positiveAmbientArc ε hε)) closedStrip := by
  have he : stripMap (positiveAmbientArc ε hε) =
      (fun z : ℝ × ℝ ↦ ambientMap (axisPoint (positiveGradientAngle ε z.1))) := by
    funext z
    exact positiveAmbientArc_finite ε hε z.1 (chordParameter z.2)
  rw [he]
  exact (contMDiff_ambientMap.comp (contMDiff_axisPoint.comp
    ((contDiff_positiveGradientAngle ε).comp contDiff_fst).contMDiff)).contMDiffOn

/-- The negative arc has the same native smoothness property. -/
theorem negativeAmbientArc_smooth (ε : ℝ) (hε : 0<ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (negativeAmbientArc ε hε)) closedStrip := by
  have he : stripMap (negativeAmbientArc ε hε) =
      (fun z : ℝ × ℝ ↦ ambientMap (axisPoint (negativeGradientAngle ε z.1))) := by
    funext z
    exact negativeAmbientArc_finite ε hε z.1 (chordParameter z.2)
  rw [he]
  exact (contMDiff_ambientMap.comp (contMDiff_axisPoint.comp
    (((contDiff_positiveGradientAngle ε).neg).comp contDiff_fst).contMDiff)).contMDiffOn

/-- The actual sphere common-circle parametrization has period one turn. -/
theorem ambientMap_axis_periodic (q : ℝ) :
    ambientMap (axisPoint (q+2*Real.pi)) = ambientMap (axisPoint q) := by
  apply Prod.ext
  · apply (anglePoint_eq_iff _ _).mpr
    constructor
    · rfl
    · apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      simp [firstAngle, coordinates_apply, axisPoint]
  · apply Prod.ext
    · apply (anglePoint_eq_iff _ _).mpr
      constructor
      · rfl
      · apply Circle.exp_eq_exp.mpr
        refine ⟨1, ?_⟩
        simp [secondAngle, coordinates_apply, axisPoint]
        ring
    · apply (anglePoint_eq_iff _ _).mpr
      constructor
      · rfl
      · apply Circle.exp_eq_exp.mpr
        refine ⟨1, ?_⟩
        simp [thirdAngle, coordinates_apply, axisPoint]
        ring

/-- The two real lifted input angles are the same actual ambient endpoint. -/
theorem ambientMap_axis_pi_eq_neg_pi :
    ambientMap (axisPoint Real.pi) = ambientMap (axisPoint (-Real.pi)) := by
  convert ambientMap_axis_periodic (-Real.pi) using 1; congr 2; ring

/-- The common input and output are distinct actual sphere points. -/
theorem ambientMap_axis_pi_ne_zero :
    ambientMap (axisPoint Real.pi) ≠ ambientMap (axisPoint 0) := by
  intro h
  have hp := axisPoint_mem_positiveChart (q := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
  have hz := axisPoint_mem_positiveChart (q := 0) ⟨le_rfl, Real.pi_pos.le⟩
  have hchart : positiveChart (axisPoint Real.pi) = positiveChart (axisPoint 0) := by
    simpa only [positiveChart, branchChart_apply] using h
  have he := positiveChart.injOn hp hz hchart
  exact Real.pi_ne_zero (congrArg (fun x : ambientDomain ↦ x.val.1.1) he)

/-- Both ambient arcs have exactly the same two endpoints. -/
theorem ambientArcs_same_ends (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    positiveAmbientArc ε hε (chordStart,t) = negativeAmbientArc ε hε (chordStart,t) ∧
    positiveAmbientArc ε hε (chordFinish,t) = negativeAmbientArc ε hε (chordFinish,t) := by
  simp only [positiveAmbientArc_start, negativeAmbientArc_start, positiveAmbientArc_finish,
    negativeAmbientArc_finish, ambientMap_axis_pi_eq_neg_pi, and_self]

/-- In particular, the constructed ambient strip maps are not constant. -/
theorem positiveAmbientArc_distinct_ends (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    positiveAmbientArc ε hε (chordFinish,t) ≠ positiveAmbientArc ε hε (chordStart,t) := by
  rw [positiveAmbientArc_finish, positiveAmbientArc_start]
  exact ambientMap_axis_pi_ne_zero

end JainFirst.Pairwise.TrineAmbient
