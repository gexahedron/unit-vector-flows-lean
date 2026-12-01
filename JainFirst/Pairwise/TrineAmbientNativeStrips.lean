module

public import JainFirst.Pairwise.TrineAmbientComplex

@[expose] public section

/-! The two explicit compactified arcs as actual native Floer strips in the
constructed sphere-chart targets, including their native energy. -/

noncomputable section
open Set TopologicalSpace TauCeti MeasureTheory
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

def arcLo (negative : Bool) : ℝ := if negative then -5*Real.pi/4 else -Real.pi/4
def arcHi (negative : Bool) : ℝ := if negative then Real.pi/4 else 5*Real.pi/4

theorem arcLength (negative : Bool) : arcHi negative-arcLo negative < 2*Real.pi := by
  cases negative <;> dsimp [arcHi,arcLo] <;> linarith [Real.pi_pos]

def arcEnd (negative : Bool) : ℝ := if negative then -Real.pi else Real.pi
def arcAngle (negative : Bool) (ε s : ℝ) : ℝ :=
  if negative then negativeGradientAngle ε s else positiveGradientAngle ε s
def arcSpeed (negative : Bool) (ε s : ℝ) : ℝ :=
  if negative then -(ε/Real.cosh (ε*s)) else ε/Real.cosh (ε*s)

def flatArc (negative : Bool) (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval, ℝ × ℝ) :=
  if negative then negativeCompactifiedMap ε hε else positiveCompactifiedMap ε hε

theorem flatArc_finite (negative : Bool) (ε : ℝ) (hε : 0<ε) (s : ℝ) (t : ChordInterval) :
    flatArc negative ε hε (stripParameter s,t)=(arcAngle negative ε s,0) := by
  cases negative
  · exact positiveCompactifiedMap_finite ε hε s t
  · exact negativeCompactifiedMap_finite ε hε s t

theorem flatArc_start (negative : Bool) (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    flatArc negative ε hε (chordStart,t)=(0,0) := by
  cases negative
  · exact positiveCompactifiedMap_start ε hε t
  · exact negativeCompactifiedMap_start ε hε t

theorem flatArc_finish (negative : Bool) (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    flatArc negative ε hε (chordFinish,t)=(arcEnd negative,0) := by
  cases negative
  · exact positiveCompactifiedMap_finish ε hε t
  · exact negativeCompactifiedMap_finish ε hε t

theorem flatArc_angle_mem (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (flatArc negative ε hε z).1 ∈ Ioo (arcLo negative) (arcHi negative) := by
  cases negative
  · have h := positiveCompactifiedAngle_mem ε hε z
    change (positiveCompactifiedMap ε hε z).1 ∈ Ioo (-Real.pi/4) (5*Real.pi/4)
    constructor <;> linarith [Real.pi_pos,h.1,h.2]
  · have h := negativeCompactifiedAngle_mem ε hε z
    change (negativeCompactifiedMap ε hε z).1 ∈ Ioo (-5*Real.pi/4) (Real.pi/4)
    constructor <;> linarith [Real.pi_pos,h.1,h.2]

theorem axisPoint_mem_pairSource (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (q : ℝ) (hq : q ∈ Ioo lo hi) : axisPoint q ∈ pairSource lo hi hlen := by
  change axisPoint q ∈ (pairChart lo hi hlen).source
  rw [pairChart, PartialDiffeomorph.restrOpen_source, branchChart_source]
  exact ⟨⟨hq,⟨by change -Real.pi/2 < 0; linarith [Real.pi_pos],
      by change 0 < Real.pi/2; linarith [Real.pi_pos]⟩,
    ⟨by change -Real.pi/2 < 0; linarith [Real.pi_pos],
      by change 0 < Real.pi/2; linarith [Real.pi_pos]⟩⟩,axisPoint_mem_pairDomain q⟩

/-- Compactified source lift into the single branch containing its closed semicircle. -/
def nativeArcSource (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    C(ChordInterval × ChordInterval, pairSource (arcLo negative) (arcHi negative) (arcLength negative)) :=
  ⟨fun z ↦ ⟨axisPoint (flatArc negative ε hε z).1,
    axisPoint_mem_pairSource _ _ _ _ (flatArc_angle_mem negative ε hε z)⟩,
    (contMDiff_axisPoint.continuous.comp (flatArc negative ε hε).continuous.fst).subtype_mk _⟩

/-- The actual sphere-valued chart-target compactification. -/
def nativeArcMap (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    C(ChordInterval × ChordInterval, pairTarget (arcLo negative) (arcHi negative) (arcLength negative)) :=
  ⟨fun z ↦ pairEquiv _ _ (arcLength negative) (nativeArcSource negative ε hε z),
    (pairEquiv _ _ (arcLength negative)).contMDiff.continuous.comp
      (nativeArcSource negative ε hε).continuous⟩

theorem nativeArcSource_finite (negative : Bool) (ε : ℝ) (hε : 0<ε) (z : ℝ × ℝ) :
    ((stripMap (nativeArcSource negative ε hε) z).val : Space) =
      ((arcAngle negative ε z.1,0),((0,0),(0,0))) := by
  change (( (flatArc negative ε hε (stripParameter z.1,chordParameter z.2)).1,0),
    ((0,0),(0,0))) = _
  rw [flatArc_finite]

theorem nativeArcSource_smooth (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    ContMDiff IP IS ∞ (stripMap (nativeArcSource negative ε hε)) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  change ContMDiff IP IS ∞
    (fun z : ℝ × ℝ ↦ ((stripMap (nativeArcSource negative ε hε) z).val : Space))
  rw [funext (nativeArcSource_finite negative ε hε)]
  cases negative
  · exact ((((contDiff_positiveGradientAngle ε).comp contDiff_fst).prodMk contDiff_const).prodMk
      contDiff_const).contMDiff
  · exact (((((contDiff_positiveGradientAngle ε).neg).comp contDiff_fst).prodMk contDiff_const).prodMk
      contDiff_const).contMDiff

private theorem sourceDerivative (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (u : (ℝ × ℝ) → pairSource lo hi hlen) (z v : ℝ × ℝ) :
    mfderiv IP IS u z v = fderiv ℝ (fun w ↦ ((u w).val : Space)) z v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply (f := u),
    ← Manifold.mfderiv_subtype_val_comp_apply
      (f := (Subtype.val : pairSource lo hi hlen → ambientDomain) ∘ u), mfderiv_eq_fderiv]
  rfl

theorem nativeArcSource_partials (negative : Bool) (ε : ℝ) (hε : 0<ε) (z : ℝ × ℝ) :
    (show Space from mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (1,0)) =
      ((arcSpeed negative ε z.1,0),((0,0),(0,0))) ∧
    (show Space from mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (0,1)) = 0 := by
  rw [sourceDerivative, sourceDerivative, funext (nativeArcSource_finite negative ε hε)]
  cases negative
  · have hd := (((hasDerivAt_positiveGradientAngle ε z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).prodMk (hasFDerivAt_const (0:ℝ) z)).prodMk
      (hasFDerivAt_const (((0,0),(0,0)) : (ℝ × ℝ) × (ℝ × ℝ)) z)
    change HasFDerivAt (fun x : ℝ × ℝ ↦ ((arcAngle false ε x.1,0),((0,0),(0,0)))) _ z at hd
    rw [hd.fderiv]
    simp [arcSpeed]; rfl
  · have hd := ((((hasDerivAt_positiveGradientAngle ε z.1).neg).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).prodMk (hasFDerivAt_const (0:ℝ) z)).prodMk
      (hasFDerivAt_const (((0,0),(0,0)) : (ℝ × ℝ) × (ℝ × ℝ)) z)
    change HasFDerivAt (fun x : ℝ × ℝ ↦ ((arcAngle true ε x.1,0),((0,0),(0,0)))) _ z at hd
    rw [hd.fderiv]
    simp [arcSpeed]; rfl

theorem nativeArcMap_smooth (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    ContMDiff IP I₃ ∞ (stripMap (nativeArcMap negative ε hε)) :=
  (pairEquiv _ _ (arcLength negative)).contMDiff.comp (nativeArcSource_smooth negative ε hε)

theorem nativeArcMap_derivative (negative : Bool) (ε : ℝ) (hε : 0<ε) (z v : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap (nativeArcMap negative ε hε)) z v =
    mfderiv IS I₃ (pairEquiv _ _ (arcLength negative)) (stripMap (nativeArcSource negative ε hε) z)
      (mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z v) :=
  mfderiv_comp_apply z ((pairEquiv _ _ (arcLength negative)).mdifferentiable (by simp) _)
    ((nativeArcSource_smooth negative ε hε).mdifferentiableAt (by simp)) v

@[simp] theorem pairTargetData_hamiltonian (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε t : ℝ) (y : pairTarget lo hi hlen) :
    (pairTargetData lo hi hlen ε).hamiltonian (t,y)=ambientHamiltonian ε y.val := rfl

@[simp] theorem pairTargetData_structure (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε t : ℝ) (y : pairTarget lo hi hlen) (v : TangentSpace I₃ y) :
    (pairTargetData lo hi hlen ε).complexStructure.tangentEndomorphism (t,y) v =
      pairTargetJ lo hi hlen y v := by
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply, pairTargetData,
    ContMDiffAlmostComplexStructureFamily.freeze_const]

theorem nativeArcMap_equation (negative : Bool) (ε : ℝ) (hε : 0<ε) (z : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap (nativeArcMap negative ε hε)) z (1,0) +
      (pairTargetData _ _ (arcLength negative) ε).complexStructure.tangentEndomorphism
        (z.2,stripMap (nativeArcMap negative ε hε) z)
        (stripTimeDerivative (pairTargetData _ _ (arcLength negative) ε)
          (nativeArcMap negative ε hε) z) = 0 := by
  rw [pairTargetData_structure]
  simp only [stripTimeDerivative, pairTargetData_hamiltonian,
    nativeArcMap_derivative]
  have hr := pairTarget_residual _ _ (arcLength negative) ε
    (stripMap (nativeArcSource negative ε hε) z)
    (mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (1,0))
    (mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (0,1))
  refine hr.trans ?_
  have he : (show Space from mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (1,0)) +
      fullLinearJ ((show Space from mfderiv IP IS
        (stripMap (nativeArcSource negative ε hε)) z (0,1)) -
          balancedVector ε ((stripMap (nativeArcSource negative ε hε) z).val : Space)) = 0 := by
    rw [(nativeArcSource_partials negative ε hε z).1,
      (nativeArcSource_partials negative ε hε z).2, nativeArcSource_finite]
    cases negative <;> ext <;>
      simp [arcSpeed,arcAngle,balancedVector,fullLinearJ_apply,
        negativeGradientAngle,sin_positiveGradientAngle] <;> ring
  rw [he,map_zero]

theorem nativeArcMap_density (negative : Bool) (ε : ℝ) (hε : 0<ε) (z : ℝ × ℝ) :
    stripDensity (pairTargetData _ _ (arcLength negative) ε) (nativeArcMap negative ε hε) z =
      gradientEnergyDensity ε z.1 := by
  simp only [stripDensity,stripTimeDerivative,pairTargetData_hamiltonian,nativeArcMap_derivative]
  refine (pairTarget_density _ _ (arcLength negative) ε
    (stripMap (nativeArcSource negative ε hε) z)
    (mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (1,0))
    (mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z (0,1))).trans ?_
  refine (congrArg₂ area (nativeArcSource_partials negative ε hε z).1
    (congrArg (fun w : Space ↦ w-balancedVector ε
      ((stripMap (nativeArcSource negative ε hε) z).val : Space))
        (nativeArcSource_partials negative ε hε z).2)).trans ?_
  rw [nativeArcSource_finite]
  cases negative <;>
    simp [arcSpeed,arcAngle,balancedVector,area,gradientEnergyDensity,
      negativeGradientAngle,sin_positiveGradientAngle] <;> ring

def nativeLower (negative : Bool) :
    Set (pairTarget (arcLo negative) (arcHi negative) (arcLength negative)) :=
  {y | trineMoment y.val=0}

def nativeUpper (negative : Bool) :
    Set (pairTarget (arcLo negative) (arcHi negative) (arcLength negative)) :=
  {y | ((y.val.1 : Vec3) 2=0 ∧ (y.val.2.1 : Vec3) 2=0 ∧ (y.val.2.2 : Vec3) 2=0)}

def endAngle (negative input : Bool) : ℝ := if input then arcEnd negative else 0

theorem endAngle_mem (negative input : Bool) :
    endAngle negative input ∈ Ioo (arcLo negative) (arcHi negative) := by
  cases negative <;> cases input <;>
    dsimp [endAngle,arcEnd,arcLo,arcHi] <;> constructor <;> linarith [Real.pi_pos]

theorem endAngle_sin (negative input : Bool) : Real.sin (endAngle negative input)=0 := by
  cases negative <;> cases input <;> simp [endAngle,arcEnd]

def nativeArcEndSource (negative input : Bool) :
    pairSource (arcLo negative) (arcHi negative) (arcLength negative) :=
  ⟨axisPoint (endAngle negative input),axisPoint_mem_pairSource _ _ _ _ (endAngle_mem negative input)⟩

def nativeArcEndPoint (negative input : Bool) :
    pairTarget (arcLo negative) (arcHi negative) (arcLength negative) :=
  pairEquiv _ _ (arcLength negative) (nativeArcEndSource negative input)

theorem nativeArcEndPoint_boundaries (negative input : Bool) :
    nativeArcEndPoint negative input ∈ nativeLower negative ∧
      nativeArcEndPoint negative input ∈ nativeUpper negative := by
  have he : (nativeArcEndPoint negative input : TrineProduct)=
      ambientMap (axisPoint (endAngle negative input)) :=
    pairEquiv_apply_coe _ _ (arcLength negative) _
  change trineMoment (nativeArcEndPoint negative input).val=0 ∧ _
  simp only [nativeUpper,mem_ofPred_eq]
  rw [he]
  exact axisPoint_boundaries _

theorem nativeArcEndPoint_critical (negative input : Bool) (ε : ℝ) :
    (pairTargetForm _ _ (arcLength negative)).hamiltonianVectorField
      (fun p ↦ ambientHamiltonian ε p.val) (nativeArcEndPoint negative input) = 0 := by
  have h := pairTargetHamiltonian_transport _ _ (arcLength negative) ε
    (nativeArcEndSource negative input)
  refine h.trans ?_
  have hz : balancedVector ε ((nativeArcEndSource negative input).val : Space)=0 := by
    simp [nativeArcEndSource,axisPoint,balancedVector,endAngle_sin]
  rw [hz,map_zero]

/-- The actual constant Hamiltonian chord at either end of the native arc. -/
def nativeArcChord (negative : Bool) (ε : ℝ) (input : Bool) :
    HamiltonianChord (pairTargetData _ _ (arcLength negative) ε)
      (nativeLower negative) (nativeUpper negative) :=
  ⟨ContinuousMap.const _ (nativeArcEndPoint negative input),
    (nativeArcEndPoint_boundaries negative input).1,
    (nativeArcEndPoint_boundaries negative input).2,
    contMDiff_const.contMDiffOn, by
      intro t _
      change mfderiv 𝓘(ℝ) I₃ (fun _ : ℝ ↦ nativeArcEndPoint negative input) t (1:ℝ) = _
      rw [mfderiv_const]
      simp only [pairTargetData_hamiltonian]
      exact (nativeArcEndPoint_critical negative input ε).symm⟩

theorem nativeArcMap_coe (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    (nativeArcMap negative ε hε z : TrineProduct)=
      ambientMap (axisPoint (flatArc negative ε hε z).1) :=
  pairEquiv_apply_coe _ _ (arcLength negative) _

theorem nativeArcMap_boundaries (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    nativeArcMap negative ε hε z ∈ nativeLower negative ∧
      nativeArcMap negative ε hε z ∈ nativeUpper negative := by
  change trineMoment (nativeArcMap negative ε hε z).val=0 ∧ _
  simp only [nativeUpper,mem_ofPred_eq]
  rw [nativeArcMap_coe]
  exact axisPoint_boundaries _

theorem nativeArcMap_start (negative : Bool) (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    nativeArcMap negative ε hε (chordStart,t)=nativeArcEndPoint negative false := by
  apply congrArg (pairEquiv _ _ (arcLength negative))
  apply Subtype.ext
  change axisPoint (flatArc negative ε hε (chordStart,t)).1=axisPoint 0
  rw [flatArc_start]

theorem nativeArcMap_finish (negative : Bool) (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    nativeArcMap negative ε hε (chordFinish,t)=nativeArcEndPoint negative true := by
  apply congrArg (pairEquiv _ _ (arcLength negative))
  apply Subtype.ext
  change axisPoint (flatArc negative ε hε (chordFinish,t)).1=axisPoint (arcEnd negative)
  rw [flatArc_finish]

/-- Each closed semicircle is an actual native Floer strip in its single
constructed sphere-chart target, with the original geometric boundaries. -/
def nativeArcStrip (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Strip (pairTargetData _ _ (arcLength negative) ε)
      (nativeArcChord negative ε true) (nativeArcChord negative ε false) where
  map := nativeArcMap negative ε hε
  atOutput := nativeArcMap_start negative ε hε
  atInput := nativeArcMap_finish negative ε hε
  atLower s := (nativeArcMap_boundaries negative ε hε (s,chordStart)).1
  atUpper s := (nativeArcMap_boundaries negative ε hε (s,chordFinish)).2
  smooth := (nativeArcMap_smooth negative ε hε).contMDiffOn
  equation z _ := nativeArcMap_equation negative ε hε z
  finiteEnergy := by
    rw [funext (nativeArcMap_density negative ε hε)]
    exact integrable_stripGradientEnergy hε.le

/-- The exact geometric energy in the native target definition. -/
theorem nativeArcStrip_energy (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (nativeArcStrip negative ε hε).energy=2*ε := by
  change (∫ z in openStrip,
    stripDensity (pairTargetData _ _ (arcLength negative) ε) (nativeArcMap negative ε hε) z)=_
  simpa only [nativeArcMap_density] using integral_stripGradientEnergy hε

theorem nativeArcStrip_nonstationary (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (nativeArcStrip negative ε hε).Nonstationary := by
  refine ⟨0,1,chordStart,?_⟩
  intro h
  have hs : nativeArcSource negative ε hε (stripParameter 0,chordStart) =
      nativeArcSource negative ε hε (stripParameter 1,chordStart) := by
    apply (pairEquiv _ _ (arcLength negative)).injective
    exact h
  have hq := congrArg (fun x : pairSource (arcLo negative) (arcHi negative) (arcLength negative) ↦
    x.val.val.1.1) hs
  change (flatArc negative ε hε (stripParameter 0,chordStart)).1 =
    (flatArc negative ε hε (stripParameter 1,chordStart)).1 at hq
  rw [flatArc_finite,flatArc_finite] at hq
  cases negative
  · exact ((positiveGradientAngle_strictMono hε) (by norm_num : (0:ℝ)<1)).ne hq
  · exact ((positiveGradientAngle_strictMono hε) (by norm_num : (0:ℝ)<1)).ne (neg_injective hq)

theorem nativeArcMap_false_coe (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    (nativeArcMap false ε hε z : TrineProduct)=positiveAmbientArc ε hε z :=
  nativeArcMap_coe false ε hε z

theorem nativeArcMap_true_coe (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    (nativeArcMap true ε hε z : TrineProduct)=negativeAmbientArc ε hε z :=
  nativeArcMap_coe true ε hε z

end JainFirst.Pairwise.TrineAmbient
